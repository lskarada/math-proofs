module

public import BipartiteMstPnc.PercParts
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace CorePerc
variable {m : ℕ}

namespace BlockLaw

abbrev Pair (C : Part m) := (↥(right C) → Bool) × (↥(left C) → Bool)

def cut (C : Part m) (u v : Bits m) : Pair C :=
  (fun i => u i, fun j => v j)

def mass (p : ℝ) (C : Part m) (b : Pair C) : ℝ :=
  edgeMass p b.1 * edgeMass p b.2

/-- The two partitions of the incident edge variables are indexed by the same components. -/
def splitSide (H : Small m) (g : Fin m → Vert m) (s : Part m → Finset (Fin m))
    (hs : ∀ C i, i ∈ s C ↔ g i ∈ C) :
    Bits m ≃ (∀ C : ↥(coreParts H), ↥(s C.val) → Bool) where
  toFun u _ i := u i
  invFun f i := f ⟨block H (g i), block_mem H _⟩
    ⟨i, (hs _ _).mpr ((mem_part_iff (block_mem H (g i)) _).mpr rfl)⟩
  left_inv _ := rfl
  right_inv f := by
    funext C i
    obtain ⟨i, hi⟩ := i
    have he : (⟨block H (g i), block_mem H _⟩ : ↥(coreParts H)) = C :=
      Subtype.ext ((mem_part_iff C.property _).mp ((hs _ _).mp hi))
    subst C
    rfl

def splitBoth (H : Small m) :
    Bits m × Bits m ≃ (∀ C : ↥(coreParts H), Pair C.val) :=
  let r := splitSide H Sum.inr right (by simp [right])
  let l := splitSide H Sum.inl left (by simp [left])
  { toFun := fun b C => (r b.1 C, l b.2 C)
    invFun := fun f => (r.symm (fun C => (f C).1), l.symm (fun C => (f C).2))
    left_inv := fun b => Prod.ext (r.left_inv b.1) (l.left_inv b.2)
    right_inv := fun f => by
      funext C
      exact Prod.ext (congrFun (r.right_inv fun D => (f D).1) C)
        (congrFun (l.right_inv fun D => (f D).2) C) }

theorem side_mass (H : Small m) (p : ℝ) (u : Bits m)
    (g : Fin m → Vert m) (s : Part m → Finset (Fin m))
    (hs : ∀ C i, i ∈ s C ↔ g i ∈ C) :
    (∏ C ∈ coreParts H, edgeMass p (fun i : ↥(s C) => u i)) = edgeMass p u := by
  unfold edgeMass
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := coreParts H)
    (g := fun i => block H (g i)) (fun _ _ => block_mem H _) (fun i => if u i then p else 1 - p)]
  refine Finset.prod_congr rfl fun C hc => ?_
  have he : Finset.univ.filter (fun i => block H (g i) = C) = s C := by
    ext i
    simp [hs, mem_part_iff hc]
  rw [he]
  exact Finset.prod_coe_sort (s C) (fun i => if u i then p else 1 - p)

theorem mass_prod (H : Small m) (p : ℝ) (u v : Bits m) :
    (∏ C ∈ coreParts H, mass p C (cut C u v)) = edgeMass p u * edgeMass p v := by
  unfold mass cut
  rw [Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·) (side_mass H p u Sum.inr right (by simp [right]))
    (side_mass H p v Sum.inl left (by simp [left]))

/-- A product of component observables averages as a product of finite sums. -/
theorem product_sum (H : Small m) (p : ℝ) (f : ∀ C : Part m, Pair C → ℝ) :
    (∑ u : Bits m, ∑ v : Bits m, edgeMass p u * edgeMass p v *
      ∏ C ∈ coreParts H, f C (cut C u v)) =
      ∏ C ∈ coreParts H, ∑ b : Pair C, mass p C b * f C b := by
  rw [← Fintype.sum_prod_type', ← Finset.prod_coe_sort (coreParts H)
    (fun C => ∑ b : Pair C, mass p C b * f C b)]
  rw [Fintype.prod_sum (κ := fun C : ↥(coreParts H) => Pair C.val)
    (fun C b => mass p C.val b * f C.val b)]
  refine Fintype.sum_equiv (splitBoth H) _ _ fun x => ?_
  have h : splitBoth H x = (fun C : ↥(coreParts H) => cut C.val x.1 x.2) := rfl
  rw [h]
  rw [Finset.prod_coe_sort (coreParts H)
    (fun C => mass p C (cut C x.1 x.2) * f C (cut C x.1 x.2)),
    Finset.prod_mul_distrib, mass_prod]

/-- The all-false map is the unique assignment with no contact, also on an empty side. -/
def absent {α : Type} (w : α → Bool) : ℝ := bit (w = fun _ => false)

def good (C : Part m) (b : Pair C) : ℝ :=
  absent b.2 + absent b.1 - absent b.1 * absent b.2

def signed (C : Part m) (b : Pair C) : ℝ := absent b.1 - absent b.2

theorem total_mass {α : Type} [Fintype α] [DecidableEq α] (p : ℝ) :
    (∑ w : α → Bool, edgeMass p w) = 1 := by
  unfold edgeMass
  rw [← Fintype.prod_sum (κ := fun _ : α => Bool) (fun _ b => if b then p else 1 - p)]
  simp

theorem absent_mass (s : Finset (Fin m)) (p : ℝ) :
    (∑ w : ↥s → Bool, edgeMass p w * absent w) = (1 - p) ^ s.card := by
  simp [absent, bit, mul_ite, edgeMass]

theorem pair_sum (p : ℝ) (C : Part m) (f : (↥(right C) → Bool) → ℝ)
    (g : (↥(left C) → Bool) → ℝ) :
    (∑ b : Pair C, mass p C b * (f b.1 * g b.2)) =
      (∑ u, edgeMass p u * f u) * (∑ v, edgeMass p v * g v) := by
  unfold mass
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => mul_mul_mul_comm _ _ _ _

theorem first_absent (p : ℝ) (C : Part m) :
    (∑ b : Pair C, mass p C b * absent b.1) = (1 - p) ^ (right C).card := by
  simpa only [mul_one, total_mass, absent_mass] using pair_sum p C absent (fun _ => 1)

theorem second_absent (p : ℝ) (C : Part m) :
    (∑ b : Pair C, mass p C b * absent b.2) = (1 - p) ^ (left C).card := by
  simpa only [one_mul, mul_one, total_mass, absent_mass] using pair_sum p C (fun _ => 1) absent

theorem good_sum (p : ℝ) (C : Part m) :
    (∑ b : Pair C, mass p C b * good C b) = factor (1 - p) C := by
  unfold good factor
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [first_absent, second_absent, pair_sum p C absent absent, absent_mass, absent_mass,
    pow_add, mul_comm]

theorem signed_sum (p : ℝ) (C : Part m) :
    (∑ b : Pair C, mass p C b * signed C b) =
      (1 - p) ^ (right C).card - (1 - p) ^ (left C).card := by
  unfold signed
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [first_absent, second_absent]

theorem absent_cut (s : Finset (Fin m)) (w : Bits m) :
    absent (fun i : ↥s => w i) = bit (¬ hit s w) := by
  have he : ((fun i : ↥s => w i) = fun _ => false) ↔ ¬ hit s w := by
    simp [funext_iff, hit]
  exact congrArg bit (propext he)

theorem good_cut (C : Part m) (u v : Bits m) :
    good C (cut C u v) = bit (¬ (hit (right C) u ∧ hit (left C) v)) := by
  unfold good cut
  rw [absent_cut, absent_cut]
  by_cases hu : hit (right C) u <;> by_cases hv : hit (left C) v <;> simp [bit, hu, hv]

theorem signed_cut (C : Part m) (u v : Bits m) :
    signed C (cut C u v) = bit (hit (left C) v) - bit (hit (right C) u) := by
  unfold signed cut
  rw [absent_cut, absent_cut]
  by_cases hu : hit (right C) u <;> by_cases hv : hit (left C) v <;> simp [bit, hu, hv]

/-- The signed difference vanishes when both marks contact this component. -/
theorem good_signed (C : Part m) (u v : Bits m) :
    good C (cut C u v) * signed C (cut C u v) = signed C (cut C u v) := by
  rw [good_cut, signed_cut]
  by_cases h : hit (right C) u ∧ hit (left C) v
  · simp [bit, h.1, h.2]
  · simp [bit, h]

theorem clean_prod (H : Small m) (u v : Bits m) :
    bit (clean H u v) = ∏ C ∈ coreParts H, good C (cut C u v) := by
  by_cases h : clean H u v
  · rw [bit, ite_eq_left h]
    exact (Finset.prod_eq_one fun C hc => by rw [good_cut, bit, ite_eq_left (h C hc)]).symm
  · rw [bit, ite_eq_right h]
    simp only [clean, not_forall, not_not] at h
    obtain ⟨C, hc, h⟩ := h
    exact (Finset.prod_eq_zero hc (by rw [good_cut, bit, ite_eq_right (not_not.mpr h)])).symm

def kernel (C D : Part m) (b : Pair D) : ℝ :=
  if D = C then signed D b else good D b

theorem kernel_prod (H : Small m) (C : Part m) (hc : C ∈ coreParts H) (u v : Bits m) :
    bit (clean H u v) * (bit (hit (left C) v) - bit (hit (right C) u)) =
    ∏ D ∈ coreParts H, kernel C D (cut D u v) := by
  rw [← signed_cut, clean_prod,
    ← Finset.mul_prod_erase _ (fun D => good D (cut D u v)) hc,
    ← Finset.mul_prod_erase _ (fun D => kernel C D (cut D u v)) hc,
    mul_right_comm, good_signed]
  refine congrArg₂ (· * ·) (by simp [kernel]) ?_
  exact Finset.prod_congr rfl fun D hd => by simp [kernel, (Finset.mem_erase.mp hd).1]

theorem kernel_sum (H : Small m) (p : ℝ) (C : Part m) (hc : C ∈ coreParts H) :
    (∏ D ∈ coreParts H, ∑ b : Pair D, mass p D b * kernel C D b) =
      ((1 - p) ^ (right C).card - (1 - p) ^ (left C).card) *
        ∏ D ∈ (coreParts H).erase C, factor (1 - p) D := by
  rw [← Finset.mul_prod_erase _ _ hc]
  refine congrArg₂ (· * ·) ?_ ?_
  · simpa only [kernel, ite_true] using signed_sum p C
  · refine Finset.prod_congr rfl fun D hd => ?_
    simpa only [kernel, ite_eq_right (Finset.mem_erase.mp hd).1] using good_sum p D

theorem piece (H : Small m) (p : ℝ) (C : Part m) (hc : C ∈ coreParts H) :
    (∑ u : Bits m, ∑ v : Bits m, edgeMass p u * edgeMass p v *
      (bit (clean H u v) * (diff C * (bit (hit (left C) v) - bit (hit (right C) u))))) =
      diff C * ((1 - p) ^ (right C).card - (1 - p) ^ (left C).card) *
        ∏ D ∈ (coreParts H).erase C, factor (1 - p) D := by
  rw [mul_assoc (diff C), ← kernel_sum H p C hc, ← product_sum H p (kernel C)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [← kernel_prod H C hc, mul_left_comm (bit (clean H u v)), mul_left_comm _ (diff C)]

end BlockLaw

/-- Exact integration over both families of incident edges, for every real parameter. -/
theorem score_sum (H : Small m) (p : ℝ) :
    (∑ u : Bits m, ∑ v : Bits m, edgeMass p u * edgeMass p v * score H u v) =
      payment (1 - p) H := by
  unfold score payment
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl (BlockLaw.piece H p)

end CorePerc
