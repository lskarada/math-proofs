module

public import BipartiteMstPnc.RectBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open BipartiteMST MeasureTheory
open scoped Classical
namespace Rect
variable {A B : Type} [Fintype A] [Fintype B]

theorem cross_in_pool {S : Graph A B} {e : A × B} (h : cross S e) : e ∈ pool S := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  exact Bool.eq_false_iff.mpr fun hw => h fun _ hc => hc e.1 e.2 hw

theorem sum_a (S : Graph A B) : (∑ C ∈ rectParts S, a C) = (Fintype.card A : ℝ) := by
  simpa [a] using (sum_left S (fun _ => 1)).symm

theorem sum_b (S : Graph A B) : (∑ C ∈ rectParts S, b C) = (Fintype.card B : ℝ) := by
  simpa [b] using (sum_right S (fun _ => 1)).symm

lemma row_total (S : Graph A B) (g : A → ℝ) :
    (∑ e : A × B, if cross S e then g e.1 else 0) =
      ∑ C ∈ rectParts S, ((Fintype.card B : ℝ) - b C) * ∑ i ∈ left C, g i := by
  rw [Fintype.sum_prod_type, ← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := rectParts S) (g := fun i => comp S (.inl i))
    (fun _ _ => comp_mem S _)]
  refine Finset.sum_congr rfl fun C hc => ?_
  have eq : Finset.univ.filter (fun i : A => comp S (.inl i) = C) = left C := by
    ext i
    simp [left,mem_part_iff hc]
  rw [eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (mem_part_iff hc (.inl i)).mp (Finset.mem_filter.mp hi).2
  have aux (j : B) : cross S (i,j) ↔ j ∉ right C := by
    simp only [cross, ← comp_eq_iff, h, right, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_part_iff hc]
    exact not_congr eq_comm
  simp_rw [aux]
  rw [← Finset.sum_filter, ← Finset.sdiff_eq_filter, Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Nat.cast_sub (Finset.card_le_card
      (Finset.subset_univ _)), Finset.card_univ]
  rfl

lemma col_total (S : Graph A B) (g : B → ℝ) :
    (∑ e : A × B, if cross S e then g e.2 else 0) =
      ∑ C ∈ rectParts S, ((Fintype.card A : ℝ) - a C) * ∑ i ∈ right C, g i := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := rectParts S) (g := fun i => comp S (.inr i))
    (fun _ _ => comp_mem S _)]
  refine Finset.sum_congr rfl fun C hc => ?_
  have eq : Finset.univ.filter (fun i : B => comp S (.inr i) = C) = right C := by
    ext i
    simp [right,mem_part_iff hc]
  rw [eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (mem_part_iff hc (.inr i)).mp (Finset.mem_filter.mp hi).2
  have aux (j : A) : cross S (j,i) ↔ j ∉ left C := by
    simp only [cross, ← comp_eq_iff, h, left, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_part_iff hc]
  simp_rw [aux]
  rw [← Finset.sum_filter, ← Finset.sdiff_eq_filter, Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Nat.cast_sub (Finset.card_le_card
      (Finset.subset_univ _)), Finset.card_univ]
  rfl

theorem Z_eq (S : Graph A B) : Z S =
    (Fintype.card A : ℝ) * Fintype.card B - ∑ C ∈ rectParts S, a C * b C := by
  rw [Z, row_total S (fun _ => 1)]
  have ha (C : Part A B) : ((left C).card : ℝ) = a C := rfl
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ha, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_a]
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem inc {ι : Type} [Fintype ι] (x y : ι → ℝ) (j : ι)
    (h : ∀ i, y i = x i + if j = i then 1 else 0) :
    (∑ i, y i * (y i - 1)) = (∑ i, x i * (x i - 1)) + 2 * x j := by
  have eq : ∀ i, y i * (y i - 1) =
      x i * (x i - 1) + if j = i then 2 * x j else 0 := by
    intro i
    rw [h]
    by_cases hi : j = i
    · subst i
      simp only [ite_true]
      ring
    · simp [hi]
  simp_rw [eq]
  rw [Finset.sum_add_distrib]
  simp

lemma step_phi {S : Graph A B} {F : Forest A B} (h : Inv S F) (e : A × B) :
    phi (takeEdge S F e) - phi F =
      (if cross S e then 2 * (Fintype.card A : ℝ)^2 * deg F (.inl e.1) else 0) +
      (if cross S e then 2 * (Fintype.card B : ℝ)^2 * deg F (.inr e.2) else 0) := by
  by_cases hc : cross S e
  · have he : e ∉ F := fun he => Bool.false_ne_true
      ((Finset.mem_filter.mp (cross_in_pool hc)).2.symm.trans (h.seen e he))
    rw [takeEdge, ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, phi, phi]
    rw [inc (fun i => deg F (.inl i)) (fun i => deg (insert e F) (.inl i)) e.1
        (by intro i; simp [deg_insert he]),
      inc (fun i => deg F (.inr i)) (fun i => deg (insert e F) (.inr i)) e.2
        (by intro i; simp [deg_insert he])]
    ring
  · simp [takeEdge, hc]

theorem drift {S : Graph A B} {F : Forest A B} (h : Inv S F) :
    (∑ e ∈ pool S, (phi (takeEdge S F e) - phi F)) = reward S := by
  let r : ℝ := Fintype.card A
  let s : ℝ := Fintype.card B
  rw [Finset.sum_subset (Finset.subset_univ (pool S)) (fun e _ he => by
    have hc : ¬ cross S e := fun a => he (cross_in_pool a)
    simp [takeEdge,hc])]
  simp_rw [step_phi h]
  rw [Finset.sum_add_distrib, row_total S (fun i => 2*r^2*deg F (.inl i)),
    col_total S (fun j => 2*s^2*deg F (.inr j)), ← Finset.sum_add_distrib]
  calc
    _ = ∑ C ∈ rectParts S, (2*r*s*(r+s)*(a C+b C-1) -
        2*(s*a C-r*b C)^2 - 2*(r+s)^2*(a C*b C) + 2*r^2*b C + 2*s^2*a C) := by
      refine Finset.sum_congr rfl fun C hc => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, h.rows C hc, h.cols C hc]
      unfold r s
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_one, sum_a, sum_b]
      rw [reward, K, W, Z_eq]
      unfold r s
      ring

end Rect
