module

public import BipartiteMstPnc.PercParts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical

namespace CorePerc
variable {m : ℕ}

/-- A component consisting of just one vertex, on either side. -/
private def singlePart (C : Part m) : Prop :=
  ((left C).card = 1 ∧ (right C).card = 0) ∨
  ((left C).card = 0 ∧ (right C).card = 1)

private def incident (x : Vert m) : Finset (Fin m × Fin m) :=
  match x with
  | .inl i => {i} ×ˢ Finset.univ
  | .inr j => Finset.univ ×ˢ {j}

private theorem closed_single (H : Small m) (x : Vert m)
    (h : ∀ e ∈ incident x, H e = false) : singlePart (block H x) := by
  have stable : ∀ i j, H (i,j) = true → (Sum.inl i = x ↔ Sum.inr j = x) := by
    intro i j hij
    have hn : (i,j) ∉ incident x := fun he => by rw [h _ he] at hij; cases hij
    cases x <;> simpa [incident, eq_comm] using hn
  have he : block H x = {x} := by
    ext y
    rw [mem_block, Finset.mem_singleton]
    constructor
    · exact fun hy => (hy (fun t => t = x) stable).mp rfl
    · rintro rfl _ _
      exact Iff.rfl
  rw [he]
  have hs (i : Fin m) : Finset.univ.filter (fun j => j = i) = {i} := by
    ext j
    simp
  cases x <;> simp [singlePart, left, right, hs]

/-- Enforcing absence on a set of edges multiplies its total mass by q per edge. -/
private theorem closed_mass (p : ℝ) (S : Finset (Fin m × Fin m)) :
    (∑ H : Small m, edgeMass p H * bit (∀ e ∈ S, H e = false)) = (1-p)^S.card := by
  let f (e : Fin m × Fin m) (b : Bool) : ℝ :=
    if b then (if e ∈ S then 0 else p) else 1-p
  have hmass (H : Small m) : edgeMass p H * bit (∀ e ∈ S, H e = false) =
      ∏ e, f e (H e) := by
    by_cases h : ∀ e ∈ S, H e = false
    · rw [bit, ite_eq_left h, mul_one]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ S
      · simp [f, h _ he]
      · simp [f, he]
    · rw [bit, ite_eq_right h, mul_zero]
      simp only [not_forall] at h
      obtain ⟨e, he, ne⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [f, he, ne])).symm
  have hf (e : Fin m × Fin m) : (∑ b, f e b) = if e ∈ S then 1-p else 1 := by
    by_cases h : e ∈ S <;> simp [f, h]
  simp_rw [hmass]
  rw [← Fintype.prod_sum (κ := fun _ : Fin m × Fin m => Bool) f]
  simp_rw [hf]
  rw [Finset.prod_ite_mem_eq, Finset.prod_const]

private theorem mass_nonneg {p : ℝ} (hp : 0 < p) (hp' : p < 1) (H : Small m) :
    0 ≤ edgeMass p H := by
  apply Finset.prod_nonneg
  intro e _
  split
  · exact hp.le
  · exact sub_nonneg.mpr hp'.le

private theorem single_mass {p : ℝ} (hp : 0 < p) (hp' : p < 1) (x : Vert m) :
    (1-p)^m ≤ ∑ H : Small m, edgeMass p H * bit (singlePart (block H x)) := by
  have hc : (incident x).card = m := by cases x <;> simp [incident]
  refine le_trans (le_of_eq ((closed_mass p (incident x)).trans (by rw [hc])).symm) ?_
  refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ (mass_nonneg hp hp' H)
  by_cases h : ∀ e ∈ incident x, H e = false
  · rw [bit, ite_eq_left h, bit, ite_eq_left (closed_single H x h)]
  · rw [bit, ite_eq_right h, bit]
    split <;> simp

private theorem side_mass_le {p : ℝ} (hp : 0 < p) (hp' : p < 1) (g : Fin m → Vert m) :
    (m : ℝ) * (1-p)^m ≤
        ∑ H : Small m, edgeMass p H * ∑ i, bit (singlePart (block H (g i))) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => single_mass hp hp' (g i)))

private theorem factor_bounds {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (C : Part m) :
    q ^ (left C).card ≤ factor q C ∧ q ^ (right C).card ≤ factor q C := by
  unfold factor
  constructor
  · exact le_sub_iff_add_le.mpr
      (add_le_add le_rfl (pow_le_pow_of_le_one hq hq' (Nat.le_add_left _ _)))
  · rw [add_comm (q ^ (left C).card)]
    exact le_sub_iff_add_le.mpr
      (add_le_add le_rfl (pow_le_pow_of_le_one hq hq' (Nat.le_add_right _ _)))

private theorem contribution_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (C : Part m) :
    0 ≤ diff C * (q ^ (right C).card - q ^ (left C).card) := by
  unfold diff
  rcases le_total (right C).card (left C).card with h | h
  · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))
      (sub_nonneg.mpr (pow_le_pow_of_le_one hq hq' h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))
      (sub_nonpos.mpr (pow_le_pow_of_le_one hq hq' h))

/-- Erasing a singleton leaves exactly m - 1 vertices on its own side. -/
private theorem rest_bound {q : ℝ} (hq : 0 ≤ q) {H : Small m} {C : Part m}
    (hC : C ∈ coreParts H) (d : Part m → ℕ)
    (hsize : (∑ F ∈ coreParts H, (d F : ℝ)) = (m : ℝ)) (hd : d C = 1)
    (hfactor : ∀ F, q ^ d F ≤ factor q F) :
    q ^ (m-1) ≤ ∏ F ∈ (coreParts H).erase C, factor q F := by
  have total : (∑ F ∈ coreParts H, d F) = m := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum, hsize]
  have hs : (∑ F ∈ (coreParts H).erase C, d F) = m - 1 := by
    have h := Finset.sum_erase_add (coreParts H) d hC
    rw [total, hd] at h
    exact Nat.eq_sub_of_add_eq h
  rw [← hs, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun F _ => pow_nonneg hq _) (fun F _ => hfactor F)

private theorem single_rest {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {H : Small m} {C : Part m}
    (hC : C ∈ coreParts H) (hs : singlePart C) :
    q ^ (m-1) ≤ ∏ F ∈ (coreParts H).erase C, factor q F := by
  rcases hs with ⟨hl, _⟩ | ⟨_, hr⟩
  · refine rest_bound hq hC (fun F => (left F).card) ?_ hl (fun F => (factor_bounds hq hq' F).1)
    simpa using (sum_left H (fun _ => 1)).symm
  · refine rest_bound hq hC (fun F => (right F).card) ?_ hr (fun F => (factor_bounds hq hq' F).2)
    simpa using (sum_right H (fun _ => 1)).symm

private def singleCount (H : Small m) : ℝ :=
  (∑ i, bit (singlePart (block H (.inl i)))) + ∑ j, bit (singlePart (block H (.inr j)))

private theorem payment_bound {p : ℝ} (hp : 0 < p) (hp' : p < 1) (H : Small m) :
    singleCount H * (p * (1-p) ^ (m-1)) ≤ payment (1-p) H := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp'.le
  have hq' : 1-p ≤ 1 := sub_le_self _ hp.le
  unfold singleCount payment
  rw [sum_left H (fun C => bit (singlePart C)), sum_right H (fun C => bit (singlePart C)),
    ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun C hc => ?_
  by_cases hs : singlePart C
  · have h := mul_le_mul_of_nonneg_left (single_rest hq hq' hc hs) hp.le
    simp only [bit, ite_eq_left hs]
    rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> simpa [diff, a, b] using h
  · simp only [bit, ite_eq_right hs, mul_zero, add_zero, zero_mul]
    refine mul_nonneg (contribution_nonneg hq hq' C) (Finset.prod_nonneg fun F _ => ?_)
    exact (pow_nonneg hq _).trans (factor_bounds hq hq' F).1

private theorem expected_payment {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    2 * (m : ℝ) * (1-p)^m * (p * (1-p)^(m-1)) ≤
      ∑ H : Small m, edgeMass p H * payment (1-p) H := by
  have count : 2 * (m : ℝ) * (1-p)^m ≤ ∑ H : Small m, edgeMass p H * singleCount H := by
    simp only [singleCount, two_mul, add_mul, mul_add, Finset.sum_add_distrib]
    exact add_le_add (side_mass_le hp hp' Sum.inl) (side_mass_le hp hp' Sum.inr)
  refine (mul_le_mul_of_nonneg_right count
    (mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hp'.le) (m-1)))).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (payment_bound hp hp' H) (mass_nonneg hp hp' H)

/-- The singleton terms alone give the normalized lower bound. -/
theorem lower (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    p * (1-p) ^ (2*m) ≤
      (1-p)/(2*(m:ℝ)) * ∑ H : Small m, edgeMass p H * payment (1-p) H := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hd : 0 < 2 * (m : ℝ) := mul_pos zero_lt_two hm'
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (expected_payment (m := m) hp hp')
    (div_nonneg (sub_nonneg.mpr hp'.le) hd.le))
  rw [← mul_assoc, ← mul_assoc _ (2 * (m : ℝ)), div_mul_cancel₀ _ hd.ne', two_mul m, pow_add]
  have hs : (1-p)^(m-1) * (1-p) = (1-p)^m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  calc
    p * ((1-p)^m * (1-p)^m) = p * ((1-p)^m * ((1-p)^(m-1) * (1-p))) := by rw [hs]
    _ = _ := by ring

end CorePerc
