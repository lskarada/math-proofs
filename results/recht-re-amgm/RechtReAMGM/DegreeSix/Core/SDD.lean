module
/-
MIT License

Copyright (c) 2026 Bailian He

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Port of Bailian He's AutoMath/RechtReL7Core/SDD.lean. Local module names.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import Mathlib.Analysis.Matrix.PosDef
public import RechtReAMGM.DegreeSix.Core.ZPoly

/-!
# Diagonally dominant matrices in operator form, and a kernel checker

If the real matrix `B` is symmetric and diagonally dominant and `X` is positive semidefinite, then
`∑ i j, B i j • ((Y i)ᴴ * X * Y j)` is positive semidefinite for all matrices `Y i`. The same holds
for `C` when `Tᵀ * C * T` is diagonally dominant for some lower triangular `T` with positive
diagonal. The hypothesis on integer matrices is decided by `checkSDD`.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix

namespace RechtReAMGM.DegreeSix.Core

variable {d k : ℕ}

/-- Complex square matrices. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-! ### Operator form -/

/-- A symmetric sum split into diagonal terms and pair terms. -/
theorem sdd_decomp {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
    (B : ι → ι → ℝ) (hB : ∀ i j, B i j = B j i) (M : ι → ι → V) :
    ∑ i, ∑ j, B i j • M i j =
      ∑ i, (|B i i| + B i i - ∑ j, |B i j|) • M i i +
        (1 / 2 : ℝ) • ∑ i, ∑ j, if i = j then 0 else
          |B i j| • (M i i + M j j) + B i j • (M i j + M j i) := by
  have e1 : ∀ i, (∑ j, if i = j then 0 else
      |B i j| • (M i i + M j j) + B i j • (M i j + M j i)) =
      (∑ j, (|B i j| • (M i i + M j j) + B i j • (M i j + M j i))) -
        (|B i i| • (M i i + M i i) + B i i • (M i i + M i i)) := by
    intro i
    rw [eq_sub_iff_add_eq, ← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i)]
    rw [ite_eq_left rfl, add_zero]
    congr 1
    exact sum_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj).symm
  have e2 : ∑ i, ∑ j, |B i j| • M j j = ∑ i, ∑ j, |B i j| • M i i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hB]
  have e3 : ∑ i, ∑ j, B i j • M j i = ∑ i, ∑ j, B i j • M i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hB]
  rw [sum_congr rfl fun i _ => e1 i]
  simp only [sum_sub_distrib, smul_add, sum_add_distrib, sub_smul, add_smul, sum_smul]
  rw [e2, e3]
  module

/-- The pair term `|b| (Pᴴ X P + Qᴴ X Q) + b (Pᴴ X Q + Qᴴ X P)`. -/
theorem pair_psd {X : Mat d} (hX : X.PosSemidef) (P Q : Mat d) (b : ℝ) :
    (|b| • (Pᴴ * X * P + Qᴴ * X * Q) + b • (Pᴴ * X * Q + Qᴴ * X * P)).PosSemidef := by
  rcases le_total 0 b with hb | hb
  · have h := (hX.conjTranspose_mul_mul_same (P + Q)).smul hb
    convert h using 1
    rw [abs_of_nonneg hb, ← smul_add, Matrix.conjTranspose_add]
    congr 1
    noncomm_ring
  · have h := (hX.conjTranspose_mul_mul_same (P - Q)).smul (neg_nonneg.mpr hb)
    convert h using 1
    rw [abs_of_nonpos hb, Matrix.conjTranspose_sub]
    simp only [sub_mul, mul_sub, smul_sub, smul_add, neg_smul]
    abel

/-- **Theorem C.** A symmetric diagonally dominant form is positive. -/
theorem sdd_opPSD {ι : Type*} [Fintype ι] (B : ι → ι → ℝ)
    (hB : ∀ i j, B i j = B j i) (hd : ∀ i, ∑ j, |B i j| ≤ 2 * B i i) {X : Mat d}
    (hX : X.PosSemidef) (Y : ι → Mat d) :
    (∑ i, ∑ j, B i j • ((Y i)ᴴ * X * Y j)).PosSemidef := by
  classical
  rw [sdd_decomp B hB]
  refine (Matrix.posSemidef_sum _ fun i _ => ?_).add
    ((Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun j _ => ?_).smul (by norm_num))
  · refine (hX.conjTranspose_mul_mul_same (Y i)).smul ?_
    linarith [hd i, le_abs_self (B i i)]
  · split_ifs
    · exact Matrix.PosSemidef.zero
    · exact pair_psd hX (Y i) (Y j) (B i j)

/-- Substitution of linear combinations into a form. -/
theorem form_pullback {d : ℕ} {κ ι : Type*} [Fintype κ] (s : Finset ι) (K : κ → κ → ℝ)
    (φ : κ → ι → ℝ) (X : Mat d) (Y : ι → Mat d) :
    ∑ a, ∑ b, K a b • ((∑ i ∈ s, φ a i • Y i)ᴴ * X * ∑ j ∈ s, φ b j • Y j) =
      ∑ i ∈ s, ∑ j ∈ s, (∑ a, ∑ b, K a b * φ a i * φ b j) • ((Y i)ᴴ * X * Y j) := by
  have e : ∀ a b, K a b • ((∑ i ∈ s, φ a i • Y i)ᴴ * X * ∑ j ∈ s, φ b j • Y j) =
      ∑ i ∈ s, ∑ j ∈ s, (K a b * φ a i * φ b j) • ((Y i)ᴴ * X * Y j) := by
    intro a b
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial, sum_mul, mul_sum,
      smul_mul_assoc, mul_smul_comm, smul_sum, smul_smul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by congr 1; ring
  simp only [e, sum_smul]
  calc _ = ∑ a, ∑ i ∈ s, ∑ b, ∑ j ∈ s, (K a b * φ a i * φ b j) • ((Y i)ᴴ * X * Y j) :=
        sum_congr rfl fun a _ => sum_comm
    _ = ∑ i ∈ s, ∑ a, ∑ b, ∑ j ∈ s, (K a b * φ a i * φ b j) • ((Y i)ᴴ * X * Y j) := sum_comm
    _ = ∑ i ∈ s, ∑ a, ∑ j ∈ s, ∑ b, (K a b * φ a i * φ b j) • ((Y i)ᴴ * X * Y j) :=
        sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_comm

/-- A lower triangular matrix with positive diagonal is injective, by forward substitution. -/
theorem lowerTri_injective (T : Matrix (Fin k) (Fin k) ℝ) (hT : ∀ i j, i < j → T i j = 0)
    (hd : ∀ i, 0 < T i i) : Function.Injective T.mulVec := by
  intro u v h
  have key : ∀ (m : ℕ) (i : Fin k), (i : ℕ) = m → u i = v i := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      have hi' := congrFun h i
      simp only [Matrix.mulVec, dotProduct] at hi'
      rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i)] at hi'
      have e : ∑ j ∈ univ.erase i, T i j * u j = ∑ j ∈ univ.erase i, T i j * v j := by
        refine sum_congr rfl fun j hj => ?_
        rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with hlt | hgt
        · rw [ih j (hi ▸ hlt) j rfl]
        · rw [hT i j hgt, zero_mul, zero_mul]
      rw [e] at hi'
      exact mul_left_cancel₀ (hd i).ne' (add_left_cancel hi')
  exact funext fun i => key i i rfl

theorem lowerTri_rightInv (T : Matrix (Fin k) (Fin k) ℝ) (hT : ∀ i j, i < j → T i j = 0)
    (hd : ∀ i, 0 < T i i) : ∃ R : Matrix (Fin k) (Fin k) ℝ, T * R = 1 := by
  obtain ⟨u, hu⟩ := Matrix.mulVec_injective_iff_isUnit.mp (lowerTri_injective T hT hd)
  exact ⟨(u⁻¹ : (Matrix (Fin k) (Fin k) ℝ)ˣ), by rw [← hu, Units.mul_inv]⟩

/-- **Theorem E.** If `Tᵀ * C * T` is diagonally dominant for a lower triangular `T` with positive
diagonal, then the form of `C` is positive. -/
theorem sdd_cong_opPSD (C T : Matrix (Fin k) (Fin k) ℝ) (hC : ∀ i j, C i j = C j i)
    (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, 0 < T i i)
    (hB : ∀ i, ∑ j, |(Tᵀ * C * T) i j| ≤ 2 * (Tᵀ * C * T) i i) {X : Mat d}
    (hX : X.PosSemidef) (Z : Fin k → Mat d) :
    (∑ a, ∑ b, C a b • ((Z a)ᴴ * X * Z b)).PosSemidef := by
  obtain ⟨R, hR⟩ := lowerTri_rightInv T hT hd
  have hZ : ∀ a, Z a = ∑ i, T a i • ∑ b, R i b • Z b := by
    intro a
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    simp only [← sum_smul, ← Matrix.mul_apply, hR, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      sum_ite_eq, mem_univ, ite_true]
  have hs : (Tᵀ * C * T)ᵀ = Tᵀ * C * T := by
    have : Cᵀ = C := Matrix.ext fun i j => hC j i
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, this, Matrix.mul_assoc]
  have h := sdd_opPSD (Tᵀ * C * T) (fun i j => congrFun (congrFun hs j) i) hB hX
    (fun i => ∑ b, R i b • Z b)
  have e : ∀ i j, (Tᵀ * C * T) i j = ∑ a, ∑ b, C a b * T a i * T b j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [e] at h
  rw [← form_pullback univ C T X (fun i => ∑ b, R i b • Z b)] at h
  simpa only [← hZ] using h

/-! ### Kernel checker -/

/-- The entry at `(i, j)`, zero outside the matrix. -/
def entry (A : IMat) (i j : ℕ) : ℤ := (A.getD i []).getD j 0

theorem dot_eq : ∀ (as bs : List Int) (k : ℕ), as.length ≤ k →
    dot as bs = ∑ i ∈ range k, as.getD i 0 * bs.getD i 0
  | [], bs, k, _ => by simp [dot]
  | a :: as, [], k, _ => by simp [dot]
  | a :: as, b :: bs, 0, h => by simp at h
  | a :: as, b :: bs, k + 1, h => by
    have ih := dot_eq as bs k (by simpa using h)
    have e : Int.add (Int.mul a b) (dot as bs) = a * b + dot as bs := rfl
    rw [dot, e, ih, sum_range_succ']
    simp [add_comm]

theorem sumAbs_eq : ∀ (as : List Int) (k : ℕ), as.length ≤ k →
    (sumAbs as : ℤ) = ∑ i ∈ range k, |as.getD i 0|
  | [], k, _ => by simp [sumAbs]
  | a :: as, 0, h => by simp at h
  | a :: as, k + 1, h => by
    have ih := sumAbs_eq as k (by simpa using h)
    have e : ((Nat.add a.natAbs (sumAbs as) : ℕ) : ℤ) = |a| + sumAbs as := by
      rw [← Int.natCast_natAbs]
      rfl
    rw [sumAbs, e, ih, sum_range_succ']
    simp [add_comm]

theorem length_transpose : ∀ (k : ℕ) (A : IMat), (transpose k A).length = k
  | 0, _ => rfl
  | k + 1, A => by rw [transpose, List.length_cons, length_transpose k]

theorem length_transpose_row : ∀ (k : ℕ) (A : IMat) (i : ℕ),
    ((transpose k A).getD i []).length ≤ A.length
  | 0, _, _ => by simp [transpose]
  | k + 1, A, 0 => by simp [transpose]
  | k + 1, A, i + 1 => by
    have h := length_transpose_row k (A.map List.tail) i
    simpa [transpose] using h

theorem entry_transpose : ∀ (k : ℕ) (A : IMat) (i j : ℕ), i < k →
    entry (transpose k A) i j = entry A j i
  | 0, _, _, _, h => by simp at h
  | k + 1, A, 0, j, _ => by
    cases h : A[j]? with
    | none => simp [transpose, entry, h]
    | some r => cases r <;> simp [transpose, entry, h]
  | k + 1, A, i + 1, j, h => by
    have ih := entry_transpose k (A.map List.tail) i j (by omega)
    simp only [transpose, entry, List.getD_cons_succ] at ih ⊢
    rw [ih]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases A[j]? with
    | none => simp
    | some r => cases r <;> simp

theorem getD_mulT (A Bt : IMat) (i : ℕ) (hi : i < A.length) :
    (mulT A Bt).getD i [] = Bt.map (dot (A.getD i [])) := by
  simp [mulT, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem entry_mulT (A Bt : IMat) (i j : ℕ) (hi : i < A.length) (hj : j < Bt.length) :
    entry (mulT A Bt) i j = dot (A.getD i []) (Bt.getD j []) := by
  rw [entry, getD_mulT A Bt i hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem rowsDD_sound : ∀ (B : IMat) (i r : ℕ), rowsDD B i = true → r < B.length →
    (sumAbs (B.getD r []) : ℤ) ≤ 2 * entry B r (i + r)
  | [], _, _, _, hr => by simp at hr
  | b :: B, i, 0, h, _ => by
    simp only [rowsDD, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  | b :: B, i, r + 1, h, hr => by
    simp only [rowsDD, Bool.and_eq_true] at h
    have ih := rowsDD_sound B (i + 1) r h.2 (by simpa using hr)
    rw [show i + 1 + r = i + (r + 1) by omega] at ih
    simpa [entry] using ih

theorem isZero_getD : ∀ (l : List Int) (j : ℕ), ZPoly.isZero l = true → l.getD j 0 = 0
  | [], _, _ => by simp
  | a :: l, 0, h => by
    simp only [ZPoly.isZero, Bool.and_eq_true, beq_iff_eq] at h
    simpa using h.1
  | a :: l, j + 1, h => by
    simp only [ZPoly.isZero, Bool.and_eq_true] at h
    simpa using isZero_getD l j h.2

theorem lowerPos_sound : ∀ (T : IMat) (i r : ℕ), lowerPos T i = true → r < T.length →
    0 < entry T r (i + r) ∧ ∀ j, i + r < j → entry T r j = 0
  | [], _, _, _, hr => by simp at hr
  | t :: T, i, 0, h, _ => by
    simp only [lowerPos, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.2, fun j hj => ?_⟩
    have h1 := isZero_getD _ (j - (i + 1)) h.1.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD] at h1
    rwa [show i + 1 + (j - (i + 1)) = j by omega] at h1
  | t :: T, i, r + 1, h, hr => by
    simp only [lowerPos, Bool.and_eq_true] at h
    have ih := lowerPos_sound T (i + 1) r h.2 (by simpa using hr)
    rw [show i + 1 + r = i + (r + 1) by omega] at ih
    simpa [entry] using ih

/-- **Soundness of the checker.** -/
theorem checkSDD_sound {C T : IMat} (h : checkSDD k C T = true) {X : Mat d} (hX : X.PosSemidef)
    (Z : Fin k → Mat d) :
    (∑ a : Fin k, ∑ b : Fin k, (entry C a b : ℝ) • ((Z a)ᴴ * X * Z b)).PosSemidef := by
  simp only [checkSDD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hCl, -⟩, hCs⟩, hTl⟩, hTp⟩, hB⟩ := h
  have hsym : ∀ i j : ℕ, i < k → entry C i j = entry C j i := fun i j hi => by
    conv_lhs => rw [hCs]
    exact entry_transpose k C i j hi
  have hlen : (transpose k T).length = k := length_transpose k T
  have hlen1 : (mulT (transpose k T) C).length = k := by rw [mulT, List.length_map, hlen]
  have hrow : ∀ i, ((transpose k T).getD i []).length ≤ k := fun i =>
    (length_transpose_row k T i).trans_eq hTl
  have e1 : ∀ i m : ℕ, i < k → m < k →
      entry (mulT (transpose k T) C) i m = ∑ a ∈ range k, entry T a i * entry C a m := by
    intro i m hi hm
    rw [entry_mulT _ _ _ _ (hlen.symm ▸ hi) (hCl.symm ▸ hm), dot_eq _ _ k (hrow i)]
    refine sum_congr rfl fun a ha => ?_
    rw [← entry_transpose k T i a hi, hsym a m (mem_range.mp ha)]
    rfl
  have e2 : ∀ i j : ℕ, i < k → j < k →
      entry (mulT (mulT (transpose k T) C) (transpose k T)) i j =
        ∑ b ∈ range k, (∑ a ∈ range k, entry T a i * entry C a b) * entry T b j := by
    intro i j hi hj
    rw [entry_mulT _ _ _ _ (hlen1.symm ▸ hi) (hlen.symm ▸ hj), dot_eq _ _ k ?_]
    · refine sum_congr rfl fun b hb => ?_
      rw [← e1 i b hi (mem_range.mp hb), ← entry_transpose k T j b hj]
      rfl
    · rw [getD_mulT _ _ _ (hlen.symm ▸ hi), List.length_map, hCl]
  let CR : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b => (entry C a b : ℝ)
  let TR : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b => (entry T a b : ℝ)
  have e3 : ∀ i j : Fin k, (TRᵀ * CR * TR) i j =
      (entry (mulT (mulT (transpose k T) C) (transpose k T)) i j : ℝ) := by
    intro i j
    rw [e2 i j i.2 j.2, Finset.sum_range]
    simp only [Finset.sum_range]
    push_cast
    simp only [Matrix.mul_apply, Matrix.transpose_apply, CR, TR, Matrix.of_apply]
  refine sdd_cong_opPSD CR TR (fun i j => ?_) (fun i j hij => ?_) (fun i => ?_) (fun i => ?_) hX Z
  · simp only [CR, Matrix.of_apply, hsym i j i.2]
  · have h := (lowerPos_sound T 0 i hTp (hTl.symm ▸ i.2)).2 j (by simpa using hij)
    simp only [TR, Matrix.of_apply, h, Int.cast_zero]
  · have h := (lowerPos_sound T 0 i hTp (hTl.symm ▸ i.2)).1
    rw [zero_add] at h
    simpa only [TR, Matrix.of_apply, Int.cast_pos] using h
  · have h := rowsDD_sound _ 0 i hB (by rw [mulT, List.length_map, hlen1]; exact i.2)
    rw [zero_add, sumAbs_eq _ k ?_, Finset.sum_range] at h
    · simp only [e3]
      exact_mod_cast h
    · rw [getD_mulT _ _ _ (hlen1.symm ▸ i.2), List.length_map, hlen]

/-! ### Polynomial matrices -/

theorem entry_coefMat (r : ℕ) (N : PMat) (i j : ℕ) :
    entry (coefMat r N) i j = (pentry N i j).getD r 0 := by
  simp only [entry, coefMat, pentry, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases N[i]? with
  | none => simp
  | some row => cases h : row[j]? <;> simp [h]

theorem evalR_eq_sum : ∀ (p : ZPoly) (D : ℕ) (s : ℝ), p.length ≤ D →
    ZPoly.evalR p s = ∑ r ∈ range D, s ^ r * (p.getD r 0 : ℤ)
  | [], D, s, _ => by simp
  | a :: p, 0, s, h => by simp at h
  | a :: p, D + 1, s, h => by
    rw [ZPoly.evalR_cons, evalR_eq_sum p D s (by simpa using h), sum_range_succ', mul_sum]
    simp [pow_succ', mul_assoc, add_comm]

theorem length_pentry_le {D : ℕ} {N : PMat} (h : degLE D N = true) (i j : ℕ) :
    (pentry N i j).length ≤ D := by
  simp only [degLE, List.all_eq_true] at h
  rw [pentry, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  cases h1 : N[i]? with
  | none => simp
  | some row =>
    cases h2 : row[j]? with
    | none => simp [h2]
    | some p =>
      have := h row (List.mem_of_getElem? h1) p (List.mem_of_getElem? h2)
      simpa [h2] using Nat.le_of_ble_eq_true this

/-- If every coefficient matrix passes the checker, the form of the polynomial matrix is positive
at every `s ≥ 0`. -/
theorem poly_sdd_opPSD {D : ℕ} {N : PMat} (hD : degLE D N = true)
    (hT : ∀ r < D, ∃ T, checkSDD k (coefMat r N) T = true) {s : ℝ} (hs : 0 ≤ s) {X : Mat d}
    (hX : X.PosSemidef) (Z : Fin k → Mat d) :
    (∑ a : Fin k, ∑ b : Fin k, ZPoly.evalR (pentry N a b) s • ((Z a)ᴴ * X * Z b)).PosSemidef := by
  have e : ∑ a : Fin k, ∑ b : Fin k, ZPoly.evalR (pentry N a b) s • ((Z a)ᴴ * X * Z b) =
      ∑ r ∈ range D, s ^ r • ∑ a : Fin k, ∑ b : Fin k,
        (entry (coefMat r N) a b : ℝ) • ((Z a)ᴴ * X * Z b) := by
    simp only [evalR_eq_sum _ D s (length_pentry_le hD _ _), entry_coefMat, sum_smul, smul_sum,
      smul_smul]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  rw [e]
  refine Matrix.posSemidef_sum _ fun r hr => ?_
  obtain ⟨T, hT⟩ := hT r (mem_range.mp hr)
  exact (checkSDD_sound hT hX Z).smul (pow_nonneg hs r)

/-- The same statement in the variable `n ≥ n₀`. -/
theorem poly_sdd_opPSD_nat {D : ℕ} {N : PMat} (hD : degLE D N = true)
    (hT : ∀ r < D, ∃ T, checkSDD k (coefMat r N) T = true) {n n₀ : ℕ} (hn : n₀ ≤ n) {X : Mat d}
    (hX : X.PosSemidef) (Z : Fin k → Mat d) :
    (∑ a : Fin k, ∑ b : Fin k,
      ZPoly.evalR (pentry N a b) ((n : ℝ) - n₀) • ((Z a)ᴴ * X * Z b)).PosSemidef :=
  poly_sdd_opPSD hD hT (sub_nonneg.mpr (Nat.cast_le.mpr hn)) hX Z

/-- A single point: at `s = 0` only the constant coefficients matter. -/
theorem point_sdd_opPSD {N : PMat} (hT : ∃ T, checkSDD k (coefMat 0 N) T = true) {X : Mat d}
    (hX : X.PosSemidef) (Z : Fin k → Mat d) :
    (∑ a : Fin k, ∑ b : Fin k, ZPoly.evalR (pentry N a b) 0 • ((Z a)ᴴ * X * Z b)).PosSemidef := by
  obtain ⟨T, hT⟩ := hT
  have e : ∀ p : ZPoly, ZPoly.evalR p 0 = (p.getD 0 0 : ℤ) := fun p => by cases p <;> simp
  simp only [e, ← entry_coefMat]
  exact checkSDD_sound hT hX Z

end RechtReAMGM.DegreeSix.Core
