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

Port of Bailian He's AutoMath/RechtReL7Core/Family.lean. Local module names.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import RechtReAMGM.DegreeSix.Core.Gram

/-!
# Positivity of the matrix of a family

`PosForm k e` says that the `k × k` matrix `e` defines a positive form in operator arguments. It is
obtained from the kernel checker for a polynomial matrix at all `s ≥ 0`, at the single point
`s = 0`, after a shift of the variable, or for a singular matrix with a known kernel vector.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix

namespace RechtReAMGM.DegreeSix.Core

/-- The matrix `e i j`, `i, j < k`, defines a positive form. -/
def PosForm (k : ℕ) (e : ℕ → ℕ → ℝ) : Prop :=
  ∀ (d : ℕ) (X : Mat d), X.PosSemidef → ∀ Z : Fin k → Mat d,
    (∑ i : Fin k, ∑ j : Fin k, e i j • ((Z i)ᴴ * X * Z j)).PosSemidef

/-- The values of a polynomial matrix. -/
noncomputable def pval (N : PMat) (s : ℝ) (i j : ℕ) : ℝ := ZPoly.evalR (pentry N i j) s

/-- The matrix of the family defines a positive form at the point `s`. -/
def Fam.Pos (F : Fam) (s : ℝ) : Prop := PosForm F.feats.length (pval F.M s)

theorem PosForm.of_sdd {k D : ℕ} {N : PMat} (hD : degLE D N = true)
    (hT : ∀ r < D, ∃ T, checkSDD k (coefMat r N) T = true) {s : ℝ} (hs : 0 ≤ s) :
    PosForm k (pval N s) :=
  fun _ _ hX Z => poly_sdd_opPSD hD hT hs hX Z

theorem PosForm.of_point {k : ℕ} {N : PMat} (hT : ∃ T, checkSDD k (coefMat 0 N) T = true) :
    PosForm k (pval N 0) :=
  fun _ _ hX Z => point_sdd_opPSD hT hX Z

theorem pentry_shiftMat (a : ℤ) (N : PMat) (i j : ℕ) :
    pentry (shiftMat a N) i j = ZPoly.shift a (pentry N i j) := by
  simp only [shiftMat, pentry, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases N[i]? with
  | none => simp [ZPoly.shift]
  | some row => cases h : row[j]? <;> simp [h, ZPoly.shift]

theorem PosForm.of_shift {k : ℕ} {N : PMat} (a : ℤ) {s : ℝ}
    (h : PosForm k (pval (shiftMat a N) (s - a))) : PosForm k (pval N s) := by
  have e : pval (shiftMat a N) (s - a) = pval N s := by
    funext i j
    rw [pval, pentry_shiftMat, ZPoly.evalR_shift, sub_add_cancel, pval]
  rwa [e] at h

/-! ### Singular matrices -/

/-- A matrix with a kernel vector `y`, `y 0 ≠ 0`, defines a positive form if the matrix without the
first row and column does. -/
theorem kernel_opPSD {k d : ℕ} (K : Fin (k + 1) → Fin (k + 1) → ℝ) (y : Fin (k + 1) → ℝ)
    (hK : ∀ i j, K i j = K j i) (hy : ∀ i, ∑ j, K i j * y j = 0) (hy0 : y 0 ≠ 0) {X : Mat d}
    (h : ∀ Z : Fin k → Mat d,
      (∑ i, ∑ j, K i.succ j.succ • ((Z i)ᴴ * X * Z j)).PosSemidef) (Z : Fin (k + 1) → Mat d) :
    (∑ i, ∑ j, K i j • ((Z i)ᴴ * X * Z j)).PosSemidef := by
  let φ : Fin k → Fin (k + 1) → ℝ := fun a => Fin.cons (-(y a.succ / y 0)) fun i =>
    if a = i then 1 else 0
  have h' := h fun i => ∑ j, φ i j • Z j
  rw [form_pullback univ (fun i j : Fin k => K i.succ j.succ) φ X Z] at h'
  have c1 : ∀ i : Fin (k + 1), ∑ a : Fin k, K i a.succ * (-(y a.succ / y 0)) = K i 0 := by
    intro i
    have h1 := hy i
    rw [Fin.sum_univ_succ] at h1
    have h2 : ∑ a : Fin k, K i a.succ * (-(y a.succ / y 0)) =
        -(∑ a : Fin k, K i a.succ * y a.succ) / y 0 := by
      rw [← sum_neg_distrib, sum_div]
      exact sum_congr rfl fun a _ => by ring
    rw [h2, div_eq_iff hy0]
    linarith
  have c2 : ∀ (j : Fin (k + 1)) (i : Fin (k + 1)), ∑ b : Fin k, K i b.succ * φ b j = K i j := by
    intro j i
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [φ, Fin.cons_zero] using c1 i
    · simp [φ]
  have e : ∀ i j, ∑ a : Fin k, ∑ b : Fin k, K a.succ b.succ * φ a i * φ b j = K i j := by
    intro i j
    have h1 : ∀ a : Fin k, ∑ b : Fin k, K a.succ b.succ * φ a i * φ b j = K j a.succ * φ a i := by
      intro a
      rw [hK j, ← c2 j a.succ, sum_mul]
      exact sum_congr rfl fun b _ => by ring
    rw [sum_congr rfl fun a _ => h1 a, c2, hK]
  simpa only [e] using h'

theorem pentry_minorMat (N : PMat) (i j : ℕ) :
    pentry (minorMat N) i j = pentry N (i + 1) (j + 1) := by
  simp only [minorMat, pentry, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_tail]
  cases N[i + 1]? with
  | none => simp
  | some row => simp

theorem evalR_dotZ (s : ℝ) : ∀ (r y : List ZPoly) (k : ℕ), y.length ≤ k →
    ZPoly.evalR (dotZ r y) s =
      ∑ j ∈ range k, ZPoly.evalR (r.getD j []) s * ZPoly.evalR (y.getD j []) s
  | [], y, k, _ => by simp [dotZ]
  | _ :: _, [], k, _ => by simp [dotZ]
  | p :: r, q :: y, 0, h => by simp at h
  | p :: r, q :: y, k + 1, h => by
    rw [dotZ, ZPoly.evalR_add, ZPoly.evalR_mul, evalR_dotZ s r y k (by simpa using h),
      sum_range_succ']
    simp [add_comm]

theorem PosForm.of_kernel {k : ℕ} {N : PMat} {y : List ZPoly} (hy : kerCheck (k + 1) N y = true)
    {s : ℝ} (hs : 0 ≤ s) (h : PosForm k (pval (minorMat N) s)) : PosForm (k + 1) (pval N s) := by
  intro d X hX Z
  simp only [kerCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hy
  obtain ⟨⟨hyl, hy0⟩, hy⟩ := hy
  have hlt : ∀ i j : ℕ, i < k + 1 → j < k + 1 → i < j → pval N s i j = pval N s j i := by
    intro i j hi hj hij
    have h1 := (hy i hi).2 j hj
    have h2 : Nat.ble j i = false := by
      rw [Bool.eq_false_iff]
      exact fun h => absurd (Nat.le_of_ble_eq_true h) (not_le.mpr hij)
    rw [h2, Bool.false_or] at h1
    exact ZPoly.eqv_sound _ _ s h1
  refine kernel_opPSD (fun i j => pval N s i j) (fun j => ZPoly.evalR (y.getD j []) s) ?_ ?_ ?_ ?_ Z
  · intro i j
    rcases lt_trichotomy (i : ℕ) j with h1 | h1 | h1
    · exact hlt i j i.2 j.2 h1
    · rw [h1]
    · exact (hlt j i j.2 i.2 h1).symm
  · intro i
    have h1 := ZPoly.isZero_sound _ s (hy i i.2).1
    rw [← ZPoly.evalR, evalR_dotZ s _ y (k + 1) hyl.le, Finset.sum_range] at h1
    exact h1
  · exact (ZPoly.isPos_evalR_pos _ s hs hy0).ne'
  · intro Z
    have h1 := h d X hX Z
    simpa only [pval, pentry_minorMat, Fin.val_succ] using h1

end RechtReAMGM.DegreeSix.Core
