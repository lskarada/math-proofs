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

Port of Bailian He's AutoMath/RechtReL7Core/Certificate.lean. Local module names.
Only the one-sided argument is retained. The module description reflects this scope.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import RechtReAMGM.DegreeSix.Core.Identity
public import RechtReAMGM.DegreeSix.Core.L7Bridge

/-!
# One signed bound from a certificate

A `SideCert` supplies the word identity, the two frame identities, scalar checks and
positivity for the families at all required sizes. The two frame identities give
positive forms after dividing each input by `n`. The scalar ratio then recovers
`1 + σ • distinctMean m A` on the original slice. This result is conditional on the
certificate fields for the chosen sign.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace RechtReAMGM.DegreeSix.Core

theorem ZPoly.evalR_pow (p : ZPoly) (x : ℝ) : ∀ k, evalR (pow p k) x = evalR p x ^ k
  | 0 => by simp [pow]
  | k + 1 => by rw [pow, evalR_mul, evalR_pow p x k, pow_succ']

/-- A certificate for one sign, with kernels `t₀`, `t₁` that are polynomial in `s = n - n₀` and have
the common denominator `Q`. -/
structure SideCert (m n₀ L : ℕ) (σ : ℤ) (t₀ t₁ : IntTree) (Q R D₀ D₁ : ZPoly)
    (F₀ F₁ : List Fam) : Prop where
  words : WordsOk t₀ t₁ L m Q R
  star₀ : StarOk t₀ D₀ F₀ n₀ 0 L
  star₁ : StarOk t₁ D₁ F₁ n₀ 1 L
  posQ : ZPoly.isPos Q = true
  posD₀ : ZPoly.isPos D₀ = true
  posD₁ : ZPoly.isPos D₁ = true
  ratio : ZPoly.eqv (ZPoly.mul R (ZPoly.ffact n₀ m))
    (ZPoly.smul σ (ZPoly.mul Q (ZPoly.pow [(n₀ : ℤ), 1] m))) = true
  fams₀ : famsCheck 0 n₀ F₀ = true
  fams₁ : famsCheck 1 n₀ F₁ = true
  pos₀ : ∀ F ∈ F₀, ∀ n : ℕ, n₀ ≤ n → F.Pos ((n : ℝ) - n₀)
  pos₁ : ∀ F ∈ F₁, ∀ n : ℕ, n₀ ≤ n → F.Pos ((n : ℝ) - n₀)

theorem good_of_check {h n₀ n : ℕ} {Fs : List Fam} (hn : n₀ ≤ n) (hc : famsCheck h n₀ Fs = true)
    (hp : ∀ F ∈ Fs, ∀ n : ℕ, n₀ ≤ n → F.Pos ((n : ℝ) - n₀)) :
    ∀ F ∈ Fs, F.Good h n ((n : ℝ) - n₀) := by
  intro F hF
  have h1 := List.all_eq_true.mp hc F hF
  simp only [Bool.and_eq_true] at h1
  exact ⟨h1.1.1, (Nat.le_of_ble_eq_true h1.1.2).trans hn,
    ZPoly.allNonneg_evalR_nonneg _ _ (sub_nonneg.mpr (Nat.cast_le.mpr hn)) h1.2, hp F hF n hn⟩

variable {m n₀ L n d : ℕ} {σ : ℤ} {t₀ t₁ : IntTree} {Q R D₀ D₁ : ZPoly} {F₀ F₁ : List Fam}

/-- A certificate gives the operator inequality on the slice `∑ i, A i ≤ n`. -/
theorem SideCert.posSemidef (C : SideCert m n₀ L σ t₀ t₁ Q R D₀ D₁ F₀ F₁) (hm : 0 < m)
    (hmL : m ≤ 2 * L + 1) (hmn : m ≤ n₀) (hn : n₀ ≤ n) {A : Fin n → Mat d}
    (hA : ∀ i, (A i).PosSemidef) (h1 : ((n : ℝ) • (1 : Mat d) - ∑ i, A i).PosSemidef) :
    (1 + (σ : ℝ) • distinctMean m A).PosSemidef := by
  have hs : (0 : ℝ) ≤ (n : ℝ) - n₀ := sub_nonneg.mpr (Nat.cast_le.mpr hn)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans_le (hmn.trans hn))
  have hi : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn0.le
  set B : Fin n → Mat d := fun i => (n : ℝ)⁻¹ • A i with hB
  have hBp : ∀ i, (B i).PosSemidef := fun i => (hA i).smul hi
  have hB1 : (1 - ∑ i, B i).PosSemidef := by
    have h2 := h1.smul hi
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hn0.ne', one_smul, smul_sum] at h2
  have hQ := ZPoly.isPos_evalR_pos _ _ hs C.posQ
  have e0 := frame_bridge_K0 C.star₀ (ZPoly.isPos_evalR_pos _ _ hs C.posD₀)
    (good_of_check hn C.fams₀ C.pos₀) B hB1
  have e1 := frame_bridge_K1 C.star₁ (ZPoly.isPos_evalR_pos _ _ hs C.posD₁)
    (good_of_check hn C.fams₁ C.pos₁) hBp
  have e2 := (e0.add e1).smul (inv_nonneg.mpr hQ.le)
  rw [word_identity C.words hm hmL (fun i => (hBp i).isHermitian) _] at e2
  have hr := ZPoly.eqv_sound _ _ ((n : ℝ) - n₀) C.ratio
  have hx : ZPoly.evalR [(n₀ : ℤ), 1] ((n : ℝ) - n₀) = n := by
    simp only [ZPoly.evalIn_cons, ZPoly.evalIn_nil]
    push_cast
    ring
  change ZPoly.evalR _ _ = ZPoly.evalR _ _ at hr
  rw [ZPoly.evalR_mul, ZPoly.evalR_smul, ZPoly.evalR_mul, ZPoly.evalR_pow, hx,
    ZPoly.evalR_ffact_natCast n _ m n₀ (by push_cast; ring)] at hr
  have hf : (n.descFactorial m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (hmn.trans hn)).ne'
  have hS : distinctSum m B = ((n : ℝ)⁻¹ ^ m * n.descFactorial m) • distinctMean m A := by
    have h2 := distinctMean_smul (n : ℝ)⁻¹ m A
    rw [mul_smul, smul_comm, ← h2, distinctMean, smul_smul, mul_inv_cancel₀ hf, one_smul]
  convert e2 using 1
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hQ.ne', one_smul, hS, smul_smul]
  congr 2
  rw [inv_pow]
  field_simp
  linarith

end RechtReAMGM.DegreeSix.Core
