module

public import Lyons1406DppMixture.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Matrix Determinant Expansions, PSD Stability, and DPP Existence

Proves:
- `det_col_mix_sum` & `det_mixCols_one`: Multiaffine column-expansion and block-triangular
  principal-minor determinant identities.
- `det_diagonal_add` (Claim 3a) and `det_diagonal_add_conjTranspose_mul_ne_zero` (Claim 3b).
- `det_one_sub_add_mul_diagonal_eq` & `genPoly_isDetProb_eq_det` (Claim 1a).
- `det_one_sub_add_mul_diagonal_ne_zero` (Claim 1b, via Hermitian PSD square root + Sylvester).
- `genPoly_proj_dpp_eq_det` (Claim 2, via Sylvester's determinant identity for any `Uᴴ * U = 1`).
- `exists_isDetProb_impl`: Macchi–Soshnikov existence of determinantal probability measures
  for every Hermitian positive contraction `0 ≤ K ≤ I`.
-/

@[expose] public section

open Matrix MvPolynomial
open scoped ComplexOrder

namespace Lyons1406DppMixture

/-- Column-mixing matrix: column `j` is column `j` of `A` if `j ∈ S`, else column `j` of `B`. -/
def mixCols {n : Type*} [DecidableEq n] (A B : Matrix n n ℂ) (S : Finset n) : Matrix n n ℂ :=
  Matrix.of fun i j => if j ∈ S then A i j else B i j

private lemma det_col_mix_sum_aux {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (w : n → ℂ) :
    ∀ (T : Finset n) (B : Matrix n n ℂ),
      (Matrix.of fun i j => if j ∈ T then B i j + w j * A i j else B i j).det =
        ∑ S ∈ T.powerset, (∏ j ∈ S, w j) * (mixCols A B S).det := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
      intro B
      simp [mixCols]
  | @insert a T ha ih =>
      intro B
      let N : Matrix n n ℂ :=
        Matrix.of fun i j => if j ∈ T then B i j + w j * A i j else B i j
      have hupd : (Matrix.of fun i j => if j ∈ insert a T then B i j + w j * A i j else B i j) =
          N.updateCol a (fun i => B i a + w a * A i a) := by
        ext i j
        by_cases hja : j = a
        · subst hja; simp [N]
        · simp [N, hja]
      have hupdB : N.updateCol a (fun i => B i a) = N := by
        ext i j
        by_cases hja : j = a
        · subst hja; simp [N, ha]
        · simp [N, hja]
      have hupdA : N.updateCol a (fun i => A i a) =
          Matrix.of fun i j =>
            if j ∈ T then (B.updateCol a (fun i => A i a)) i j + w j * A i j
            else (B.updateCol a (fun i => A i a)) i j := by
        ext i j
        by_cases hja : j = a
        · subst hja; simp [N, ha]
        · simp [N, hja]
      rw [hupd, show (fun i => B i a + w a * A i a) = (fun i => B i a) + w a • (fun i => A i a) from rfl,
        Matrix.det_updateCol_add, Matrix.det_updateCol_smul, hupdB, hupdA, ih B,
        ih (B.updateCol a (fun i => A i a))]
      rw [Finset.powerset_insert, Finset.sum_union]
      · congr 1
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          have hM : mixCols A (B.updateCol a fun i => A i a) S = mixCols A B (insert a S) := by
            ext i j
            by_cases hja : j = a
            · subst hja; simp [mixCols, haS]
            · simp [mixCols, hja]
          rw [Finset.prod_insert haS, mul_assoc, hM]
        · intro S₁ hS₁ S₂ hS₂ hEq
          have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun X => X.erase a) hEq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      · rw [Finset.disjoint_left]
        intro S hST hSim
        rcases Finset.mem_image.mp hSim with ⟨S', _, rfl⟩
        exact ha (Finset.mem_powerset.mp hST (Finset.mem_insert_self a S'))

/-- Multiaffine column-expansion identity for `B + A * diagonal w`. -/
lemma det_col_mix_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (w : n → ℂ) :
    (B + A * diagonal w).det =
      ∑ S : Finset n, (∏ j ∈ S, w j) * (mixCols A B S).det := by
  have hM : B + A * diagonal w =
      Matrix.of fun i j => if j ∈ (Finset.univ : Finset n) then B i j + w j * A i j else B i j := by
    ext i j
    simp [Matrix.mul_diagonal, mul_comm]
  rw [hM, det_col_mix_sum_aux A w Finset.univ B]
  simp

/-- Block-triangular principal-minor identity: replacing columns outside `J` by standard basis
columns reduces the determinant to `det(A_{J,J})`. -/
lemma det_mixCols_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (J : Finset n) :
    (mixCols A 1 J).det =
      (A.submatrix (fun i : J => (i : n)) (fun j : J => (j : n))).det := by
  let e : {k : n // k ∈ J} ⊕ {k : n // k ∉ J} ≃ n := Equiv.sumCompl (fun k => k ∈ J)
  rw [← Matrix.det_submatrix_equiv_self e]
  have hblk : (mixCols A 1 J).submatrix e e =
      Matrix.fromBlocks
        (A.submatrix (fun i : J => (i : n)) (fun j : J => (j : n)))
        (0 : Matrix {k : n // k ∈ J} {k : n // k ∉ J} ℂ)
        (A.submatrix (fun i : {k : n // k ∉ J} => (i : n)) (fun j : J => (j : n)))
        (1 : Matrix {k : n // k ∉ J} {k : n // k ∉ J} ℂ) := by
    ext i j
    rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp [e, mixCols, hj]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [e, mixCols, hj, Matrix.one_apply_ne hij]
    · simp [e, mixCols, hj]
    · simp [e, mixCols, hj, Matrix.one_apply, Subtype.ext_iff]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- **Claim 3(a):** `det(diagonal y + A) = ∑_J (∏_{k ∉ J} y_k) det(A_{J,J})`. -/
lemma det_diagonal_add {n : Type*} [Fintype n] [DecidableEq n]
    (y : n → ℂ) (A : Matrix n n ℂ) :
    (diagonal y + A).det =
      ∑ J : Finset n, (∏ k ∈ Jᶜ, y k) *
        (A.submatrix (fun i : J => (i : n)) (fun j : J => (j : n))).det := by
  have h1 : diagonal y + A = A + (1 : Matrix n n ℂ) * diagonal y := by
    simp [add_comm]
  rw [h1, det_col_mix_sum (1 : Matrix n n ℂ) A y]
  let eCompl : Finset n ≃ Finset n :=
    { toFun := compl, invFun := compl, left_inv := compl_compl, right_inv := compl_compl }
  refine Fintype.sum_equiv eCompl _ _ fun S => ?_
  have hmix : mixCols 1 A S = mixCols A 1 Sᶜ := by
    ext i j
    by_cases hj : j ∈ S
    · simp [mixCols, hj]
    · simp [mixCols, hj]
  have hcompl : (Sᶜ : Finset n)ᶜ = S := compl_compl S
  change (∏ j ∈ S, y j) * (mixCols 1 A S).det =
    (∏ k ∈ (Sᶜ : Finset n)ᶜ, y k) *
      (A.submatrix (fun i : (Sᶜ : Finset n) => (i : n)) (fun j : (Sᶜ : Finset n) => (j : n))).det
  rw [hcompl, hmix, det_mixCols_one]

/-- **Claim 1(a) matrix expansion:** `det(1 - D + D * diagonal w) = ∑_R det(D_{R,R}) ∏_{r ∈ R} (w_r - 1)`. -/
lemma det_one_sub_add_mul_diagonal_eq {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℂ) (w : n → ℂ) :
    (1 - D + D * diagonal w).det =
      ∑ R : Finset n,
        (D.submatrix (fun i : R => (i : n)) (fun j : R => (j : n))).det *
          ∏ r ∈ R, (w r - 1) := by
  have h1 : 1 - D + D * diagonal w =
      diagonal (fun _ : n => (1 : ℂ)) + D * diagonal (fun k => w k - 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.mul_diagonal]; ring
    · simp [Matrix.mul_diagonal, hij]; ring
  rw [h1, det_diagonal_add]
  refine Finset.sum_congr rfl fun R _ => ?_
  have hsub : (D * diagonal (fun k => w k - 1)).submatrix
      (fun i : R => (i : n)) (fun j : R => (j : n)) =
      (D.submatrix (fun i : R => (i : n)) (fun j : R => (j : n))) *
        diagonal (fun j : R => w (j : n) - 1) := by
    ext i j
    simp [Matrix.mul_diagonal]
  rw [Finset.prod_const_one, one_mul, hsub, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  exact Finset.prod_coe_sort R (fun r => w r - 1)

/-- **Claim 1(a):** For any determinantal probability measure `IsDetProb K p`,
`aeval w (genPoly p) = det(1 - K + K * diagonal w)`. -/
lemma genPoly_isDetProb_eq_det {E : Type*} [Fintype E] [DecidableEq E]
    {K : Matrix E E ℂ} {p : Finset E → ℝ} (hp : IsDetProb K p) (w : E → ℂ) :
    aeval w (genPoly p) = (1 - K + K * diagonal w).det := by
  rw [det_one_sub_add_mul_diagonal_eq]
  have hgen : aeval w (genPoly p) = ∑ S : Finset E, (p S : ℂ) * ∏ e ∈ S, w e := by
    simp [genPoly, map_sum, map_mul, map_prod]
  rw [hgen]
  have hexp : ∀ S : Finset E, ∏ e ∈ S, w e = ∑ R ∈ S.powerset, ∏ r ∈ R, (w r - 1) := by
    intro S
    have h1 : ∏ e ∈ S, w e = ∏ e ∈ S, ((w e - 1) + 1) :=
      Finset.prod_congr rfl fun e _ => by ring
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun R _ => ?_
    simp
  simp_rw [hexp, Finset.mul_sum, ← hp.2, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
    (fun x hx => by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
        Finset.mem_powerset] at hx ⊢
      exact hx)
    (fun x₁ _ x₂ _ hEq => by cases x₁; cases x₂; simp at hEq; rcases hEq with ⟨rfl, rfl⟩; rfl)
    (fun y hy => ⟨⟨y.2, y.1⟩, by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
        Finset.mem_powerset] at hy ⊢
      exact hy, rfl⟩)
    (fun _ _ => rfl)

/-- **Claim 2:** For any `U : Matrix E ι ℂ` with `Uᴴ * U = 1`, `K : Finset ι`, and `pH`
satisfying `IsDetProb (U * diagonal 1_K * Uᴴ) pH`, its generating polynomial is
`aeval z (genPoly pH) = det((Uᴴ * diagonal z * U)_{K,K})`. -/
lemma genPoly_proj_dpp_eq_det {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (U : Matrix E ι ℂ) (hU : Uᴴ * U = 1) (K : Finset ι)
    {p : Finset E → ℝ}
    (hp : IsDetProb (U * diagonal (fun k => if k ∈ K then (1 : ℂ) else 0) * Uᴴ) p)
    (z : E → ℂ) :
    aeval z (genPoly p) =
      ((Uᴴ * diagonal z * U).submatrix (fun i : K => (i : ι)) (fun j : K => (j : ι))).det := by
  rw [genPoly_isDetProb_eq_det hp]
  let Λ : Matrix ι ι ℂ := diagonal (fun k => if k ∈ K then (1 : ℂ) else 0)
  have h1 : 1 - U * Λ * Uᴴ + (U * Λ * Uᴴ) * diagonal z =
      1 + (U * Λ) * (Uᴴ * (diagonal z - 1)) := by
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [h1, Matrix.det_one_add_mul_comm]
  have h2 : 1 + (Uᴴ * (diagonal z - 1)) * (U * Λ) = mixCols (Uᴴ * diagonal z * U) 1 K := by
    have hmul : (Uᴴ * (diagonal z - 1)) * (U * Λ) = (Uᴴ * diagonal z * U - 1) * Λ := by
      calc (Uᴴ * (diagonal z - 1)) * (U * Λ)
          = (Uᴴ * diagonal z - Uᴴ) * (U * Λ) := by rw [Matrix.mul_sub, Matrix.mul_one]
        _ = Uᴴ * diagonal z * U * Λ - (Uᴴ * U) * Λ := by
            simp only [Matrix.sub_mul, Matrix.mul_assoc]
        _ = (Uᴴ * diagonal z * U - 1) * Λ := by rw [hU, Matrix.sub_mul]
    rw [hmul]
    ext i j
    by_cases hj : j ∈ K
    · simp [Λ, mixCols, hj, Matrix.mul_diagonal]
    · simp [Λ, mixCols, hj, Matrix.mul_diagonal]
  rw [h2, det_mixCols_one]

/-- Every Hermitian positive semidefinite complex matrix has a Hermitian square root `S * S = D`. -/
lemma exists_hermitian_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ∃ S : Matrix n n ℂ, S.IsHermitian ∧ S * S = D := by
  let V : Matrix n n ℂ := hD.1.eigenvectorUnitary
  let d : n → ℂ := fun i => ((Real.sqrt (hD.1.eigenvalues i) : ℝ) : ℂ)
  let S : Matrix n n ℂ := V * diagonal d * Vᴴ
  have hVU : Vᴴ * V = 1 := Unitary.coe_star_mul_self hD.1.eigenvectorUnitary
  refine ⟨S, ?_, ?_⟩
  · -- `Sᴴ = S`
    change (V * diagonal d * Vᴴ)ᴴ = V * diagonal d * Vᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [d]
    · simp [hij]
  · -- `S * S = D`
    calc S * S = V * diagonal d * (Vᴴ * V) * diagonal d * Vᴴ := by
          simp only [S, Matrix.mul_assoc]
      _ = V * (diagonal d * diagonal d) * Vᴴ := by
          rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun i => ((hD.1.eigenvalues i : ℝ) : ℂ)) * Vᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, d]
            norm_cast
            exact Real.mul_self_sqrt (hD.eigenvalues_nonneg i)
          · simp [hij]
      _ = D := by
          have hspec := hD.1.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at hspec
          exact hspec.symm

/-- Imaginary part of `xᴴ H x` vanishes for any Hermitian matrix `H`. -/
private lemma im_dotProduct_hermitian {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (x : n → ℂ) :
    (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
  have hstar : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
    calc star (star x ⬝ᵥ (H *ᵥ x))
        = star (H *ᵥ x) ⬝ᵥ x := by rw [star_dotProduct, star_star, dotProduct_comm]
      _ = (star x ᵥ* Hᴴ) ⬝ᵥ x := by rw [star_mulVec]
      _ = (star x ᵥ* H) ⬝ᵥ x := by rw [hH.eq]
      _ = star x ⬝ᵥ (H *ᵥ x) := by rw [dotProduct_mulVec]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Imaginary part of `xᴴ (diagonal w) x` equals `∑ k, (w k).im * ‖x k‖^2`. -/
private lemma im_dotProduct_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → ℂ) (x : n → ℂ) :
    (star x ⬝ᵥ (diagonal w *ᵥ x)).im = ∑ k : n, (w k).im * ‖x k‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmul : (starRingEnd ℂ) (x k) * (w k * x k) = w k * ((starRingEnd ℂ) (x k) * x k) := by ring
  rw [hmul, Complex.conj_mul', ← Complex.ofReal_pow]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

/-- **Claim 1(b):** For any Hermitian PSD matrix `D` and `w ∈ ℍ_+^n`,
`det(1 - D + D * diagonal w) ≠ 0`. -/
theorem det_one_sub_add_mul_diagonal_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.PosSemidef) {w : n → ℂ} (hw : ∀ k, 0 < (w k).im) :
    (1 - D + D * diagonal w).det ≠ 0 := by
  rcases exists_hermitian_sqrt hD with ⟨S, hSH, hSS⟩
  have hdet : (1 - D + D * diagonal w).det = (1 - D + S * diagonal w * S).det := by
    have h1 : 1 - D + D * diagonal w = 1 + S * (S * (diagonal w - 1)) := by
      calc 1 - D + D * diagonal w = 1 + D * (diagonal w - 1) := by
            simp only [mul_sub, mul_one]; abel
        _ = 1 + S * (S * (diagonal w - 1)) := by rw [← hSS, Matrix.mul_assoc]
    have h2 : 1 - D + S * diagonal w * S = 1 + (S * (diagonal w - 1)) * S := by
      calc 1 - D + S * diagonal w * S = 1 - S * S + S * diagonal w * S := by rw [hSS]
        _ = 1 + (S * (diagonal w - 1)) * S := by
            simp only [mul_sub, sub_mul, mul_one, Matrix.mul_assoc]; abel
    rw [h1, h2, Matrix.det_one_add_mul_comm]
  rw [hdet]
  intro h0
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨x, hx_ne, hMx⟩
  have hquad : star x ⬝ᵥ ((1 - D + S * diagonal w * S) *ᵥ x) = 0 := by
    rw [hMx, dotProduct_zero]
  have hsplit : star x ⬝ᵥ ((1 - D + S * diagonal w * S) *ᵥ x) =
      star x ⬝ᵥ ((1 - D) *ᵥ x) + star (S *ᵥ x) ⬝ᵥ (diagonal w *ᵥ (S *ᵥ x)) := by
    rw [Matrix.add_mulVec, dotProduct_add]
    congr 1
    have hSx : star x ᵥ* S = star (S *ᵥ x) := by rw [star_mulVec, hSH.eq]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec, hSx]
  have him0 : (star x ⬝ᵥ ((1 - D) *ᵥ x) + star (S *ᵥ x) ⬝ᵥ (diagonal w *ᵥ (S *ᵥ x))).im = 0 := by
    rw [← hsplit, hquad, Complex.zero_im]
  have hH1D : (1 - D).IsHermitian := Matrix.isHermitian_one.sub hD.1
  rw [Complex.add_im, im_dotProduct_hermitian hH1D x, zero_add, im_dotProduct_diagonal] at him0
  have hSx0 : S *ᵥ x = 0 := by
    ext k
    have hterm : (w k).im * ‖(S *ᵥ x) k‖ ^ 2 = 0 := by
      have hnn : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ (w j).im * ‖(S *ᵥ x) j‖ ^ 2 :=
        fun j _ => mul_nonneg (le_of_lt (hw j)) (sq_nonneg _)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp him0 k (Finset.mem_univ k)
    have hnorm : ‖(S *ᵥ x) k‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hw k))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hDx0 : D *ᵥ x = 0 := by
    rw [← hSS, ← Matrix.mulVec_mulVec, hSx0, Matrix.mulVec_zero]
  have hx0 : x = 0 := by
    have h3 : (1 - D + S * diagonal w * S) *ᵥ x = x := by
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hDx0, sub_zero,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSx0,
        Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    rw [← h3, hMx]
  exact hx_ne hx0

/-- **Claim 3(b):** For any `U : Matrix E ι ℂ`, `y ∈ ℍ_+^ι`, and `z ∈ ℍ_+^E`,
`det(diagonal y + Uᴴ * diagonal z * U) ≠ 0`. -/
theorem det_diagonal_add_conjTranspose_mul_ne_zero {E ι : Type*}
    [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (U : Matrix E ι ℂ) {y : ι → ℂ} {z : E → ℂ}
    (hy : ∀ k, 0 < (y k).im) (hz : ∀ e, 0 < (z e).im) :
    (diagonal y + Uᴴ * diagonal z * U).det ≠ 0 := by
  intro h0
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨x, hx_ne, hMx⟩
  have hquad : star x ⬝ᵥ ((diagonal y + Uᴴ * diagonal z * U) *ᵥ x) = 0 := by
    rw [hMx, dotProduct_zero]
  have hsplit : star x ⬝ᵥ ((diagonal y + Uᴴ * diagonal z * U) *ᵥ x) =
      star x ⬝ᵥ (diagonal y *ᵥ x) + star (U *ᵥ x) ⬝ᵥ (diagonal z *ᵥ (U *ᵥ x)) := by
    rw [Matrix.add_mulVec, dotProduct_add]
    congr 1
    calc star x ⬝ᵥ ((Uᴴ * diagonal z * U) *ᵥ x)
        = star x ⬝ᵥ (Uᴴ *ᵥ (diagonal z *ᵥ (U *ᵥ x))) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (star x ᵥ* Uᴴ) ⬝ᵥ (diagonal z *ᵥ (U *ᵥ x)) := by rw [dotProduct_mulVec]
      _ = star (U *ᵥ x) ⬝ᵥ (diagonal z *ᵥ (U *ᵥ x)) := by rw [star_mulVec]
  have him0 : (∑ k : ι, (y k).im * ‖x k‖ ^ 2) + (∑ e : E, (z e).im * ‖(U *ᵥ x) e‖ ^ 2) = 0 := by
    have h := congrArg Complex.im (hsplit.symm.trans hquad)
    rw [Complex.add_im, im_dotProduct_diagonal, im_dotProduct_diagonal, Complex.zero_im] at h
    exact h
  have hex : ∃ k : ι, x k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx_ne (funext hall)
  rcases hex with ⟨k₀, hk₀⟩
  have hpos_y : 0 < ∑ k : ι, (y k).im * ‖x k‖ ^ 2 := by
    refine Finset.sum_pos' (fun k _ => mul_nonneg (le_of_lt (hy k)) (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (hy k₀) (sq_pos_of_pos (norm_pos_iff.mpr hk₀))⟩
  have hnn_z : 0 ≤ ∑ e : E, (z e).im * ‖(U *ᵥ x) e‖ ^ 2 :=
    Finset.sum_nonneg fun e _ => mul_nonneg (le_of_lt (hz e)) (sq_nonneg _)
  linarith

/-- Multiaffine coefficient uniqueness over `ℂ`: if two multiaffine sums agree for all `t : E → ℂ`,
their coefficients are equal. -/
lemma multiaffine_coeff_unique {E : Type*} [Fintype E] [DecidableEq E]
    (a b : Finset E → ℂ)
    (heq : ∀ t : E → ℂ, (∑ R : Finset E, a R * ∏ e ∈ R, t e) =
      ∑ R : Finset E, b R * ∏ e ∈ R, t e) :
    ∀ R : Finset E, a R = b R := by
  have hdiff : ∀ (m : ℕ) (R : Finset E), R.card ≤ m → a R - b R = 0 := by
    intro m
    induction m with
    | zero =>
        intro R hR
        have hRe : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hR)
        subst hRe
        have h0 := heq (fun _ => 0)
        have hsum : ∀ c : Finset E → ℂ, (∑ S : Finset E, c S * ∏ _e ∈ S, (0 : ℂ)) = c ∅ := by
          intro c
          rw [Finset.sum_eq_single ∅]
          · simp
          · intro S _ hSne
            rcases Finset.nonempty_iff_ne_empty.mpr hSne with ⟨e, he⟩
            rw [Finset.prod_eq_zero he rfl, mul_zero]
          · intro h; exact absurd (Finset.mem_univ ∅) h
        rw [hsum a, hsum b] at h0
        exact sub_eq_zero.mpr h0
    | succ m ih =>
        intro R hR
        let t : E → ℂ := fun e => if e ∈ R then 1 else 0
        have h0 := sub_eq_zero.mpr (heq t)
        rw [← Finset.sum_sub_distrib] at h0
        have hterm : ∀ S : Finset E, (a S * ∏ e ∈ S, t e) - (b S * ∏ e ∈ S, t e) =
            (a S - b S) * (if S ⊆ R then 1 else 0) := by
          intro S
          rw [← sub_mul]
          congr 1
          by_cases hSR : S ⊆ R
          · simp only [hSR, ↓reduceIte]
            exact Finset.prod_eq_one fun e he => by simp [t, hSR he]
          · simp only [hSR, ↓reduceIte]
            rw [Finset.not_subset] at hSR
            rcases hSR with ⟨e, heS, heR⟩
            exact Finset.prod_eq_zero heS (by simp [t, heR])
        simp_rw [hterm] at h0
        have hsingle : (∑ S : Finset E, (a S - b S) * if S ⊆ R then 1 else 0) = a R - b R := by
          rw [Finset.sum_eq_single R]
          · simp
          · intro S _ hSne
            by_cases hSR : S ⊆ R
            · have hlt : S.card < R.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hSR, hSne⟩)
              rw [ih S (by omega), zero_mul]
            · simp [hSR]
          · intro h; exact absurd (Finset.mem_univ R) h
        rw [hsingle] at h0
        exact h0
  intro R
  exact sub_eq_zero.mp (hdiff R.card R le_rfl)

/-- Helper: `det(mixCols K (1 - K) S)` is real and nonnegative for strictly contractive `0 < K < I`. -/
private lemma det_mixCols_posDef {E : Type*} [Fintype E] [DecidableEq E]
    {K : Matrix E E ℂ} (hK0 : K.PosDef) (hK1 : (1 - K).PosDef) (S : Finset E) :
    0 ≤ (mixCols K (1 - K) S).det := by
  let e : {x : E // x ∈ S} ⊕ {x : E // x ∉ S} ≃ E := Equiv.sumCompl (fun x => x ∈ S)
  rw [← Matrix.det_submatrix_equiv_self e]
  let A : Matrix {x : E // x ∈ S} {x : E // x ∈ S} ℂ :=
    K.submatrix (fun i => (i : E)) (fun j => (j : E))
  let B : Matrix {x : E // x ∈ S} {x : E // x ∉ S} ℂ :=
    K.submatrix (fun i => (i : E)) (fun j => (j : E))
  let D : Matrix {x : E // x ∉ S} {x : E // x ∉ S} ℂ :=
    (1 - K).submatrix (fun i => (i : E)) (fun j => (j : E))
  have hblk : (mixCols K (1 - K) S).submatrix e e = Matrix.fromBlocks A (-B) Bᴴ D := by
    ext i j
    rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp [e, mixCols, hj, A]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [e, mixCols, hj, B, Matrix.one_apply_ne hij]
    · have hKeq := congrFun (congrFun hK0.1.eq i) j
      simp only [Matrix.conjTranspose_apply] at hKeq
      simp [e, mixCols, hj, B, Matrix.conjTranspose_apply, ← hKeq]
    · simp [e, mixCols, hj, D]
  rw [hblk]
  have hA : A.PosDef := hK0.submatrix Subtype.val_injective
  have hD : D.PosDef := hK1.submatrix Subtype.val_injective
  have hA_det_pos : 0 < A.det := hA.det_pos
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hA_det_pos)
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hA_unit
  rw [Matrix.det_fromBlocks₁₁ A (-B) Bᴴ D]
  have hschur_eq : D - Bᴴ * ⅟A * (-B) = D + Bᴴ * A⁻¹ * B := by
    rw [Matrix.invOf_eq_nonsing_inv, Matrix.mul_neg, sub_neg_eq_add]
  rw [hschur_eq]
  have hBA : (Bᴴ * A⁻¹ * B).PosSemidef := by
    simpa [Matrix.mul_assoc] using hA.inv.posSemidef.conjTranspose_mul_mul_same B
  have hschur_pd : (D + Bᴴ * A⁻¹ * B).PosDef := hD.add_posSemidef hBA
  exact le_of_lt (mul_pos hA_det_pos hschur_pd.det_pos)

/-- **Existence of determinantal probability measures** (Macchi–Soshnikov):
Every Hermitian positive contraction `0 ≤ K ≤ I` admits a determinantal probability measure
`IsDetProb K p` on `2^E`. -/
theorem exists_isDetProb_impl {E : Type*} [Fintype E] [DecidableEq E]
    (K : Matrix E E ℂ) (hK0 : K.PosSemidef) (hK1 : (1 - K).PosSemidef) :
    ∃ p : Finset E → ℝ, IsDetProb K p := by
  -- For each `S`, `det(mixCols K (1 - K) S)` is real and nonnegative by ε-regularization.
  have hdet_nonneg : ∀ S : Finset E, 0 ≤ (mixCols K (1 - K) S).det := by
    intro S
    let f : ℝ → ℂ := fun t =>
      (mixCols (((1 - 2 * t : ℝ) : ℂ) • K + ((t : ℝ) : ℂ) • (1 : Matrix E E ℂ))
        (1 - (((1 - 2 * t : ℝ) : ℂ) • K + ((t : ℝ) : ℂ) • (1 : Matrix E E ℂ))) S).det
    have hf_cont : Continuous f := by
      have hM : Continuous fun t : ℝ =>
          mixCols (((1 - 2 * t : ℝ) : ℂ) • K + ((t : ℝ) : ℂ) • (1 : Matrix E E ℂ))
            (1 - (((1 - 2 * t : ℝ) : ℂ) • K + ((t : ℝ) : ℂ) • (1 : Matrix E E ℂ))) S := by
        refine continuous_matrix fun i j => ?_
        have hlin : Continuous fun t : ℝ =>
            ((1 - 2 * t : ℝ) : ℂ) * K i j + (t : ℂ) * (1 : Matrix E E ℂ) i j := by
          have hc1 : Continuous fun t : ℝ => ((1 - 2 * t : ℝ) : ℂ) :=
            Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_id))
          have hc2 : Continuous fun t : ℝ => (t : ℂ) := Complex.continuous_ofReal
          exact (hc1.mul continuous_const).add (hc2.mul continuous_const)
        by_cases hj : j ∈ S
        · simpa only [mixCols, Matrix.of_apply, hj, ↓reduceIte, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul] using hlin
        · simp only [mixCols, Matrix.of_apply, hj, ↓reduceIte, Matrix.sub_apply, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul]
          exact continuous_const.sub hlin
      exact hM.matrix_det
    have hf0 : f 0 = (mixCols K (1 - K) S).det := by
      simp [f]
    have hseq_tend : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 3)) Filter.atTop (nhds 0) := by
      have hbase := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 2)
      refine hbase.congr fun m => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
      ring
    have hf_tend : Filter.Tendsto (fun m : ℕ => f ((1 : ℝ) / ((m : ℝ) + 3))) Filter.atTop (nhds (f 0)) :=
      (hf_cont.tendsto 0).comp hseq_tend
    have hf_nn : ∀ m : ℕ, 0 ≤ f ((1 : ℝ) / ((m : ℝ) + 3)) := by
      intro m
      let t : ℝ := 1 / ((m : ℝ) + 3)
      have ht_pos : 0 < t := by positivity
      have h12t_nn : 0 ≤ 1 - 2 * t := by
        have hm : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hlt : 2 * t ≤ 2 / 3 := by
          dsimp [t]; rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      have hKt0 : ((((1 - 2 * t : ℝ) : ℂ) • K + ((t : ℝ) : ℂ) • (1 : Matrix E E ℂ))).PosDef := by
        have h1 : (((1 - 2 * t : ℝ) : ℂ) • K).PosSemidef := by
          have : ((1 - 2 * t : ℝ) : ℂ) • K = (1 - 2 * t) • K := by ext i j; simp [Complex.real_smul]
          rw [this]
          exact hK0.smul h12t_nn
        have h2 : (((t : ℝ) : ℂ) • (1 : Matrix E E ℂ)).PosDef := by
          have : ((t : ℝ) : ℂ) • (1 : Matrix E E ℂ) = t • (1 : Matrix E E ℂ) := by
            ext i j; simp [Complex.real_smul]
          rw [this]
          exact Matrix.PosDef.one.smul ht_pos
        rw [add_comm]
        exact h2.add_posSemidef h1
      have hKt1 : (1 - (((1 - 2 * t : ℝ) : ℂ) • K + ((t : ℝ) : ℂ) • (1 : Matrix E E ℂ))).PosDef := by
        have heq : 1 - (((1 - 2 * t : ℝ) : ℂ) • K + ((t : ℝ) : ℂ) • (1 : Matrix E E ℂ)) =
            t • (1 : Matrix E E ℂ) + (1 - 2 * t) • (1 - K) := by
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Complex.real_smul]
          push_cast
          ring
        rw [heq]
        exact (Matrix.PosDef.one.smul ht_pos).add_posSemidef (hK1.smul h12t_nn)
      exact det_mixCols_posDef hKt0 hKt1 S
    have hre_nn : 0 ≤ (f 0).re :=
      ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hf_tend)
        (Filter.Eventually.of_forall fun m => (Complex.le_def.mp (hf_nn m)).1)
    have him_eq : (f 0).im = 0 := by
      have hconst : Filter.Tendsto (fun m : ℕ => (f ((1 : ℝ) / ((m : ℝ) + 3))).im) Filter.atTop (nhds 0) := by
        have heq : (fun m : ℕ => (f ((1 : ℝ) / ((m : ℝ) + 3))).im) = fun _ => (0 : ℝ) :=
          funext fun m => ((Complex.le_def.mp (hf_nn m)).2).symm
        rw [heq]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hf_tend) hconst
    rw [← hf0, Complex.le_def]
    exact ⟨hre_nn, him_eq.symm⟩
  -- Define `p S := (det(mixCols K (1 - K) S)).re`.
  let p : Finset E → ℝ := fun S => ((mixCols K (1 - K) S).det).re
  have hp_cast : ∀ S : Finset E, (p S : ℂ) = (mixCols K (1 - K) S).det := by
    intro S
    have h := Complex.le_def.mp (hdet_nonneg S)
    exact Complex.ext rfl (by simpa using h.2)
  refine ⟨p, fun S => (Complex.le_def.mp (hdet_nonneg S)).1, ?_⟩
  -- Match coefficients of `∏_{e ∈ R} t_e` in both expansions of `det(1 - K + K * diag(1 + t))`.
  have hpoly_eq : ∀ t : E → ℂ,
      (∑ R : Finset E, (∑ S : Finset E with R ⊆ S, (p S : ℂ)) * ∏ e ∈ R, t e) =
      ∑ R : Finset E, (K.submatrix (fun i : R => (i : E)) (fun j : R => (j : E))).det *
        ∏ e ∈ R, t e := by
    intro t
    have hRHS : (∑ R : Finset E, (K.submatrix (fun i : R => (i : E)) (fun j : R => (j : E))).det *
          ∏ e ∈ R, t e) = (1 - K + K * diagonal (fun e => 1 + t e)).det := by
      rw [det_one_sub_add_mul_diagonal_eq]
      refine Finset.sum_congr rfl fun R _ => ?_
      simp
    have hLHS : (1 - K + K * diagonal (fun e => 1 + t e)).det =
        ∑ S : Finset E, (p S : ℂ) * ∏ e ∈ S, (1 + t e) := by
      rw [det_col_mix_sum K (1 - K) (fun e => 1 + t e)]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hp_cast S, mul_comm]
    rw [hRHS, hLHS]
    have hexp : ∀ S : Finset E, ∏ e ∈ S, (1 + t e) = ∑ R ∈ S.powerset, ∏ r ∈ R, t r := by
      intro S
      have h1 : ∏ e ∈ S, (1 + t e) = ∏ e ∈ S, (t e + 1) :=
        Finset.prod_congr rfl fun e _ => add_comm _ _
      rw [h1, Finset.prod_add]
      simp
    simp_rw [hexp, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
      (fun x hx => by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
          Finset.mem_powerset] at hx ⊢
        exact hx)
      (fun x₁ _ x₂ _ hEq => by cases x₁; cases x₂; simp at hEq; rcases hEq with ⟨rfl, rfl⟩; rfl)
      (fun y hy => ⟨⟨y.2, y.1⟩, by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
          Finset.mem_powerset] at hy ⊢
        exact hy, rfl⟩)
      (fun _ _ => rfl)
  exact multiaffine_coeff_unique _ _ hpoly_eq

end Lyons1406DppMixture
