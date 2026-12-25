module

public import Lyons1406DppMixture.Defs
public import Lyons1406DppMixture.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Part 1 Counterexample (Finite `E = Fin 4`): Non-Determinantality of `𝔼_{K ~ P^D}[P^{H_K}]`

Resolves Part 1 of Russell Lyons, ICM 2014, §2.5 (`arXiv:1406.2707`, p. 8) in the negative on
`E = ι = Fin 4` with an explicit rational orthogonal matrix `U` (`3U` integer) and rank-2
positive contraction `0 ≤ D ≤ I` (`3D` integer, eigenvalues `1, 1/3, 0, 0`):
the mixture `μ = 𝔼_{K ~ P^D}[P^{H_K}]` fails `IsDetProb Q μ` for **every** complex matrix
`Q : Matrix (Fin 4) (Fin 4) ℂ` (Hermitian or non-Hermitian).

Also exports `isDetProb_eq_det_mixCols` and `isDetProb_unique` (reused in `Kolmogorov.lean`
and `Countable.lean`).
-/

@[expose] public section

open Matrix MvPolynomial
open scoped ComplexOrder

namespace Lyons1406DppMixture

/-- Uniqueness formula for any finite determinantal probability measure:
if `IsDetProb K p`, then `(p S : ℂ) = det(mixCols K (1 - K) S)` for every `S : Finset E`. -/
theorem isDetProb_eq_det_mixCols {E : Type*} [Fintype E] [DecidableEq E]
    {K : Matrix E E ℂ} {p : Finset E → ℝ} (hp : IsDetProb K p) (S : Finset E) :
    (p S : ℂ) = (mixCols K (1 - K) S).det := by
  refine multiaffine_coeff_unique (fun T => (p T : ℂ)) (fun T => (mixCols K (1 - K) T).det)
    (fun z => ?_) S
  have h1 := genPoly_isDetProb_eq_det hp z
  have h2 := det_col_mix_sum K (1 - K) z
  have hgen : aeval z (genPoly p) = ∑ T : Finset E, (p T : ℂ) * ∏ e ∈ T, z e := by
    simp [genPoly, map_sum, map_mul, map_prod]
  rw [hgen] at h1
  rw [h1, h2]
  refine Finset.sum_congr rfl fun T _ => mul_comm _ _

/-- A finite determinantal probability measure is uniquely determined by its kernel `K`. -/
theorem isDetProb_unique {E : Type*} [Fintype E] [DecidableEq E]
    {K : Matrix E E ℂ} {p₁ p₂ : Finset E → ℝ}
    (hp₁ : IsDetProb K p₁) (hp₂ : IsDetProb K p₂) : p₁ = p₂ := by
  ext S
  have h1 := isDetProb_eq_det_mixCols hp₁ S
  have h2 := isDetProb_eq_det_mixCols hp₂ S
  exact Complex.ofReal_injective (h1.trans h2.symm)

/-- Orthonormal basis `U_ce ∈ O(4, ℚ) ⊂ U(4, ℂ)` with entries in `{0, ±1/3, ±2/3}`. -/
noncomputable def U_ce : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / 3 : ℝ) : ℂ) • !![1, 2, 2, 0; 2, -1, 0, -2; 2, 0, -1, 2; 0, -2, 2, 1]

/-- Rank-2 Hermitian positive contraction `D_ce` (eigenvalues `1, 1/3, 0, 0`). -/
noncomputable def D_ce : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / 3 : ℝ) : ℂ) • !![1, 0, 1, 0; 0, 1, 1, 0; 1, 1, 2, 0; 0, 0, 0, 0]

private def B_ce : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; 0, 1; 1, 1; 0, 0]
private def C_ce : Matrix (Fin 4) (Fin 2) ℂ := !![1, 1; -1, 1; 0, -1; 0, 0]
private def E3_ce : Matrix (Fin 4) (Fin 1) ℂ := !![0; 0; 0; 1]

lemma star_U_ce (i j : Fin 4) : star (U_ce i j) = U_ce i j := by
  fin_cases i <;> fin_cases j <;> simp [U_ce]

lemma U_ce_unitary : U_ceᴴ * U_ce = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_U_ce, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [U_ce] <;> norm_num

lemma U_ce_mul_conjTranspose : U_ce * U_ceᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_U_ce, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [U_ce] <;> norm_num

lemma D_ce_posSemidef : D_ce.PosSemidef := by
  have hfac : D_ce = ((1 / 3 : ℝ) : ℂ) • (B_ce * (1 : Matrix (Fin 2) (Fin 2) ℂ) * B_ceᴴ) := by
    rw [Matrix.mul_one]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [D_ce, B_ce]
    norm_num
  rw [hfac]
  exact ((Matrix.PosSemidef.one (n := Fin 2) (R := ℂ)).mul_mul_conjTranspose_same B_ce).smul
    (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 3))

lemma one_sub_D_ce_posSemidef : (1 - D_ce).PosSemidef := by
  have hfac : (1 - D_ce : Matrix (Fin 4) (Fin 4) ℂ) =
      ((1 / 3 : ℝ) : ℂ) • (C_ce * (1 : Matrix (Fin 2) (Fin 2) ℂ) * C_ceᴴ) +
        E3_ce * (1 : Matrix (Fin 1) (Fin 1) ℂ) * E3_ceᴴ := by
    rw [Matrix.mul_one, Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [D_ce, C_ce, E3_ce] <;> norm_num
  rw [hfac]
  exact (((Matrix.PosSemidef.one (n := Fin 2) (R := ℂ)).mul_mul_conjTranspose_same C_ce).smul
    (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 3))).add
    ((Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)).mul_mul_conjTranspose_same E3_ce)

/-- Explicit orthogonal projection `P_K = U_ce * diag(1_K) * U_ceᴴ`. -/
noncomputable def projMat_ce (K : Finset (Fin 4)) : Matrix (Fin 4) (Fin 4) ℂ :=
  U_ce * diagonal (fun k => if k ∈ K then (1 : ℂ) else 0) * U_ceᴴ

lemma projMat_ce_apply (K : Finset (Fin 4)) (i j : Fin 4) :
    projMat_ce K i j = ∑ k : Fin 4, if k ∈ K then U_ce i k * U_ce j k else 0 := by
  simp [projMat_ce, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, star_U_ce]

lemma projMat_ce_posSemidef (K : Finset (Fin 4)) : (projMat_ce K).PosSemidef := by
  have hdiag : (diagonal (fun k : Fin 4 => if k ∈ K then (1 : ℂ) else 0)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k; split_ifs <;> norm_num
  simpa [projMat_ce, Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same U_ce

lemma one_sub_projMat_ce_posSemidef (K : Finset (Fin 4)) : (1 - projMat_ce K).PosSemidef := by
  have hdiag : (diagonal (fun k : Fin 4 => if k ∈ K then (0 : ℂ) else 1)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k; split_ifs <;> norm_num
  have heq : 1 - projMat_ce K = U_ce * diagonal (fun k : Fin 4 => if k ∈ K then (0 : ℂ) else 1) * U_ceᴴ := by
    calc 1 - projMat_ce K
        = U_ce * (1 : Matrix (Fin 4) (Fin 4) ℂ) * U_ceᴴ - projMat_ce K := by
          rw [Matrix.mul_one, U_ce_mul_conjTranspose]
      _ = U_ce * (1 - diagonal (fun k : Fin 4 => if k ∈ K then (1 : ℂ) else 0)) * U_ceᴴ := by
          simp [projMat_ce, Matrix.mul_sub, Matrix.sub_mul]
      _ = U_ce * diagonal (fun k : Fin 4 => if k ∈ K then (0 : ℂ) else 1) * U_ceᴴ := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; by_cases hi : i ∈ K <;> simp [hi]
          · simp [hij]
  rw [heq]
  simpa [Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same U_ce

/-- Explicit formula for `pD_ce K` matching `IsDetProb D_ce` (defined via membership tests). -/
noncomputable def pD_ce (K : Finset (Fin 4)) : ℝ :=
  if (3 : Fin 4) ∈ K then 0
  else if (0 : Fin 4) ∉ K ∧ (1 : Fin 4) ∉ K ∧ (2 : Fin 4) ∈ K then 4 / 9
  else if (0 : Fin 4) ∈ K ∧ (1 : Fin 4) ∈ K ∧ (2 : Fin 4) ∈ K then 0
  else if (0 : Fin 4) ∉ K ∧ (1 : Fin 4) ∉ K ∧ (2 : Fin 4) ∉ K then 0
  else 1 / 9

private lemma det_fin4_eval (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
        M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.isValue]
  norm_num [Fin.succ, Fin.castSucc]
  ring

private lemma pD_eq_pD_ce {pD : Finset (Fin 4) → ℝ} (hpD : IsDetProb D_ce pD) :
    pD = pD_ce := by
  ext K
  apply Complex.ofReal_injective
  rw [isDetProb_eq_det_mixCols hpD K, det_fin4_eval]
  by_cases h0 : (0 : Fin 4) ∈ K <;> by_cases h1 : (1 : Fin 4) ∈ K <;>
    by_cases h2 : (2 : Fin 4) ∈ K <;> by_cases h3 : (3 : Fin 4) ∈ K <;>
    simp [mixCols, D_ce, pD_ce, h0, h1, h2, h3] <;> norm_num

private lemma det_submatrix_singleton {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matrix E E ℂ) (a : E) :
    (M.submatrix (fun i : ({a} : Finset E) => (i : E))
      (fun j : ({a} : Finset E) => (j : E))).det = M a a := by
  let e : Fin 1 ≃ ({a} : Finset E) :=
    { toFun := fun _ => ⟨a, Finset.mem_singleton_self a⟩
      invFun := fun _ => 0
      left_inv := fun x => by fin_cases x; rfl
      right_inv := fun ⟨x, hx⟩ => by
        rw [Finset.mem_singleton] at hx; subst hx; rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  simp [e]

private lemma det_submatrix_pair {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matrix E E ℂ) {a b : E} (hab : a ≠ b) :
    (M.submatrix (fun i : ({a, b} : Finset E) => (i : E))
      (fun j : ({a, b} : Finset E) => (j : E))).det =
      M a a * M b b - M a b * M b a := by
  let e : Fin 2 ≃ ({a, b} : Finset E) :=
    { toFun := fun i => if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
      invFun := fun ⟨x, _⟩ => if x = a then 0 else 1
      left_inv := fun i => by fin_cases i <;> simp [hab.symm]
      right_inv := fun ⟨x, hx⟩ => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp
        · rw [Finset.mem_singleton] at hx'; subst hx'; simp [hab.symm] }
  rw [← Matrix.det_submatrix_equiv_self e]
  simp [Matrix.det_fin_two, e]

private lemma det_submatrix_triple {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matrix E E ℂ) {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (M.submatrix (fun i : ({a, b, c} : Finset E) => (i : E))
      (fun j : ({a, b, c} : Finset E) => (j : E))).det =
      M a a * M b b * M c c - M a a * (M b c * M c b) - M b b * (M a c * M c a) -
        M c c * (M a b * M b a) + M a b * M b c * M c a + M a c * M c b * M b a := by
  let e : Fin 3 ≃ ({a, b, c} : Finset E) :=
    { toFun := fun i =>
        if i = 0 then ⟨a, by simp⟩
        else if i = 1 then ⟨b, by simp⟩
        else ⟨c, by simp⟩
      invFun := fun ⟨x, _⟩ => if x = a then 0 else if x = b then 1 else 2
      left_inv := fun i => by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun ⟨x, hx⟩ => by
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · simp
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · simp [hab.symm]
          · rw [Finset.mem_singleton] at hx2; subst hx2; simp [hac.symm, hbc.symm] }
  rw [← Matrix.det_submatrix_equiv_self e]
  simp [Matrix.det_fin_three, e]
  ring

private lemma sum_pD_ce_mul (f : Finset (Fin 4) → ℂ) :
    (∑ K : Finset (Fin 4), (pD_ce K : ℂ) * f K) =
      (1 / 9 : ℂ) * (f {0} + f {1} + 4 * f {2} + f {0, 1} + f {0, 2} + f {1, 2}) := by
  let S6 : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}
  have hsub : (∑ K : Finset (Fin 4), (pD_ce K : ℂ) * f K) =
      ∑ K ∈ S6, (pD_ce K : ℂ) * f K := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S6) fun K _ hK => ?_
    have h0 : pD_ce K = 0 := by
      simp only [S6, Finset.mem_insert, Finset.mem_singleton, not_or] at hK
      rcases hK with ⟨h1, h2, h3, h4, h5, h6⟩
      by_cases b0 : (0 : Fin 4) ∈ K <;> by_cases b1 : (1 : Fin 4) ∈ K <;>
        by_cases b2 : (2 : Fin 4) ∈ K <;> by_cases b3 : (3 : Fin 4) ∈ K
      all_goals
        solve
        | simp [pD_ce, b0, b1, b2, b3]
        | (exfalso; apply h1; ext x; fin_cases x <;> simp [b0, b1, b2, b3])
        | (exfalso; apply h2; ext x; fin_cases x <;> simp [b0, b1, b2, b3])
        | (exfalso; apply h3; ext x; fin_cases x <;> simp [b0, b1, b2, b3])
        | (exfalso; apply h4; ext x; fin_cases x <;> simp [b0, b1, b2, b3])
        | (exfalso; apply h5; ext x; fin_cases x <;> simp [b0, b1, b2, b3])
        | (exfalso; apply h6; ext x; fin_cases x <;> simp [b0, b1, b2, b3])
    simp [h0]
  rw [hsub]
  have hmem : ∀ (a : Finset (Fin 4)) (s : Finset (Finset (Fin 4))), a ∉ s →
      ∑ x ∈ insert a s, (pD_ce x : ℂ) * f x = (pD_ce a : ℂ) * f a + ∑ x ∈ s, (pD_ce x : ℂ) * f x :=
    fun a s ha => Finset.sum_insert ha
  have h6 : (∑ K ∈ S6, (pD_ce K : ℂ) * f K) =
      (pD_ce {0} : ℂ) * f {0} + (pD_ce {1} : ℂ) * f {1} + (pD_ce {2} : ℂ) * f {2} +
      (pD_ce {0, 1} : ℂ) * f {0, 1} + (pD_ce {0, 2} : ℂ) * f {0, 2} + (pD_ce {1, 2} : ℂ) * f {1, 2} := by
    dsimp [S6]
    rw [hmem _ _ (by decide), hmem _ _ (by decide), hmem _ _ (by decide),
      hmem _ _ (by decide), hmem _ _ (by decide), Finset.sum_singleton]
    ring
  rw [h6]
  have hp0 : (pD_ce {0} : ℂ) = 1 / 9 := by simp [pD_ce]
  have hp1 : (pD_ce {1} : ℂ) = 1 / 9 := by simp [pD_ce]
  have hp2 : (pD_ce {2} : ℂ) = 4 / 9 := by simp [pD_ce]
  have hp01 : (pD_ce {0, 1} : ℂ) = 1 / 9 := by simp [pD_ce]
  have hp02 : (pD_ce {0, 2} : ℂ) = 1 / 9 := by simp [pD_ce]
  have hp12 : (pD_ce {1, 2} : ℂ) = 1 / 9 := by simp [pD_ce]
  rw [hp0, hp1, hp2, hp01, hp02, hp12]
  ring

/-- Every `3 × 3` principal minor of a rank-`≤ 2` projection `projMat_ce K` (`K.card ≤ 2`) is `0`. -/
private lemma det3_projMat_ce_zero (K : Finset (Fin 4))
    (hK : K = {0} ∨ K = {1} ∨ K = {2} ∨ K = {0, 1} ∨ K = {0, 2} ∨ K = {1, 2})
    (a b c : Fin 4) :
    projMat_ce K a a * projMat_ce K b b * projMat_ce K c c -
      projMat_ce K a a * (projMat_ce K b c * projMat_ce K c b) -
      projMat_ce K b b * (projMat_ce K a c * projMat_ce K c a) -
      projMat_ce K c c * (projMat_ce K a b * projMat_ce K b a) +
      projMat_ce K a b * projMat_ce K b c * projMat_ce K c a +
      projMat_ce K a c * projMat_ce K c b * projMat_ce K b a = 0 := by
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [projMat_ce_apply, Fin.sum_univ_four, Finset.mem_singleton, Fin.reduceEq,
      ↓reduceIte, add_zero]
    ring
  · simp only [projMat_ce_apply, Fin.sum_univ_four, Finset.mem_singleton, Fin.reduceEq,
      ↓reduceIte, add_zero, zero_add]
    ring
  · simp only [projMat_ce_apply, Fin.sum_univ_four, Finset.mem_singleton, Fin.reduceEq,
      ↓reduceIte, add_zero, zero_add]
    ring
  · simp only [projMat_ce_apply, Fin.sum_univ_four, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte, add_zero]
    ring
  · simp only [projMat_ce_apply, Fin.sum_univ_four, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte, add_zero]
    ring
  · simp only [projMat_ce_apply, Fin.sum_univ_four, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte, add_zero, zero_add]
    ring

/-- Core pure-algebraic contradiction: if `Q : Matrix (Fin 4) (Fin 4) ℂ` matches the
14 principal minors (4 singletons, 6 pairs, 4 triples) of our witness mixture `μ_ce`,
then `3481 = 3936`, contradiction! Requires ZERO Hermiticity or PSD assumptions on `Q`. -/
theorem not_isDetProb_of_ce_marginals (Q : Matrix (Fin 4) (Fin 4) ℂ)
    (hm0 : Q 0 0 = 13 / 27) (hm1 : Q 1 1 = 5 / 27) (hm2 : Q 2 2 = 2 / 9) (hm3 : Q 3 3 = 4 / 9)
    (hp01 : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 5 / 81)
    (hp02 : Q 0 0 * Q 2 2 - Q 0 2 * Q 2 0 = 5 / 81)
    (hp03 : Q 0 0 * Q 3 3 - Q 0 3 * Q 3 0 = 8 / 81)
    (hp12 : Q 1 1 * Q 2 2 - Q 1 2 * Q 2 1 = 1 / 81)
    (hp13 : Q 1 1 * Q 3 3 - Q 1 3 * Q 3 1 = 4 / 81)
    (hp23 : Q 2 2 * Q 3 3 - Q 2 3 * Q 3 2 = 4 / 81)
    (ht012 : Q 0 0 * Q 1 1 * Q 2 2 - Q 0 0 * (Q 1 2 * Q 2 1) - Q 1 1 * (Q 0 2 * Q 2 0) -
      Q 2 2 * (Q 0 1 * Q 1 0) + Q 0 1 * Q 1 2 * Q 2 0 + Q 0 2 * Q 2 1 * Q 1 0 = 0)
    (ht013 : Q 0 0 * Q 1 1 * Q 3 3 - Q 0 0 * (Q 1 3 * Q 3 1) - Q 1 1 * (Q 0 3 * Q 3 0) -
      Q 3 3 * (Q 0 1 * Q 1 0) + Q 0 1 * Q 1 3 * Q 3 0 + Q 0 3 * Q 3 1 * Q 1 0 = 0)
    (ht023 : Q 0 0 * Q 2 2 * Q 3 3 - Q 0 0 * (Q 2 3 * Q 3 2) - Q 2 2 * (Q 0 3 * Q 3 0) -
      Q 3 3 * (Q 0 2 * Q 2 0) + Q 0 2 * Q 2 3 * Q 3 0 + Q 0 3 * Q 3 2 * Q 2 0 = 0)
    (ht123 : Q 1 1 * Q 2 2 * Q 3 3 - Q 1 1 * (Q 2 3 * Q 3 2) - Q 2 2 * (Q 1 3 * Q 3 1) -
      Q 3 3 * (Q 1 2 * Q 2 1) + Q 1 2 * Q 2 3 * Q 3 1 + Q 1 3 * Q 3 2 * Q 2 1 = 0) :
    False := by
  let R : Matrix (Fin 4) (Fin 4) ℂ := (27 : ℂ) • Q
  have hR00 : R 0 0 = 13 := by simp [R, hm0]; norm_num
  have hR11 : R 1 1 = 5 := by simp [R, hm1]; norm_num
  have hR22 : R 2 2 = 6 := by simp [R, hm2]; norm_num
  have hR33 : R 3 3 = 12 := by simp [R, hm3]; norm_num
  have hA01 : R 0 1 * R 1 0 = 20 := by
    rw [hm0, hm1] at hp01; simp only [R, Matrix.smul_apply, smul_eq_mul]; linear_combination -729 * hp01
  have hA02 : R 0 2 * R 2 0 = 33 := by
    rw [hm0, hm2] at hp02; simp only [R, Matrix.smul_apply, smul_eq_mul]; linear_combination -729 * hp02
  have hA03 : R 0 3 * R 3 0 = 84 := by
    rw [hm0, hm3] at hp03; simp only [R, Matrix.smul_apply, smul_eq_mul]; linear_combination -729 * hp03
  have hA12 : R 1 2 * R 2 1 = 21 := by
    rw [hm1, hm2] at hp12; simp only [R, Matrix.smul_apply, smul_eq_mul]; linear_combination -729 * hp12
  have hA13 : R 1 3 * R 3 1 = 24 := by
    rw [hm1, hm3] at hp13; simp only [R, Matrix.smul_apply, smul_eq_mul]; linear_combination -729 * hp13
  have hA23 : R 2 3 * R 3 2 = 36 := by
    rw [hm2, hm3] at hp23; simp only [R, Matrix.smul_apply, smul_eq_mul]; linear_combination -729 * hp23
  let U0 : ℂ := R 0 1 * R 1 2 * R 2 0
  let U1 : ℂ := R 0 3 * R 3 1 * R 1 0
  let U2 : ℂ := R 0 2 * R 2 3 * R 3 0
  let U3 : ℂ := R 1 3 * R 3 2 * R 2 1
  have hS0 : U0 + R 0 2 * R 2 1 * R 1 0 = 168 := by
    have hmul : (27 : ℂ) ^ 3 * (Q 0 0 * Q 1 1 * Q 2 2 - Q 0 0 * (Q 1 2 * Q 2 1) -
        Q 1 1 * (Q 0 2 * Q 2 0) - Q 2 2 * (Q 0 1 * Q 1 0) +
        Q 0 1 * Q 1 2 * Q 2 0 + Q 0 2 * Q 2 1 * Q 1 0) = 0 := by rw [ht012, mul_zero]
    have hR : R 0 0 * R 1 1 * R 2 2 - R 0 0 * (R 1 2 * R 2 1) - R 1 1 * (R 0 2 * R 2 0) -
        R 2 2 * (R 0 1 * R 1 0) + U0 + R 0 2 * R 2 1 * R 1 0 = 0 := by
      simp only [U0, R, Matrix.smul_apply, smul_eq_mul]; linear_combination hmul
    rw [hR00, hR11, hR22, hA12, hA02, hA01] at hR
    linear_combination hR
  have hS1 : U1 + R 0 1 * R 1 3 * R 3 0 = 192 := by
    have hmul : (27 : ℂ) ^ 3 * (Q 0 0 * Q 1 1 * Q 3 3 - Q 0 0 * (Q 1 3 * Q 3 1) -
        Q 1 1 * (Q 0 3 * Q 3 0) - Q 3 3 * (Q 0 1 * Q 1 0) +
        Q 0 1 * Q 1 3 * Q 3 0 + Q 0 3 * Q 3 1 * Q 1 0) = 0 := by rw [ht013, mul_zero]
    have hR : R 0 0 * R 1 1 * R 3 3 - R 0 0 * (R 1 3 * R 3 1) - R 1 1 * (R 0 3 * R 3 0) -
        R 3 3 * (R 0 1 * R 1 0) + R 0 1 * R 1 3 * R 3 0 + U1 = 0 := by
      simp only [U1, R, Matrix.smul_apply, smul_eq_mul]; linear_combination hmul
    rw [hR00, hR11, hR33, hA13, hA03, hA01] at hR
    linear_combination hR
  have hS2 : U2 + R 0 3 * R 3 2 * R 2 0 = 432 := by
    have hmul : (27 : ℂ) ^ 3 * (Q 0 0 * Q 2 2 * Q 3 3 - Q 0 0 * (Q 2 3 * Q 3 2) -
        Q 2 2 * (Q 0 3 * Q 3 0) - Q 3 3 * (Q 0 2 * Q 2 0) +
        Q 0 2 * Q 2 3 * Q 3 0 + Q 0 3 * Q 3 2 * Q 2 0) = 0 := by rw [ht023, mul_zero]
    have hR : R 0 0 * R 2 2 * R 3 3 - R 0 0 * (R 2 3 * R 3 2) - R 2 2 * (R 0 3 * R 3 0) -
        R 3 3 * (R 0 2 * R 2 0) + U2 + R 0 3 * R 3 2 * R 2 0 = 0 := by
      simp only [U2, R, Matrix.smul_apply, smul_eq_mul]; linear_combination hmul
    rw [hR00, hR22, hR33, hA23, hA03, hA02] at hR
    linear_combination hR
  have hS3 : U3 + R 1 2 * R 2 3 * R 3 1 = 216 := by
    have hmul : (27 : ℂ) ^ 3 * (Q 1 1 * Q 2 2 * Q 3 3 - Q 1 1 * (Q 2 3 * Q 3 2) -
        Q 2 2 * (Q 1 3 * Q 3 1) - Q 3 3 * (Q 1 2 * Q 2 1) +
        Q 1 2 * Q 2 3 * Q 3 1 + Q 1 3 * Q 3 2 * Q 2 1) = 0 := by rw [ht123, mul_zero]
    have hR : R 1 1 * R 2 2 * R 3 3 - R 1 1 * (R 2 3 * R 3 2) - R 2 2 * (R 1 3 * R 3 1) -
        R 3 3 * (R 1 2 * R 2 1) + R 1 2 * R 2 3 * R 3 1 + U3 = 0 := by
      simp only [U3, R, Matrix.smul_apply, smul_eq_mul]; linear_combination hmul
    rw [hR11, hR22, hR33, hA23, hA13, hA12] at hR
    linear_combination hR
  have hP0 : U0 * (R 0 2 * R 2 1 * R 1 0) = 13860 := by
    have h1 : U0 * (R 0 2 * R 2 1 * R 1 0) =
        (R 0 1 * R 1 0) * (R 1 2 * R 2 1) * (R 0 2 * R 2 0) := by dsimp [U0]; ring
    rw [h1, hA01, hA12, hA02]; norm_num
  have hP1 : U1 * (R 0 1 * R 1 3 * R 3 0) = 40320 := by
    have h1 : U1 * (R 0 1 * R 1 3 * R 3 0) =
        (R 0 1 * R 1 0) * (R 1 3 * R 3 1) * (R 0 3 * R 3 0) := by dsimp [U1]; ring
    rw [h1, hA01, hA13, hA03]; norm_num
  have hP2 : U2 * (R 0 3 * R 3 2 * R 2 0) = 99792 := by
    have h1 : U2 * (R 0 3 * R 3 2 * R 2 0) =
        (R 0 2 * R 2 0) * (R 2 3 * R 3 2) * (R 0 3 * R 3 0) := by dsimp [U2]; ring
    rw [h1, hA02, hA23, hA03]; norm_num
  have hP3 : U3 * (R 1 2 * R 2 3 * R 3 1) = 18144 := by
    have h1 : U3 * (R 1 2 * R 2 3 * R 3 1) =
        (R 1 2 * R 2 1) * (R 2 3 * R 3 2) * (R 1 3 * R 3 1) := by dsimp [U3]; ring
    rw [h1, hA12, hA23, hA13]; norm_num
  have sq_neg_imp : ∀ (w : ℂ) (c : ℝ), 0 < c → w ^ 2 = ((-c : ℝ) : ℂ) →
      w.re = 0 ∧ w.im ^ 2 = c := by
    intro w c hc hw
    have hre := congrArg Complex.re hw
    have him := congrArg Complex.im hw
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    have hre0 : w.re = 0 := by
      have hmul0 : w.re * w.im = 0 := by linarith
      rcases mul_eq_zero.mp hmul0 with h | h
      · exact h
      · exfalso; rw [h] at hre; nlinarith
    exact ⟨hre0, by rw [hre0] at hre; linarith⟩
  have hq0 : (U0 - 84) ^ 2 = ((-6804 : ℝ) : ℂ) := by
    push_cast; linear_combination U0 * hS0 - hP0
  have hq1 : (U1 - 96) ^ 2 = ((-31104 : ℝ) : ℂ) := by
    push_cast; linear_combination U1 * hS1 - hP1
  have hq2 : (U2 - 216) ^ 2 = ((-53136 : ℝ) : ℂ) := by
    push_cast; linear_combination U2 * hS2 - hP2
  have hq3 : (U3 - 108) ^ 2 = ((-6480 : ℝ) : ℂ) := by
    push_cast; linear_combination U3 * hS3 - hP3
  rcases sq_neg_imp (U0 - 84) 6804 (by norm_num) hq0 with ⟨hre0, him0⟩
  rcases sq_neg_imp (U1 - 96) 31104 (by norm_num) hq1 with ⟨hre1, him1⟩
  rcases sq_neg_imp (U2 - 216) 53136 (by norm_num) hq2 with ⟨hre2, him2⟩
  rcases sq_neg_imp (U3 - 108) 6480 (by norm_num) hq3 with ⟨hre3, him3⟩
  let z0 : ℝ := (U0 - 84).im / 18
  let z1 : ℝ := (U1 - 96).im / 72
  let z2 : ℝ := (U2 - 216).im / 36
  let z3 : ℝ := (U3 - 108).im / 36
  have hz0 : z0 ^ 2 = 21 := by change ((U0 - 84).im / 18) ^ 2 = 21; rw [div_pow, him0]; norm_num
  have hz1 : z1 ^ 2 = 6 := by change ((U1 - 96).im / 72) ^ 2 = 6; rw [div_pow, him1]; norm_num
  have hz2 : z2 ^ 2 = 41 := by change ((U2 - 216).im / 36) ^ 2 = 41; rw [div_pow, him2]; norm_num
  have hz3 : z3 ^ 2 = 5 := by change ((U3 - 108).im / 36) ^ 2 = 5; rw [div_pow, him3]; norm_num
  have hU0_eq : U0 = 6 * (14 + 3 * Complex.I * (z0 : ℂ)) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.re_ofNat] at hre0; simp; linarith
    · simp only [Complex.sub_im, Complex.im_ofNat, sub_zero] at *; simp [z0]; ring
  have hU1_eq : U1 = 24 * (4 + 3 * Complex.I * (z1 : ℂ)) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.re_ofNat] at hre1; simp; linarith
    · simp only [Complex.sub_im, Complex.im_ofNat, sub_zero] at *; simp [z1]; ring
  have hU2_eq : U2 = 36 * (6 + Complex.I * (z2 : ℂ)) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.re_ofNat] at hre2; simp; linarith
    · simp only [Complex.sub_im, Complex.im_ofNat, sub_zero] at *; simp [z2]; ring
  have hU3_eq : U3 = 36 * (3 + Complex.I * (z3 : ℂ)) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.re_ofNat] at hre3; simp; linarith
    · simp only [Complex.sub_im, Complex.im_ofNat, sub_zero] at *; simp [z3]; ring
  have hprod : U0 * U1 * U2 * U3 = 1005903360 := by
    have h1 : U0 * U1 * U2 * U3 =
        (R 0 1 * R 1 0) * (R 0 2 * R 2 0) * (R 0 3 * R 3 0) *
          (R 1 2 * R 2 1) * (R 1 3 * R 3 1) * (R 2 3 * R 3 2) := by
      dsimp [U0, U1, U2, U3]; ring
    rw [h1, hA01, hA02, hA03, hA12, hA13, hA23]; norm_num
  rw [hU0_eq, hU1_eq, hU2_eq, hU3_eq] at hprod
  have hprod5390 :
      (14 + 3 * Complex.I * (z0 : ℂ)) * (4 + 3 * Complex.I * (z1 : ℂ)) *
        (6 + Complex.I * (z2 : ℂ)) * (3 + Complex.I * (z3 : ℂ)) = 5390 := by
    linear_combination hprod / 186624
  have hnorm0 : (14 - 3 * Complex.I * (z0 : ℂ)) * (14 + 3 * Complex.I * (z0 : ℂ)) = 385 := by
    have hz0C : (z0 : ℂ) ^ 2 = 21 := by exact_mod_cast hz0
    have hexp : (14 - 3 * Complex.I * (z0 : ℂ)) * (14 + 3 * Complex.I * (z0 : ℂ)) =
        196 - 9 * Complex.I ^ 2 * (z0 : ℂ) ^ 2 := by ring
    rw [hexp, Complex.I_sq, hz0C]; norm_num
  have h3prod :
      (4 + 3 * Complex.I * (z1 : ℂ)) * (6 + Complex.I * (z2 : ℂ)) *
        (3 + Complex.I * (z3 : ℂ)) = 14 * (14 - 3 * Complex.I * (z0 : ℂ)) := by
    have hmul := congrArg (fun x => (14 - 3 * Complex.I * (z0 : ℂ)) * x) hprod5390
    have h385 : (385 : ℂ) * ((4 + 3 * Complex.I * (z1 : ℂ)) * (6 + Complex.I * (z2 : ℂ)) *
        (3 + Complex.I * (z3 : ℂ))) = (385 : ℂ) * (14 * (14 - 3 * Complex.I * (z0 : ℂ))) := by
      calc (385 : ℂ) * ((4 + 3 * Complex.I * (z1 : ℂ)) * (6 + Complex.I * (z2 : ℂ)) *
              (3 + Complex.I * (z3 : ℂ)))
          = ((14 - 3 * Complex.I * (z0 : ℂ)) * (14 + 3 * Complex.I * (z0 : ℂ))) *
              ((4 + 3 * Complex.I * (z1 : ℂ)) * (6 + Complex.I * (z2 : ℂ)) *
                (3 + Complex.I * (z3 : ℂ))) := by rw [hnorm0]
        _ = (14 - 3 * Complex.I * (z0 : ℂ)) *
              ((14 + 3 * Complex.I * (z0 : ℂ)) * (4 + 3 * Complex.I * (z1 : ℂ)) *
                (6 + Complex.I * (z2 : ℂ)) * (3 + Complex.I * (z3 : ℂ))) := by ring
        _ = (14 - 3 * Complex.I * (z0 : ℂ)) * 5390 := hmul
        _ = (385 : ℂ) * (14 * (14 - 3 * Complex.I * (z0 : ℂ))) := by ring
    exact mul_left_cancel₀ (by norm_num : (385 : ℂ) ≠ 0) h385
  have hre3prod := congrArg Complex.re h3prod
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat] at hre3prod
  have heq_lin : 124 + 9 * z1 * z2 = -(4 * z2 + 18 * z1) * z3 := by linarith
  have hsq1 : 59 + 4 * z1 * z2 = 0 := by
    have hsq : (124 + 9 * z1 * z2) ^ 2 = (-(4 * z2 + 18 * z1) * z3) ^ 2 :=
      congrArg (fun x : ℝ => x ^ 2) heq_lin
    have hL : (124 + 9 * z1 * z2) ^ 2 = 15376 + 2232 * (z1 * z2) + 81 * z1 ^ 2 * z2 ^ 2 := by ring
    have hR : (-(4 * z2 + 18 * z1) * z3) ^ 2 =
        (16 * z2 ^ 2 + 144 * (z1 * z2) + 324 * z1 ^ 2) * z3 ^ 2 := by ring
    rw [hL, hR, hz1, hz2, hz3] at hsq
    linarith
  have hlin : (59 : ℝ) = -4 * z1 * z2 := by linarith [hsq1]
  have hsq : (59 : ℝ) ^ 2 = (-4 * z1 * z2) ^ 2 := congrArg (fun x : ℝ => x ^ 2) hlin
  have hR : (-4 * z1 * z2) ^ 2 = 16 * z1 ^ 2 * z2 ^ 2 := by ring
  rw [hR, hz1, hz2] at hsq
  norm_num at hsq

/-- Helper: computing the mixture inclusion marginal `∑_{S ⊇ R} μ(S)` directly from `pD_ce`
and `projMat_ce`. -/
lemma ce_marginal_eq (pD : Finset (Fin 4) → ℝ) (hpD : IsDetProb D_ce pD)
    (pH : Finset (Fin 4) → Finset (Fin 4) → ℝ)
    (hpH : ∀ K, IsDetProb (projMat_ce K) (pH K)) (R : Finset (Fin 4)) :
    (∑ S : Finset (Fin 4) with R ⊆ S, ((∑ K : Finset (Fin 4), pD K * pH K S : ℝ) : ℂ)) =
      (1 / 9 : ℂ) *
        ((projMat_ce {0} |>.submatrix (fun i : R => (i : Fin 4)) (fun j : R => (j : Fin 4))).det +
         (projMat_ce {1} |>.submatrix (fun i : R => (i : Fin 4)) (fun j : R => (j : Fin 4))).det +
         4 * (projMat_ce {2} |>.submatrix (fun i : R => (i : Fin 4)) (fun j : R => (j : Fin 4))).det +
         (projMat_ce {0, 1} |>.submatrix (fun i : R => (i : Fin 4)) (fun j : R => (j : Fin 4))).det +
         (projMat_ce {0, 2} |>.submatrix (fun i : R => (i : Fin 4)) (fun j : R => (j : Fin 4))).det +
         (projMat_ce {1, 2} |>.submatrix (fun i : R => (i : Fin 4)) (fun j : R => (j : Fin 4))).det) := by
  have hpD_eq : pD = pD_ce := pD_eq_pD_ce hpD
  subst hpD_eq
  calc (∑ S : Finset (Fin 4) with R ⊆ S, ((∑ K : Finset (Fin 4), pD_ce K * pH K S : ℝ) : ℂ))
      = ∑ S : Finset (Fin 4) with R ⊆ S, ∑ K : Finset (Fin 4), (pD_ce K : ℂ) * (pH K S : ℂ) := by
        simp [Complex.ofReal_sum, Complex.ofReal_mul]
    _ = ∑ K : Finset (Fin 4), (pD_ce K : ℂ) * ∑ S : Finset (Fin 4) with R ⊆ S, (pH K S : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ K : Finset (Fin 4), (pD_ce K : ℂ) *
          ((projMat_ce K).submatrix (fun i : R => (i : Fin 4)) (fun j : R => (j : Fin 4))).det := by
        refine Finset.sum_congr rfl fun K _ => by rw [(hpH K).2 R]
    _ = _ := sum_pD_ce_mul _

/-- **Any** `Q : Matrix (Fin 4) (Fin 4) ℂ` fails `IsDetProb Q μ_ce` (reused for the `ℕ` lift!). -/
theorem not_isDetProb_ce_mixture (pD : Finset (Fin 4) → ℝ) (hpD : IsDetProb D_ce pD)
    (pH : Finset (Fin 4) → Finset (Fin 4) → ℝ)
    (hpH : ∀ K, IsDetProb (projMat_ce K) (pH K))
    (Q : Matrix (Fin 4) (Fin 4) ℂ) :
    ¬ IsDetProb Q (fun S => ∑ K : Finset (Fin 4), pD K * pH K S) := by
  intro hQ
  have hmarg : ∀ R : Finset (Fin 4),
      (Q.submatrix (fun i : R => (i : Fin 4)) (fun j : R => (j : Fin 4))).det =
      (1 / 9 : ℂ) *
        ((projMat_ce {0} |>.submatrix (fun i : R => (i : Fin 4)) (fun j : R => (j : Fin 4))).det +
         (projMat_ce {1} |>.submatrix (fun i : R => (i : Fin 4)) (fun j : R => (j : Fin 4))).det +
         4 * (projMat_ce {2} |>.submatrix (fun i : R => (i : Fin 4)) (fun j : R => (j : Fin 4))).det +
         (projMat_ce {0, 1} |>.submatrix (fun i : R => (i : Fin 4)) (fun j : R => (j : Fin 4))).det +
         (projMat_ce {0, 2} |>.submatrix (fun i : R => (i : Fin 4)) (fun j : R => (j : Fin 4))).det +
         (projMat_ce {1, 2} |>.submatrix (fun i : R => (i : Fin 4)) (fun j : R => (j : Fin 4))).det) :=
    fun R => (hQ.2 R).symm.trans (ce_marginal_eq pD hpD pH hpH R)
  have h1 : ∀ a : Fin 4, Q a a =
      (1 / 9 : ℂ) * (projMat_ce {0} a a + projMat_ce {1} a a + 4 * projMat_ce {2} a a +
        projMat_ce {0, 1} a a + projMat_ce {0, 2} a a + projMat_ce {1, 2} a a) := by
    intro a; simpa [det_submatrix_singleton] using hmarg {a}
  have h2 : ∀ a b : Fin 4, a ≠ b →
      Q a a * Q b b - Q a b * Q b a =
      (1 / 9 : ℂ) *
        ((projMat_ce {0} a a * projMat_ce {0} b b - projMat_ce {0} a b * projMat_ce {0} b a) +
         (projMat_ce {1} a a * projMat_ce {1} b b - projMat_ce {1} a b * projMat_ce {1} b a) +
         4 * (projMat_ce {2} a a * projMat_ce {2} b b - projMat_ce {2} a b * projMat_ce {2} b a) +
         (projMat_ce {0, 1} a a * projMat_ce {0, 1} b b - projMat_ce {0, 1} a b * projMat_ce {0, 1} b a) +
         (projMat_ce {0, 2} a a * projMat_ce {0, 2} b b - projMat_ce {0, 2} a b * projMat_ce {0, 2} b a) +
         (projMat_ce {1, 2} a a * projMat_ce {1, 2} b b - projMat_ce {1, 2} a b * projMat_ce {1, 2} b a)) := by
    intro a b hab; simpa [det_submatrix_pair _ hab] using hmarg {a, b}
  have h3 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      Q a a * Q b b * Q c c - Q a a * (Q b c * Q c b) - Q b b * (Q a c * Q c a) -
        Q c c * (Q a b * Q b a) + Q a b * Q b c * Q c a + Q a c * Q c b * Q b a = 0 := by
    intro a b c hab hac hbc
    have hm := hmarg {a, b, c}
    simp only [det_submatrix_triple _ hab hac hbc] at hm
    rw [hm,
      det3_projMat_ce_zero {0} (by simp), det3_projMat_ce_zero {1} (by simp),
      det3_projMat_ce_zero {2} (by simp), det3_projMat_ce_zero {0, 1} (by simp),
      det3_projMat_ce_zero {0, 2} (by simp), det3_projMat_ce_zero {1, 2} (by simp)]
    norm_num
  refine not_isDetProb_of_ce_marginals Q ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (h3 0 1 2 (by decide) (by decide) (by decide))
    (h3 0 1 3 (by decide) (by decide) (by decide))
    (h3 0 2 3 (by decide) (by decide) (by decide))
    (h3 1 2 3 (by decide) (by decide) (by decide))
  · rw [h1 0]; simp [projMat_ce_apply, U_ce, Fin.sum_univ_four]; norm_num
  · rw [h1 1]; simp [projMat_ce_apply, U_ce, Fin.sum_univ_four]; norm_num
  · rw [h1 2]; simp [projMat_ce_apply, U_ce, Fin.sum_univ_four]; norm_num
  · rw [h1 3]; simp [projMat_ce_apply, U_ce, Fin.sum_univ_four]; norm_num
  · rw [h2 0 1 (by decide)]; simp [projMat_ce_apply, U_ce, Fin.sum_univ_four]; norm_num
  · rw [h2 0 2 (by decide)]; simp [projMat_ce_apply, U_ce, Fin.sum_univ_four]; norm_num
  · rw [h2 0 3 (by decide)]; simp [projMat_ce_apply, U_ce, Fin.sum_univ_four]; norm_num
  · rw [h2 1 2 (by decide)]; simp [projMat_ce_apply, U_ce, Fin.sum_univ_four]; norm_num
  · rw [h2 1 3 (by decide)]; simp [projMat_ce_apply, U_ce, Fin.sum_univ_four]; norm_num
  · rw [h2 2 3 (by decide)]; simp [projMat_ce_apply, U_ce, Fin.sum_univ_four]; norm_num

/-- **Main Finite Part 1 Theorem (Lyons ICM 2014, §2.5):** -/
theorem lyons_1406_dpp_mixture_not_determinantal_impl :
    ∃ (U D : Matrix (Fin 4) (Fin 4) ℂ)
      (pD : Finset (Fin 4) → ℝ) (pH : Finset (Fin 4) → Finset (Fin 4) → ℝ),
      Uᴴ * U = 1 ∧ D.PosSemidef ∧ (1 - D).PosSemidef ∧
      IsDetProb D pD ∧
      (∀ K, IsDetProb (U * diagonal (fun k => if k ∈ K then (1 : ℂ) else 0) * Uᴴ) (pH K)) ∧
      ∀ Q : Matrix (Fin 4) (Fin 4) ℂ,
        ¬ IsDetProb Q (fun S => ∑ K : Finset (Fin 4), pD K * pH K S) := by
  obtain ⟨pD, hpD⟩ := exists_isDetProb_impl D_ce D_ce_posSemidef one_sub_D_ce_posSemidef
  have hexH : ∀ K : Finset (Fin 4), ∃ p : Finset (Fin 4) → ℝ, IsDetProb (projMat_ce K) p :=
    fun K => exists_isDetProb_impl (projMat_ce K) (projMat_ce_posSemidef K)
      (one_sub_projMat_ce_posSemidef K)
  choose pH hpH using hexH
  exact ⟨U_ce, D_ce, pD, pH, U_ce_unitary, D_ce_posSemidef, one_sub_D_ce_posSemidef, hpD, hpH,
    not_isDetProb_ce_mixture pD hpD pH hpH⟩

end Lyons1406DppMixture
