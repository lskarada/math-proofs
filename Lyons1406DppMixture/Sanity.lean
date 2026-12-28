module

public import Challenge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gate 1 Sanity, Non-Vacuity & Anti-Tautology Checks (`Challenge.lean`)

Verifies against the exact declarations of `Challenge.lean` that:
1. `known_case_diagonal_bernoulli`: Lyons Theorem 2.11 diagonal benchmark (`D = diag(1/2, 1/3)`).
2. `nonvacuity_nontrivial_mixture`: Target-regime witness with non-diagonal Hermitian contraction
   `D = !![1/2, 1/4; 1/4, 1/2]` and Pythagorean orthonormal basis `U = (1/5) • !![3, 4; 4, -3]`.
3. `target_not_trivial`: Dropping `D.PosSemidef` (taking non-Hermitian `D = !![1/2, 1/2; -1/2, 1/2]`
   with `U = 1`) satisfies `Uᴴ * U = 1`, `IsDetProb D pD`, and `hpH`, yet violates all three
   conclusions (`IsStronglyRayleigh`, Brändén's inequality, and negative correlations).
-/

@[expose] public section

open Matrix MvPolynomial MeasureTheory
open scoped ComplexOrder

namespace Lyons1406DppMixture.Sanity

private lemma finset_fin2_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; ext x; fin_cases x <;> simp [h0, h1]
  · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
  · left; ext x; fin_cases x <;> simp [h0, h1]

private lemma sum_finset_fin2 {α : Type*} [AddCommMonoid α] (f : Finset (Fin 2) → α) :
    (∑ S : Finset (Fin 2), f S) = f ∅ + f {0} + f {1} + f Finset.univ := by
  have hU : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact finset_fin2_cases S
  have h1 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, Finset.univ} : Finset _) := by
    decide
  have h2 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), Finset.univ} : Finset _) := by
    decide
  have h3 : ({1} : Finset (Fin 2)) ∉ ({Finset.univ} : Finset (Finset (Fin 2))) := by
    decide
  rw [hU, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  ac_rfl

private lemma det_submatrix_fin2_empty (K : Matrix (Fin 2) (Fin 2) ℂ) :
    (K.submatrix (fun i : (∅ : Finset (Fin 2)) => (i : Fin 2))
      (fun j : (∅ : Finset (Fin 2)) => (j : Fin 2))).det = 1 :=
  Matrix.det_isEmpty

private lemma det_submatrix_fin2_singleton (K : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2) :
    (K.submatrix (fun i : ({a} : Finset (Fin 2)) => (i : Fin 2))
      (fun j : ({a} : Finset (Fin 2)) => (j : Fin 2))).det = K a a := by
  let e : Fin 1 ≃ ({a} : Finset (Fin 2)) :=
    { toFun := fun _ => ⟨a, Finset.mem_singleton_self a⟩
      invFun := fun _ => 0
      left_inv := fun i => (Fin.eq_zero i).symm
      right_inv := fun ⟨x, hx⟩ => Subtype.ext (Finset.mem_singleton.mp hx).symm }
  rw [← Matrix.det_submatrix_equiv_self e]
  simp [e]

private lemma det_submatrix_fin2_univ (K : Matrix (Fin 2) (Fin 2) ℂ) :
    (K.submatrix (fun i : (Finset.univ : Finset (Fin 2)) => (i : Fin 2))
      (fun j : (Finset.univ : Finset (Fin 2)) => (j : Fin 2))).det =
      K 0 0 * K 1 1 - K 0 1 * K 1 0 := by
  let e : Fin 2 ≃ (Finset.univ : Finset (Fin 2)) :=
    { toFun := fun i => ⟨i, Finset.mem_univ i⟩
      invFun := fun i => i.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  simp [Matrix.det_fin_two, e]

private lemma filter_fin2_empty :
    Finset.univ.filter (fun S : Finset (Fin 2) => (∅ : Finset (Fin 2)) ⊆ S) = Finset.univ := by
  decide

private lemma filter_fin2_zero :
    Finset.univ.filter (fun S : Finset (Fin 2) => ({0} : Finset (Fin 2)) ⊆ S) =
      {{0}, Finset.univ} := by
  decide

private lemma filter_fin2_one :
    Finset.univ.filter (fun S : Finset (Fin 2) => ({1} : Finset (Fin 2)) ⊆ S) =
      {{1}, Finset.univ} := by
  decide

private lemma filter_fin2_univ :
    Finset.univ.filter (fun S : Finset (Fin 2) => (Finset.univ : Finset (Fin 2)) ⊆ S) =
      {Finset.univ} := by
  decide

private lemma isDetProb_fin2_iff (K : Matrix (Fin 2) (Fin 2) ℂ) (p : Finset (Fin 2) → ℝ) :
    IsDetProb K p ↔
      (0 ≤ p ∅ ∧ 0 ≤ p {0} ∧ 0 ≤ p {1} ∧ 0 ≤ p Finset.univ) ∧
      ((p ∅ : ℂ) + p {0} + p {1} + p Finset.univ = 1) ∧
      ((p {0} : ℂ) + p Finset.univ = K 0 0) ∧
      ((p {1} : ℂ) + p Finset.univ = K 1 1) ∧
      ((p Finset.univ : ℂ) = K 0 0 * K 1 1 - K 0 1 * K 1 0) := by
  have h0u : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h1u : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  constructor
  · rintro ⟨hnn, hdet⟩
    refine ⟨⟨hnn ∅, hnn {0}, hnn {1}, hnn Finset.univ⟩, ?_, ?_, ?_, ?_⟩
    · have h := hdet ∅
      rw [det_submatrix_fin2_empty, filter_fin2_empty, sum_finset_fin2] at h
      exact h
    · have h := hdet {0}
      rw [det_submatrix_fin2_singleton, filter_fin2_zero, Finset.sum_pair h0u] at h
      exact h
    · have h := hdet {1}
      rw [det_submatrix_fin2_singleton, filter_fin2_one, Finset.sum_pair h1u] at h
      exact h
    · have h := hdet Finset.univ
      rw [det_submatrix_fin2_univ, filter_fin2_univ, Finset.sum_singleton] at h
      exact h
  · rintro ⟨⟨h0, h1, h2, h3⟩, hsum, hm0, hm1, hm01⟩
    refine ⟨fun S => ?_, fun R => ?_⟩
    · rcases finset_fin2_cases S with rfl | rfl | rfl | rfl <;> assumption
    · rcases finset_fin2_cases R with rfl | rfl | rfl | rfl
      · rw [det_submatrix_fin2_empty, filter_fin2_empty, sum_finset_fin2]
        exact hsum
      · rw [det_submatrix_fin2_singleton, filter_fin2_zero, Finset.sum_pair h0u]
        exact hm0
      · rw [det_submatrix_fin2_singleton, filter_fin2_one, Finset.sum_pair h1u]
        exact hm1
      · rw [det_submatrix_fin2_univ, filter_fin2_univ, Finset.sum_singleton]
        exact hm01

/-- Helper: real symmetric 2×2 matrix `!![a, b; b, c]` with `0 ≤ a`, `0 ≤ c`, `b^2 ≤ a * c`
is Hermitian positive semidefinite over `ℂ`. -/
private lemma posSemidef_fin2_ofReal {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdet : b ^ 2 ≤ a * c) :
    (!![(a : ℂ), (b : ℂ); (b : ℂ), (c : ℂ)]).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x => ?_⟩
  rw [Complex.le_def]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.star_apply, Complex.star_def,
    Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  constructor
  · by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by nlinarith
      subst hb0
      nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hre : 0 ≤ (a * (x 0).re + b * (x 1).re) ^ 2 + (a * c - b ^ 2) * (x 1).re ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      have him : 0 ≤ (a * (x 0).im + b * (x 1).im) ^ 2 + (a * c - b ^ 2) * (x 1).im ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      have hre' : 0 ≤ a * (a * ((x 0).re * (x 0).re) + 2 * b * ((x 0).re * (x 1).re) +
          c * ((x 1).re * (x 1).re)) := by
        have : a * (a * ((x 0).re * (x 0).re) + 2 * b * ((x 0).re * (x 1).re) +
            c * ((x 1).re * (x 1).re)) =
            (a * (x 0).re + b * (x 1).re) ^ 2 + (a * c - b ^ 2) * (x 1).re ^ 2 := by ring
        linarith
      have him' : 0 ≤ a * (a * ((x 0).im * (x 0).im) + 2 * b * ((x 0).im * (x 1).im) +
          c * ((x 1).im * (x 1).im)) := by
        have : a * (a * ((x 0).im * (x 0).im) + 2 * b * ((x 0).im * (x 1).im) +
            c * ((x 1).im * (x 1).im)) =
            (a * (x 0).im + b * (x 1).im) ^ 2 + (a * c - b ^ 2) * (x 1).im ^ 2 := by ring
        linarith
      have h1 : 0 ≤ a * ((x 0).re * (x 0).re) + 2 * b * ((x 0).re * (x 1).re) +
          c * ((x 1).re * (x 1).re) := nonneg_of_mul_nonneg_right hre' ha_pos
      have h2 : 0 ≤ a * ((x 0).im * (x 0).im) + 2 * b * ((x 0).im * (x 1).im) +
          c * ((x 1).im * (x 1).im) := nonneg_of_mul_nonneg_right him' ha_pos
      linarith
  · ring

/-- Known-case witness (Lyons Theorem 2.11): diagonal `D = diag(1/2, 1/3)` produces the
independent Bernoulli`(1/2, 1/3)` determinantal law, which is Strongly Rayleigh. -/
theorem known_case_diagonal_bernoulli :
    let D : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 0; 0, (1 / 3 : ℂ)]
    let p : Finset (Fin 2) → ℝ := fun S =>
      if (0 : Fin 2) ∈ S then (if (1 : Fin 2) ∈ S then 1 / 6 else 1 / 3)
      else (if (1 : Fin 2) ∈ S then 1 / 6 else 1 / 3)
    D.PosSemidef ∧ (1 - D).PosSemidef ∧ IsDetProb D p ∧ IsStronglyRayleigh p := by
  intro D p
  have hD0 : D.PosSemidef := by
    have hEq : D = !![((1 / 2 : ℝ) : ℂ), ((0 : ℝ) : ℂ); ((0 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    rw [hEq]
    exact posSemidef_fin2_ofReal (by norm_num) (by norm_num) (by norm_num)
  have hD1 : (1 - D).PosSemidef := by
    have hEq : 1 - D = !![((1 / 2 : ℝ) : ℂ), ((0 : ℝ) : ℂ); ((0 : ℝ) : ℂ), ((2 / 3 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D] <;> norm_num
    rw [hEq]
    exact posSemidef_fin2_ofReal (by norm_num) (by norm_num) (by norm_num)
  have hp : IsDetProb D p := by
    rw [isDetProb_fin2_iff]
    refine ⟨by norm_num [p], ?_, ?_, ?_, ?_⟩ <;> simp [D, p] <;> norm_num
  have hsr : IsStronglyRayleigh p := by
    refine ⟨fun S => by rcases finset_fin2_cases S with rfl | rfl | rfl | rfl <;> norm_num [p],
      by rw [sum_finset_fin2]; norm_num [p], fun z hz => ?_⟩
    have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hval : aeval z (genPoly p) =
        ((1 / 2 : ℂ) + (1 / 2 : ℂ) * z 0) * ((2 / 3 : ℂ) + (1 / 3 : ℂ) * z 1) := by
      simp only [genPoly, sum_finset_fin2]
      rw [h01]
      simp [p]
      ring
    rw [hval]
    apply mul_ne_zero
    · intro h
      have him := congrArg Complex.im h
      simp at him
      linarith [hz 0]
    · intro h
      have him := congrArg Complex.im h
      simp at him
      linarith [hz 1]
  exact ⟨hD0, hD1, hp, hsr⟩

/-- Non-vacuity witness in the non-diagonal target regime: Pythagorean orthonormal basis
`U = (1/5) • !![3, 4; 4, -3]` and non-diagonal Hermitian contraction `D = !![1/2, 1/4; 1/4, 1/2]`
satisfy every hypothesis of `lyons_1406_dpp_mixture_strongly_rayleigh`. -/
theorem nonvacuity_nontrivial_mixture :
    ∃ (U D : Matrix (Fin 2) (Fin 2) ℂ) (pD : Finset (Fin 2) → ℝ)
      (pH : Finset (Fin 2) → Finset (Fin 2) → ℝ),
      Uᴴ * U = 1 ∧ D.PosSemidef ∧ (1 - D).PosSemidef ∧
      IsDetProb D pD ∧
      (∀ K, IsDetProb (U * diagonal (fun k => if k ∈ K then (1 : ℂ) else 0) * Uᴴ) (pH K)) := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![(3 / 5 : ℂ), 4 / 5; 4 / 5, -3 / 5]
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 1 / 4; 1 / 4, 1 / 2]
  let pD : Finset (Fin 2) → ℝ := fun S =>
    if (0 : Fin 2) ∈ S then (if (1 : Fin 2) ∈ S then 3 / 16 else 5 / 16)
    else (if (1 : Fin 2) ∈ S then 5 / 16 else 3 / 16)
  let pH : Finset (Fin 2) → Finset (Fin 2) → ℝ := fun K S =>
    if (0 : Fin 2) ∈ K then
      if (1 : Fin 2) ∈ K then (if S = Finset.univ then 1 else 0)
      else (if S = {0} then 9 / 25 else if S = {1} then 16 / 25 else 0)
    else
      if (1 : Fin 2) ∈ K then (if S = {0} then 16 / 25 else if S = {1} then 9 / 25 else 0)
      else (if S = ∅ then 1 else 0)
  refine ⟨U, D, pD, pH, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
  · have hEq : D = !![((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ); ((1 / 4 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    rw [hEq]
    exact posSemidef_fin2_ofReal (by norm_num) (by norm_num) (by norm_num)
  · have hEq : 1 - D =
        !![((1 / 2 : ℝ) : ℂ), ((-1 / 4 : ℝ) : ℂ); ((-1 / 4 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D] <;> norm_num
    rw [hEq]
    exact posSemidef_fin2_ofReal (by norm_num) (by norm_num) (by norm_num)
  · rw [isDetProb_fin2_iff]
    refine ⟨by norm_num [pD], ?_, ?_, ?_, ?_⟩ <;> simp [D, pD] <;> norm_num
  · intro K
    rw [isDetProb_fin2_iff]
    have hne : (∅ : Finset (Fin 2)) ≠ {0} ∧ (∅ : Finset (Fin 2)) ≠ {1} ∧
        (∅ : Finset (Fin 2)) ≠ Finset.univ ∧ ({0} : Finset (Fin 2)) ≠ {1} ∧
        ({0} : Finset (Fin 2)) ≠ Finset.univ ∧ ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
    rcases finset_fin2_cases K with rfl | rfl | rfl | rfl
    · refine ⟨by simp [pH, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm], ?_, ?_, ?_, ?_⟩ <;>
        simp [U, pH, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, Matrix.mul_apply]
    · refine ⟨by simp [pH, hne.1, hne.2.1, hne.2.2.2.1.symm,
            hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm]; norm_num, ?_, ?_, ?_, ?_⟩ <;>
        simp [U, pH, hne.1, hne.2.1, hne.2.2.2.1.symm,
          hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm, Matrix.mul_apply, Matrix.vecMul_diagonal,
          map_ofNat] <;> norm_num
    · refine ⟨by simp [pH, hne.1, hne.2.1, hne.2.2.2.1.symm,
            hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm]; norm_num, ?_, ?_, ?_, ?_⟩ <;>
        simp [U, pH, hne.1, hne.2.1, hne.2.2.2.1.symm,
          hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm, Matrix.mul_apply, Matrix.vecMul_diagonal,
          map_ofNat] <;> norm_num
    · refine ⟨by simp [pH, hne.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2], ?_, ?_, ?_, ?_⟩ <;>
        simp [U, pH, hne.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2,
          Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num

/-- Anti-tautology (`target_not_trivial`): dropping `D.PosSemidef` (taking the non-Hermitian
matrix `D = !![1/2, 1/2; -1/2, 1/2]` with `U = 1`) still satisfies `Uᴴ * U = 1`, `IsDetProb D pD`,
and `hpH`, yet the mixture `μ = (1/2) δ_∅ + (1/2) δ_{0,1}` fails Strong Rayleighness, Brändén's
inequality, and negative correlations. -/
theorem target_not_trivial :
    ∃ (U D : Matrix (Fin 2) (Fin 2) ℂ) (pD : Finset (Fin 2) → ℝ)
      (pH : Finset (Fin 2) → Finset (Fin 2) → ℝ),
      Uᴴ * U = 1 ∧
      IsDetProb D pD ∧
      (∀ K, IsDetProb (U * diagonal (fun k => if k ∈ K then (1 : ℂ) else 0) * Uᴴ) (pH K)) ∧
      let μ : Finset (Fin 2) → ℝ := fun S => ∑ K : Finset (Fin 2), pD K * pH K S
      ¬ IsStronglyRayleigh μ ∧
      ¬ (∀ i j : Fin 2, i ≠ j → ∀ x : Fin 2 → ℝ,
          eval x (genPoly μ) * eval x (pderiv i (pderiv j (genPoly μ))) ≤
            eval x (pderiv i (genPoly μ)) * eval x (pderiv j (genPoly μ))) ∧
      ¬ (∀ A B : Finset (Fin 2), Disjoint A B →
          (∑ S : Finset (Fin 2) with A ∪ B ⊆ S, μ S) ≤
            (∑ S : Finset (Fin 2) with A ⊆ S, μ S) * (∑ S : Finset (Fin 2) with B ⊆ S, μ S)) := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := 1
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 1 / 2; -1 / 2, 1 / 2]
  let pD : Finset (Fin 2) → ℝ := fun S =>
    if (0 : Fin 2) ∈ S then (if (1 : Fin 2) ∈ S then 1 / 2 else 0)
    else (if (1 : Fin 2) ∈ S then 0 else 1 / 2)
  let pH : Finset (Fin 2) → Finset (Fin 2) → ℝ := fun K S => if S = K then 1 else 0
  have hμ : (fun S => ∑ K : Finset (Fin 2), pD K * pH K S) = pD := by
    funext S
    simp [pH]
  have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hpoly : genPoly pD = C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * (X 0 * X 1) := by
    simp only [genPoly, sum_finset_fin2]
    rw [h01]
    simp [pD]
  refine ⟨U, D, pD, pH, by simp [U], ?_, ?_, ?_, ?_, ?_⟩
  · rw [isDetProb_fin2_iff]
    refine ⟨by norm_num [pD], ?_, ?_, ?_, ?_⟩ <;> simp [D, pD] <;> norm_num
  · intro K
    rw [isDetProb_fin2_iff]
    have hne : (∅ : Finset (Fin 2)) ≠ {0} ∧ (∅ : Finset (Fin 2)) ≠ {1} ∧
        (∅ : Finset (Fin 2)) ≠ Finset.univ ∧ ({0} : Finset (Fin 2)) ≠ {1} ∧
        ({0} : Finset (Fin 2)) ≠ Finset.univ ∧ ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
    rcases finset_fin2_cases K with rfl | rfl | rfl | rfl
    · refine ⟨by simp only [pH]; refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> norm_num,
          ?_, ?_, ?_, ?_⟩ <;>
        simp [U, pH, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm]
    · refine ⟨by simp only [pH]; refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> norm_num,
          ?_, ?_, ?_, ?_⟩ <;>
        simp [U, pH, hne.1, hne.2.2.2.1.symm, hne.2.2.2.2.1.symm]
    · refine ⟨by simp only [pH]; refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> norm_num,
          ?_, ?_, ?_, ?_⟩ <;>
        simp [U, pH, hne.2.1, hne.2.2.2.1, hne.2.2.2.2.2.symm]
    · refine ⟨by simp only [pH]; refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> norm_num,
          ?_, ?_, ?_, ?_⟩ <;>
        simp [U, pH, hne.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
  · intro hsr
    have hzero := hsr.2.2 (fun _ => Complex.I) (fun _ => by simp)
    rw [hμ, hpoly] at hzero
    apply hzero
    simp
  · intro hbr
    have h := hbr 0 1 (by decide) (fun _ => 1)
    rw [hμ, hpoly] at h
    have h1 : pderiv (1 : Fin 2) (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * (X 0 * X 1)) =
        C (1 / 2 : ℝ) * X 0 := by simp
    have h0 : pderiv (0 : Fin 2) (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * (X 0 * X 1)) =
        C (1 / 2 : ℝ) * X 1 := by simp
    have h01' : pderiv (0 : Fin 2) (pderiv (1 : Fin 2)
        (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * (X 0 * X 1))) = C (1 / 2 : ℝ) := by
      rw [h1]; simp
    rw [h01', h1, h0] at h
    simp at h
    norm_num at h
  · intro hnc
    have h := hnc {0} {1} (by decide)
    have hf01 : Finset.univ.filter (fun S : Finset (Fin 2) => ({0} ∪ {1} : Finset (Fin 2)) ⊆ S) =
        {Finset.univ} := by decide
    have h0u : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
    have h1u : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
    rw [hμ, hf01, filter_fin2_zero, filter_fin2_one, Finset.sum_singleton,
      Finset.sum_pair h0u, Finset.sum_pair h1u] at h
    norm_num [pD] at h

/-- Countable `E = ι = ℕ` non-vacuity witness: the standard basis `v k = δ_k` in `ℓ²(ℕ)`,
rank-1 projection `D i j = δ_{i,0} δ_{j,0}`, Dirac mixing law `ν = δ_{1_{k=0}}`, and Dirac
projection DPPs `pH ω = δ_ω` satisfy every hypothesis of
`lyons_1406_dpp_mixture_countable_strongly_rayleigh` directly against `Challenge.lean`. -/
theorem nonvacuity_countable_nat :
    ∃ (v : ℕ → lp (fun _ : ℕ => ℂ) 2) (D : ℕ → ℕ → ℂ)
      (ν : Measure (ℕ → Bool)) (pH : (ℕ → Bool) → Measure (ℕ → Bool)),
      Orthonormal ℂ v ∧
      (∀ J : Finset ℕ,
        (Matrix.of fun i j : J => D i j).PosSemidef ∧
        (1 - Matrix.of fun i j : J => D i j).PosSemidef) ∧
      IsDetProbMeas D ν ∧
      (∀ ω, IsDetProbMeas
        (fun e f => inner ℂ (lp.single 2 e (1 : ℂ))
          (((Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure).starProjection
            (lp.single 2 f (1 : ℂ))))
        (pH ω)) := by
  let v : ℕ → lp (fun _ : ℕ => ℂ) 2 := fun k => lp.single 2 k (1 : ℂ)
  let D : ℕ → ℕ → ℂ := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let ν : Measure (ℕ → Bool) := Measure.dirac (fun k => decide (k = 0))
  let pH : (ℕ → Bool) → Measure (ℕ → Bool) := fun ω => Measure.dirac ω
  have hmeas_inc : ∀ R : Finset ℕ, MeasurableSet {σ : ℕ → Bool | ∀ e ∈ R, σ e = true} := by
    intro R
    have heq : {σ : ℕ → Bool | ∀ e ∈ R, σ e = true} =
        ⋂ e ∈ R, (fun σ : ℕ → Bool => σ e) ⁻¹' {true} := by ext σ; simp
    rw [heq]
    exact Finset.measurableSet_biInter R fun e _ =>
      (measurable_pi_apply e) (MeasurableSet.singleton true)
  have hdirac_det : ∀ (ω : ℕ → Bool),
      IsDetProbMeas (fun e f => if e = f ∧ ω e = true then (1 : ℂ) else 0) (Measure.dirac ω) := by
    intro ω
    refine ⟨inferInstance, fun R => ?_⟩
    rw [Measure.dirac_apply' ω (hmeas_inc R)]
    have hdiag : (Matrix.of fun i j : R => if (i : ℕ) = (j : ℕ) ∧ ω i = true then (1 : ℂ) else 0) =
        diagonal (fun i : R => if ω i = true then (1 : ℂ) else 0) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Subtype.ext h)
        simp [hij]
    rw [hdiag, Matrix.det_diagonal]
    by_cases hR : ∀ e ∈ R, ω e = true
    · have hmem : ω ∈ {σ : ℕ → Bool | ∀ e ∈ R, σ e = true} := hR
      rw [Set.indicator_of_mem hmem]
      have hprod : (∏ i : R, if ω i = true then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [hR i.1 i.2]
      rw [hprod]; simp
    · have hnot : ω ∉ {σ : ℕ → Bool | ∀ e ∈ R, σ e = true} := hR
      rw [Set.indicator_of_notMem hnot]
      push Not at hR
      rcases hR with ⟨e, heR, hne⟩
      have hprod : (∏ i : R, if ω i = true then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨e, heR⟩ : R)) (by simp [hne])
      rw [hprod]; simp
  refine ⟨v, D, ν, pH, ?_, ?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij; simp [v]
    · simp [v, lp.inner_single_left, lp.single_apply, hij]
  · intro J
    have hM : (Matrix.of fun i j : J => D i j) =
        diagonal (fun i : J => if (i : ℕ) = 0 then (1 : ℂ) else 0) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D]
      · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Subtype.ext h)
        simp [D, hij]
        intro hi; exact fun hj => hne (hi.trans hj.symm)
    have h1M : 1 - (Matrix.of fun i j : J => D i j) =
        diagonal (fun i : J => if (i : ℕ) = 0 then (0 : ℂ) else 1) := by
      rw [hM]
      ext i j
      by_cases hij : i = j
      · subst hij; by_cases h0 : (i : ℕ) = 0 <;> simp [h0]
      · simp [hij]
    rw [h1M, hM, Matrix.posSemidef_diagonal_iff, Matrix.posSemidef_diagonal_iff]
    exact ⟨fun i => by split_ifs <;> norm_num, fun i => by split_ifs <;> norm_num⟩
  · have hD_eq : D = fun e f => if e = f ∧ decide (e = 0) = true then (1 : ℂ) else 0 := by
      funext e f
      by_cases he : e = 0 <;> by_cases hf : f = 0 <;> simp [D, he, hf, Ne.symm]
    rw [hD_eq]
    exact hdirac_det (fun k => decide (k = 0))
  · intro ω
    have hker : (fun e f : ℕ => inner ℂ (lp.single 2 e (1 : ℂ))
        (((Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure).starProjection
          (lp.single 2 f (1 : ℂ)))) =
        fun e f => if e = f ∧ ω e = true then (1 : ℂ) else 0 := by
      funext e f
      by_cases hf : ω f = true
      · have hmem : (lp.single 2 f (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) ∈
            (Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure :=
          subset_closure (Submodule.subset_span ⟨f, hf, rfl⟩)
        have hproj : ((Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure).starProjection
            (lp.single 2 f (1 : ℂ)) = lp.single 2 f (1 : ℂ) :=
          Submodule.starProjection_eq_self_iff.mpr hmem
        rw [hproj]
        by_cases hef : e = f
        · subst hef; simp [hf]
        · simp [hef, lp.inner_single_left, lp.single_apply]
      · have horth : (lp.single 2 f (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) ∈
            ((Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure)ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          let S_f : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) :=
            Submodule.span ℂ ({(lp.single 2 f (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2)} : Set _)
          have hsub : (Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure ≤ S_fᗮ := by
            refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal S_f)
            rw [Submodule.span_le]
            rintro _ ⟨k, hk, rfl⟩
            change v k ∈ S_fᗮ
            rw [Submodule.mem_orthogonal]
            intro y hy
            rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
            have hkf : k ≠ f := fun h => hf (h ▸ hk)
            rw [inner_smul_left]
            simp [v, lp.inner_single_left, lp.single_apply, hkf]
          have hu' := hsub hu
          rw [Submodule.mem_orthogonal] at hu'
          exact inner_eq_zero_symm.mp (hu' _ (Submodule.subset_span (Set.mem_singleton _)))
        have hproj : ((Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure).starProjection
            (lp.single 2 f (1 : ℂ)) = 0 := by
          rw [← inner_self_eq_zero (𝕜 := ℂ)]
          have h1 : inner ℂ
              (((Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure).starProjection
                (lp.single 2 f (1 : ℂ)))
              (((Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure).starProjection
                (lp.single 2 f (1 : ℂ))) =
              inner ℂ
                (lp.single 2 f (1 : ℂ))
                (((Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure).starProjection
                  (lp.single 2 f (1 : ℂ))) := by
            rw [Submodule.inner_starProjection_left_eq_right,
              Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
          rw [h1]
          rw [Submodule.mem_orthogonal] at horth
          exact inner_eq_zero_symm.mp (horth _ (Submodule.starProjection_apply_mem _ _))
        rw [hproj, inner_zero_right]
        by_cases hef : e = f
        · subst hef; simp [hf]
        · simp [hef]
    rw [hker]
    exact hdirac_det ω

end Lyons1406DppMixture.Sanity
