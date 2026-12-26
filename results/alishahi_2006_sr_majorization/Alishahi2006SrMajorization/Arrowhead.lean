module

public import Alishahi2006SrMajorization.Stability
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

open scoped Matrix

namespace Alishahi2006SrMajorization

/-! ### Block Symmetric Matrix Construction & Arrowhead Determinant -/

/-- `(n + 1) × (n + 1)` matrix with top-left block `A`, border `u`, and bottom-right entry `m`. -/
def blockMatrix {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) (u : Fin n → R) (m : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (Matrix.fromBlocks A (Matrix.of fun i (_ : Fin 1) => u i) (Matrix.of fun (_ : Fin 1) j => u j)
    (Matrix.of fun _ _ => m)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma finSumFinEquiv_symm_castSucc {n : ℕ} (i : Fin n) :
    (finSumFinEquiv (m := n) (n := 1)).symm i.castSucc = Sum.inl i := by
  apply finSumFinEquiv.injective
  ext
  simp

lemma finSumFinEquiv_symm_last (n : ℕ) :
    (finSumFinEquiv (m := n) (n := 1)).symm (Fin.last n) = Sum.inr 0 := by
  apply finSumFinEquiv.injective
  simp

@[simp]
lemma blockMatrix_castSucc_castSucc {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (u : Fin n → R) (m : R) (i j : Fin n) :
    blockMatrix A u m i.castSucc j.castSucc = A i j := by
  simp [blockMatrix]

@[simp]
lemma blockMatrix_castSucc_last {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (u : Fin n → R) (m : R) (i : Fin n) :
    blockMatrix A u m i.castSucc (Fin.last n) = u i := by
  simp [blockMatrix]

@[simp]
lemma blockMatrix_last_castSucc {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (u : Fin n → R) (m : R) (j : Fin n) :
    blockMatrix A u m (Fin.last n) j.castSucc = u j := by
  simp [blockMatrix]

@[simp]
lemma blockMatrix_last_last {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (u : Fin n → R) (m : R) :
    blockMatrix A u m (Fin.last n) (Fin.last n) = m := by
  simp [blockMatrix]

lemma blockMatrix_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (u : Fin n → ℝ) (m : ℝ) : (blockMatrix A u m).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial]
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp
  · simp
  · simp
  · simp only [blockMatrix_castSucc_castSucc]
    exact (by simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using
      congrFun (congrFun hA j') i' : A i' j' = A j' i').symm

/-- Purely algebraic determinant identity for a symmetric arrowhead matrix over any `CommRing R`:
`det [[diag d, -u], [-uᵀ, w]] = w ∏ d_j - ∑ u_j^2 ∏_{l ≠ j} d_l`. -/
theorem det_arrowhead {n : ℕ} {R : Type*} [CommRing R] (d u : Fin n → R) (w : R) :
    (blockMatrix (Matrix.diagonal d) (-u) w).det =
      w * (∏ j : Fin n, d j) - ∑ j : Fin n, u j ^ 2 * ∏ l ∈ Finset.univ.erase j, d l := by
  classical
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R := blockMatrix (Matrix.diagonal d) (-u) w
  let S_swaps : Finset (Equiv.Perm (Fin (n + 1))) :=
    Finset.univ.image fun j : Fin n => Equiv.swap j.castSucc (Fin.last n)
  let S_perm : Finset (Equiv.Perm (Fin (n + 1))) := insert 1 S_swaps
  have h1_not_mem : (1 : Equiv.Perm (Fin (n + 1))) ∉ S_swaps := by
    simp only [S_swaps, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j heq
    have hval := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n)) heq
    simp only [Equiv.swap_apply_right, Equiv.Perm.one_apply] at hval
    exact Fin.castSucc_ne_last j hval
  have hswap_inj : Function.Injective (fun j : Fin n => Equiv.swap j.castSucc (Fin.last n)) := by
    intro j₁ j₂ heq
    have hval := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n)) heq
    simp only [Equiv.swap_apply_right] at hval
    exact Fin.castSucc_inj.mp hval
  have hA_sym : ∀ i j : Fin (n + 1), A j i = A i j := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · rfl
    · simp [A]
    · simp [A]
    · simp only [A, blockMatrix_castSucc_castSucc, Matrix.diagonal_apply]
      by_cases hij : j' = i'
      · subst hij; simp
      · simp [hij, Ne.symm hij]
  have hzero_outside : ∀ σ : Equiv.Perm (Fin (n + 1)), σ ∉ S_perm →
      ∏ i : Fin (n + 1), A (σ i) i = 0 := by
    intro σ hnot
    simp_rw [hA_sym]
    by_cases hbad : ∃ i : Fin n, σ i.castSucc ≠ i.castSucc ∧ σ i.castSucc ≠ Fin.last n
    · obtain ⟨i, hne1, hne2⟩ := hbad
      refine Finset.prod_eq_zero (Finset.mem_univ i.castSucc) ?_
      generalize hx : σ i.castSucc = x
      rw [hx] at hne1 hne2
      revert hne2 hne1
      refine Fin.lastCases (fun hne2 _ => (hne2 rfl).elim) (fun j _ hne1 => ?_) x
      have hij : i ≠ j := fun h => hne1 (by rw [h])
      simp [A, Matrix.diagonal_apply_ne _ hij]
    · push Not at hbad
      exfalso
      apply hnot
      generalize hlastv : σ (Fin.last n) = v
      revert hlastv
      refine Fin.lastCases (fun hlastv => ?_) (fun j hlastv => ?_) v
      · have hσ1 : σ = 1 := by
          ext x
          refine Fin.lastCases (by simp [hlastv]) (fun i => ?_) x
          rcases (by tauto : σ i.castSucc = i.castSucc ∨ σ i.castSucc = Fin.last n) with heq | heq
          · exact congrArg Fin.val heq
          · exfalso
            have hinj := σ.injective (heq.trans hlastv.symm)
            exact Fin.castSucc_ne_last i hinj
        rw [hσ1]
        exact Finset.mem_insert_self _ _
      · have hpre_ne : σ.symm (Fin.last n) ≠ Fin.last n := by
          intro heq
          have := congrArg σ heq
          rw [Equiv.apply_symm_apply, hlastv] at this
          exact Fin.castSucc_ne_last j this.symm
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, σ.symm (Fin.last n) = i₀.castSucc := by
          generalize hp : σ.symm (Fin.last n) = y
          rw [hp] at hpre_ne
          revert hpre_ne
          exact Fin.lastCases (fun hpre => (hpre rfl).elim) (fun i _ => ⟨i, rfl⟩) y
        have hσi₀ : σ i₀.castSucc = Fin.last n := by
          rw [← hi₀, Equiv.apply_symm_apply]
        have hfix : ∀ i : Fin n, i ≠ i₀ → σ i.castSucc = i.castSucc := by
          intro i hne
          rcases (by tauto : σ i.castSucc = i.castSucc ∨ σ i.castSucc = Fin.last n) with heq | heq
          · exact heq
          · exfalso
            have := σ.injective (heq.trans hσi₀.symm)
            exact hne (Fin.castSucc_inj.mp this)
        have hi₀j : i₀ = j := by
          by_contra hne
          have h1 := hfix j (Ne.symm hne)
          have := σ.injective (h1.trans hlastv.symm)
          exact Fin.castSucc_ne_last j this
        subst hi₀j
        have hσswap : σ = Equiv.swap i₀.castSucc (Fin.last n) := by
          ext x
          refine Fin.lastCases ?_ (fun i => ?_) x
          · rw [hlastv, Equiv.swap_apply_right]
          · by_cases hi : i = i₀
            · subst hi; rw [hσi₀, Equiv.swap_apply_left]
            · rw [hfix i hi, Equiv.swap_apply_of_ne_of_ne (by simpa [Fin.castSucc_inj] using hi)
                (Fin.castSucc_ne_last i)]
        rw [hσswap]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩)
  change A.det = _
  rw [Matrix.det_apply']
  rw [← Finset.sum_subset (Finset.subset_univ S_perm) (fun σ _ hnot => by
    rw [hzero_outside σ hnot, mul_zero])]
  rw [Finset.sum_insert h1_not_mem, Finset.sum_image (fun a _ b _ h => hswap_inj h)]
  have hterm1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (n + 1))) : ℤ) : R) *
      ∏ i : Fin (n + 1), A ((1 : Equiv.Perm (Fin (n + 1))) i) i = w * ∏ j : Fin n, d j := by
    simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply,
      Fin.prod_univ_castSucc]
    simp only [A, blockMatrix_last_last, blockMatrix_castSucc_castSucc, Matrix.diagonal_apply_eq]
    ring
  have hterm_swap : ∀ j : Fin n,
      ((Equiv.Perm.sign (Equiv.swap j.castSucc (Fin.last n)) : ℤ) : R) *
        ∏ i : Fin (n + 1), A (Equiv.swap j.castSucc (Fin.last n) i) i =
      -(u j ^ 2 * ∏ l ∈ Finset.univ.erase j, d l) := by
    intro j
    rw [Equiv.Perm.sign_swap (Fin.castSucc_ne_last j)]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Fin.prod_univ_castSucc, Equiv.swap_apply_right]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Equiv.swap_apply_left]
    have hrest : ∏ l ∈ Finset.univ.erase j,
        A (Equiv.swap j.castSucc (Fin.last n) l.castSucc) l.castSucc =
        ∏ l ∈ Finset.univ.erase j, d l := by
      refine Finset.prod_congr rfl fun l hl => ?_
      have hne : l ≠ j := (Finset.mem_erase.mp hl).1
      rw [Equiv.swap_apply_of_ne_of_ne (by simpa [Fin.castSucc_inj] using hne)
        (Fin.castSucc_ne_last l)]
      simp [A]
    rw [hrest]
    simp only [A, blockMatrix_castSucc_last, blockMatrix_last_castSucc, Pi.neg_apply]
    ring
  rw [hterm1, Finset.sum_congr rfl fun j _ => hterm_swap j, Finset.sum_neg_distrib, sub_eq_add_neg]

/-! ### Schur-Complement Characteristic Polynomial Identities -/

private lemma det_blockMatrix_schur {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    (blockMatrix (Matrix.diagonal (fun _ : Fin n => Polynomial.X) - A.map Polynomial.C)
      (fun i => -Polynomial.C (u i)) (Polynomial.C c)).det =
      Polynomial.C c * (A + c⁻¹ • Matrix.vecMulVec u u).charpoly := by
  let D : Matrix (Fin 1) (Fin 1) (Polynomial ℝ) := Matrix.of fun _ _ => Polynomial.C c
  let Dinv : Matrix (Fin 1) (Fin 1) (Polynomial ℝ) := Matrix.of fun _ _ => Polynomial.C c⁻¹
  have hDDinv : D * Dinv = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [D, Dinv, Matrix.mul_apply, ← map_mul, mul_inv_cancel₀ hc]
  have hDinvD : Dinv * D = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [D, Dinv, Matrix.mul_apply, ← map_mul, inv_mul_cancel₀ hc]
  let _ : Invertible D := ⟨Dinv, hDinvD, hDDinv⟩
  have hdet_sub :
      (blockMatrix (Matrix.diagonal (fun _ : Fin n => Polynomial.X) - A.map Polynomial.C)
        (fun i => -Polynomial.C (u i)) (Polynomial.C c)).det =
      (Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin n => Polynomial.X) - A.map Polynomial.C)
        (Matrix.of fun i (_ : Fin 1) => -Polynomial.C (u i))
        (Matrix.of fun (_ : Fin 1) j => -Polynomial.C (u j)) D).det := by
    unfold blockMatrix
    exact Matrix.det_submatrix_equiv_self finSumFinEquiv.symm _
  rw [hdet_sub, Matrix.det_fromBlocks₂₂]
  have hDdet : D.det = Polynomial.C c := by
    simp [D]
  rw [hDdet]
  congr 1
  rw [Matrix.charpoly, Matrix.charmatrix]
  congr 1
  ext1 i j
  have hinv00 : (⅟D) 0 0 = Polynomial.C c⁻¹ := rfl
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.diagonal_apply, Matrix.map_apply, Matrix.scalar_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hinv00,
    RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, map_add, map_mul]
  ring

lemma charpoly_blockMatrix_eq_arrowhead {n : ℕ} (γ u : Fin n → ℝ) (m : ℝ) :
    (blockMatrix (Matrix.diagonal γ) u m).charpoly =
      (Polynomial.X - Polynomial.C m) * (∏ j : Fin n, (Polynomial.X - Polynomial.C (γ j))) -
      ∑ j : Fin n, Polynomial.C (u j ^ 2) *
        ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (γ l)) := by
  have hcharmat : (blockMatrix (Matrix.diagonal γ) u m).charmatrix =
      blockMatrix (Matrix.diagonal fun j : Fin n => Polynomial.X - Polynomial.C (γ j))
        (-fun j : Fin n => Polynomial.C (u j)) (Polynomial.X - Polynomial.C m) := by
    ext i j
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp
    · simp [(Fin.castSucc_ne_last j').symm]
    · simp [Fin.castSucc_ne_last i']
    · simp only [blockMatrix_castSucc_castSucc, Fin.castSucc_inj, Matrix.diagonal_apply]
      split_ifs with h
      · subst h; simp
      · simp [Matrix.diagonal_apply_ne _ h]
  rw [Matrix.charpoly, hcharmat, det_arrowhead]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by simp [sq]

lemma schur_charpoly_K0 {n : ℕ} (γ u : Fin n → ℝ) {m : ℝ} (hm1 : m < 1) :
    Polynomial.C (1 - m) * (Matrix.diagonal γ + (1 - m)⁻¹ • Matrix.vecMulVec u u).charpoly =
      Polynomial.C (1 - m) * (∏ j : Fin n, (Polynomial.X - Polynomial.C (γ j))) -
      ∑ j : Fin n, Polynomial.C (u j ^ 2) *
        ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (γ l)) := by
  have h1m : 1 - m ≠ 0 := by linarith
  rw [← det_blockMatrix_schur (Matrix.diagonal γ) u h1m]
  have hmat :
      blockMatrix (Matrix.diagonal (fun _ : Fin n => Polynomial.X) -
          (Matrix.diagonal γ).map Polynomial.C)
        (fun i => -Polynomial.C (u i)) (Polynomial.C (1 - m)) =
      blockMatrix (Matrix.diagonal fun j : Fin n => Polynomial.X - Polynomial.C (γ j))
        (-fun j : Fin n => Polynomial.C (u j)) (Polynomial.C (1 - m)) := by
    congr 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.map_apply]
    split_ifs <;> simp
  rw [hmat, det_arrowhead]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by simp [sq]

lemma schur_charpoly_K1 {n : ℕ} (γ u : Fin n → ℝ) {m : ℝ} (hm0 : 0 < m) :
    Polynomial.C (-m) * (Matrix.diagonal γ - m⁻¹ • Matrix.vecMulVec u u).charpoly =
      Polynomial.C (-m) * (∏ j : Fin n, (Polynomial.X - Polynomial.C (γ j))) -
      ∑ j : Fin n, Polynomial.C (u j ^ 2) *
        ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (γ l)) := by
  have hnm : -m ≠ 0 := by linarith
  have hsub : Matrix.diagonal γ - m⁻¹ • Matrix.vecMulVec u u =
      Matrix.diagonal γ + (-m)⁻¹ • Matrix.vecMulVec u u := by
    rw [inv_neg, neg_smul, sub_eq_add_neg]
  rw [hsub, ← det_blockMatrix_schur (Matrix.diagonal γ) u hnm]
  have hmat :
      blockMatrix (Matrix.diagonal (fun _ : Fin n => Polynomial.X) -
          (Matrix.diagonal γ).map Polynomial.C)
        (fun i => -Polynomial.C (u i)) (Polynomial.C (-m)) =
      blockMatrix (Matrix.diagonal fun j : Fin n => Polynomial.X - Polynomial.C (γ j))
        (-fun j : Fin n => Polynomial.C (u j)) (Polynomial.C (-m)) := by
    congr 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.map_apply]
    split_ifs <;> simp
  rw [hmat, det_arrowhead]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by simp [sq]

/-! ### Bivariate Stability Analysis: Real Roots of `M`, Simple Poles, Positive Residues -/

private lemma exists_angle_im_pos {c : ℂ} (hc : c ≠ 0) {p : ℕ} (hp : 0 < p) :
    ∃ θ : ℝ, 0 < (c * Complex.exp (-(((p : ℝ) * θ : ℝ) : ℂ) * Complex.I)).im := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  by_cases him_pos : 0 < c.im
  · refine ⟨0, ?_⟩
    simpa using him_pos
  · by_cases him_neg : c.im < 0
    · refine ⟨Real.pi / p, ?_⟩
      have harg : (p : ℝ) * (Real.pi / p) = Real.pi := by field_simp
      rw [harg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg,
        inv_one, mul_neg_one, Complex.neg_im]
      linarith
    · have him0 : c.im = 0 := le_antisymm (not_lt.mp him_pos) (not_lt.mp him_neg)
      have hre_ne : c.re ≠ 0 := fun hre0 => hc (Complex.ext hre0 him0)
      rcases lt_or_gt_of_ne hre_ne with hre_neg | hre_pos
      · refine ⟨Real.pi / (2 * p), ?_⟩
        have harg : (p : ℝ) * (Real.pi / (2 * p)) = Real.pi / 2 := by field_simp
        rw [harg, neg_mul, Complex.exp_neg, Complex.ofReal_div,
          Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I, mul_neg,
          Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im]
        simp only [mul_one, mul_zero, add_zero]
        linarith
      · refine ⟨-(Real.pi / (2 * p)), ?_⟩
        have harg : (p : ℝ) * -(Real.pi / (2 * p)) = -(Real.pi / 2) := by field_simp
        rw [harg, Complex.ofReal_neg, neg_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
          Complex.exp_pi_div_two_mul_I, Complex.mul_im, Complex.I_re, Complex.I_im]
        simp only [mul_one, mul_zero, add_zero]
        exact hre_pos

private lemma no_uhp_roots_M {M Q₁ : Polynomial ℝ} (hMne : M ≠ 0)
    (hstab : ∀ t z : ℂ, 0 < t.im → 0 < z.im → z * Polynomial.aeval t M - Polynomial.aeval t Q₁ ≠ 0) :
    ∀ t₀ : ℂ, 0 < t₀.im → Polynomial.aeval t₀ M ≠ 0 := by
  intro t₀ ht₀ hM0
  by_cases hQ0 : Polynomial.aeval t₀ Q₁ = 0
  · apply hstab t₀ Complex.I ht₀ (by simp)
    rw [hM0, hQ0]; ring
  · let MC : Polynomial ℂ := M.map (algebraMap ℝ ℂ)
    have hMC_ne : MC ≠ 0 := Polynomial.map_ne_zero hMne
    have hMC0 : MC.eval t₀ = 0 := by
      simpa [MC, Polynomial.aeval_def, Polynomial.eval_map] using hM0
    obtain ⟨M₁, hfac, hndvd⟩ := MC.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hMC_ne t₀
    let p : ℕ := MC.rootMultiplicity t₀
    have hp_pos : 0 < p := (Polynomial.rootMultiplicity_pos hMC_ne).mpr hMC0
    have hM₁_ne : M₁.eval t₀ ≠ 0 := by
      intro h0
      exact hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
    let c : ℂ := Polynomial.aeval t₀ Q₁ / M₁.eval t₀
    have hc_ne : c ≠ 0 := div_ne_zero hQ0 hM₁_ne
    obtain ⟨θ, hθ⟩ := exists_angle_im_pos hc_ne hp_pos
    let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hw_pow : w ^ p = Complex.exp (((p : ℝ) * θ : ℝ) * Complex.I) := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hw_pow_ne : w ^ p ≠ 0 := pow_ne_zero p (Complex.exp_ne_zero _)
    let ε : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ)⁻¹
    have hε_pos : ∀ k, 0 < ε k := fun k => inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
    have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    let t : ℕ → ℂ := fun k => t₀ + (ε k : ℂ) * w
    have ht_tendsto : Filter.Tendsto t Filter.atTop (nhds t₀) := by
      have h1 : Filter.Tendsto (fun k => (ε k : ℂ) * w) Filter.atTop (nhds 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp hε_tendsto).mul
          (tendsto_const_nhds (x := w))
      simpa using (tendsto_const_nhds (x := t₀)).add h1
    have hev_im : ∀ᶠ k in Filter.atTop, 0 < (t k).im :=
      (Complex.continuous_im.tendsto t₀ |>.comp ht_tendsto).eventually (lt_mem_nhds ht₀)
    let QC : Polynomial ℂ := Q₁.map (algebraMap ℝ ℂ)
    have hQ_tendsto : Filter.Tendsto (fun k => QC.eval (t k)) Filter.atTop (nhds (QC.eval t₀)) :=
      (QC.continuous.tendsto t₀).comp ht_tendsto
    have hM₁_tendsto : Filter.Tendsto (fun k => M₁.eval (t k)) Filter.atTop (nhds (M₁.eval t₀)) :=
      (M₁.continuous.tendsto t₀).comp ht_tendsto
    have hev_M₁_ne : ∀ᶠ k in Filter.atTop, M₁.eval (t k) ≠ 0 :=
      hM₁_tendsto.eventually_ne hM₁_ne
    have hquot_tendsto :
        Filter.Tendsto (fun k => QC.eval (t k) / (w ^ p * M₁.eval (t k))) Filter.atTop
          (nhds (c * Complex.exp (-((p : ℝ) * θ : ℝ) * Complex.I))) := by
      have hden : Filter.Tendsto (fun k => w ^ p * M₁.eval (t k)) Filter.atTop
          (nhds (w ^ p * M₁.eval t₀)) :=
        (tendsto_const_nhds (x := w ^ p)).mul hM₁_tendsto
      have hdiv := hQ_tendsto.div hden (mul_ne_zero hw_pow_ne hM₁_ne)
      have hlim : QC.eval t₀ / (w ^ p * M₁.eval t₀) =
          c * Complex.exp (-((p : ℝ) * θ : ℝ) * Complex.I) := by
        have hQt₀ : QC.eval t₀ = Polynomial.aeval t₀ Q₁ := by
          simp [QC, Polynomial.aeval_def, Polynomial.eval_map]
        rw [hQt₀, hw_pow, neg_mul, Complex.exp_neg, ← div_eq_mul_inv]
        dsimp [c]
        rw [div_div, mul_comm]
      rwa [hlim] at hdiv
    have hev_quot_im : ∀ᶠ k in Filter.atTop, 0 < (QC.eval (t k) / (w ^ p * M₁.eval (t k))).im :=
      (Complex.continuous_im.tendsto _ |>.comp hquot_tendsto).eventually (lt_mem_nhds hθ)
    obtain ⟨k, hkim, hkM₁, hkquot⟩ := (hev_im.and (hev_M₁_ne.and hev_quot_im)).exists
    have hMC_eval : MC.eval (t k) = ((ε k : ℂ) ^ p) * (w ^ p * M₁.eval (t k)) := by
      conv_lhs => rw [hfac]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, t, add_sub_cancel_left, mul_pow, p]
      ring
    have hM_ne : Polynomial.aeval (t k) M ≠ 0 := by
      have : MC.eval (t k) ≠ 0 := by
        rw [hMC_eval]
        exact mul_ne_zero (pow_ne_zero p (Complex.ofReal_ne_zero.mpr (hε_pos k).ne'))
          (mul_ne_zero hw_pow_ne hkM₁)
      simpa [MC, Polynomial.aeval_def, Polynomial.eval_map] using this
    let z : ℂ := Polynomial.aeval (t k) Q₁ / Polynomial.aeval (t k) M
    have hz_eq : z = (((ε k) ^ p : ℝ) : ℂ)⁻¹ * (QC.eval (t k) / (w ^ p * M₁.eval (t k))) := by
      have hQt : Polynomial.aeval (t k) Q₁ = QC.eval (t k) := by
        simp [QC, Polynomial.aeval_def, Polynomial.eval_map]
      have hMt : Polynomial.aeval (t k) M = MC.eval (t k) := by
        simp [MC, Polynomial.aeval_def, Polynomial.eval_map]
      dsimp [z]
      rw [hQt, hMt, hMC_eval, Complex.ofReal_pow]
      field_simp [Complex.ofReal_ne_zero.mpr (hε_pos k).ne', hw_pow_ne, hkM₁]
    have hz_im : 0 < z.im := by
      rw [hz_eq, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      exact mul_pos (inv_pos.mpr (pow_pos (hε_pos k) p)) hkquot
    apply hstab (t k) z hkim hz_im
    dsimp [z]
    rw [div_mul_cancel₀ _ hM_ne, sub_self]

private lemma simple_pole_pos_residue {D₀ Mtilde Q₁tilde : Polynomial ℝ}
    (hMt_ne : Mtilde ≠ 0)
    (hstab : ∀ t z : ℂ, 0 < t.im → 0 < z.im →
      z * Polynomial.aeval t (D₀ * Mtilde) - Polynomial.aeval t (D₀ * Q₁tilde) ≠ 0)
    (hnoM : ∀ t : ℂ, 0 < t.im → Polynomial.aeval t (D₀ * Mtilde) ≠ 0)
    {μ : ℝ} (hμ_root : Mtilde.IsRoot μ) (hQ_ne : Q₁tilde.eval μ ≠ 0) :
    Mtilde.rootMultiplicity μ = 1 ∧
      ∀ M₁ : Polynomial ℝ, Mtilde = (Polynomial.X - Polynomial.C μ) * M₁ →
        0 < Q₁tilde.eval μ / M₁.eval μ := by
  obtain ⟨M₁, hfac, hndvd⟩ := Mtilde.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hMt_ne μ
  let p : ℕ := Mtilde.rootMultiplicity μ
  have hp_pos : 0 < p := (Polynomial.rootMultiplicity_pos hMt_ne).mpr hμ_root
  have hM₁_ne : M₁.eval μ ≠ 0 := fun h0 => hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  let c : ℝ := Q₁tilde.eval μ / M₁.eval μ
  have hc_ne : c ≠ 0 := div_ne_zero hQ_ne hM₁_ne
  have hsin_nonneg : ∀ θ : ℝ, 0 < θ → θ < Real.pi → 0 ≤ c * Real.sin ((p : ℝ) * θ) := by
    intro θ hθ0 hθpi
    let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hw_im : w.im = Real.sin θ := by
      dsimp [w]
      rw [Complex.exp_mul_I]
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    have hw_pow : w ^ p = Complex.exp (((p : ℝ) * θ : ℝ) * Complex.I) := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hw_pow_ne : w ^ p ≠ 0 := pow_ne_zero p (Complex.exp_ne_zero _)
    let ε : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ)⁻¹
    have hε_pos : ∀ k, 0 < ε k := fun k => inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
    have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    let t : ℕ → ℂ := fun k => (μ : ℂ) + (ε k : ℂ) * w
    have ht_im : ∀ k, 0 < (t k).im := by
      intro k
      simp only [t, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, zero_mul, add_zero, hw_im]
      exact mul_pos (hε_pos k) hsin_pos
    have ht_tendsto : Filter.Tendsto t Filter.atTop (nhds (μ : ℂ)) := by
      have h1 : Filter.Tendsto (fun k => (ε k : ℂ) * w) Filter.atTop (nhds 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp hε_tendsto).mul
          (tendsto_const_nhds (x := w))
      simpa using (tendsto_const_nhds (x := (μ : ℂ))).add h1
    let QC : Polynomial ℂ := Q₁tilde.map (algebraMap ℝ ℂ)
    let M₁C : Polynomial ℂ := M₁.map (algebraMap ℝ ℂ)
    have hQ_tendsto : Filter.Tendsto (fun k => QC.eval (t k)) Filter.atTop
        (nhds ((Q₁tilde.eval μ : ℝ) : ℂ)) := by
      have h := (QC.continuous.tendsto (μ : ℂ)).comp ht_tendsto
      have hμ : QC.eval (μ : ℂ) = ((Q₁tilde.eval μ : ℝ) : ℂ) := by
        change (Q₁tilde.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ μ) = algebraMap ℝ ℂ (Q₁tilde.eval μ)
        rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply]
        simp [Polynomial.aeval_def]
      simpa only [Function.comp_def, hμ] using h
    have hM₁_tendsto : Filter.Tendsto (fun k => M₁C.eval (t k)) Filter.atTop
        (nhds ((M₁.eval μ : ℝ) : ℂ)) := by
      have h := (M₁C.continuous.tendsto (μ : ℂ)).comp ht_tendsto
      have hμ : M₁C.eval (μ : ℂ) = ((M₁.eval μ : ℝ) : ℂ) := by
        change (M₁.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ μ) = algebraMap ℝ ℂ (M₁.eval μ)
        rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply]
        simp [Polynomial.aeval_def]
      simpa only [Function.comp_def, hμ] using h
    have hquot_tendsto :
        Filter.Tendsto (fun k => (QC.eval (t k) / (w ^ p * M₁C.eval (t k))).im) Filter.atTop
          (nhds (-(c * Real.sin ((p : ℝ) * θ)))) := by
      have hden : Filter.Tendsto (fun k => w ^ p * M₁C.eval (t k)) Filter.atTop
          (nhds (w ^ p * ((M₁.eval μ : ℝ) : ℂ))) :=
        (tendsto_const_nhds (x := w ^ p)).mul hM₁_tendsto
      have hdiv := hQ_tendsto.div hden
        (mul_ne_zero hw_pow_ne (Complex.ofReal_ne_zero.mpr hM₁_ne))
      have him := (Complex.continuous_im.tendsto _).comp hdiv
      have hlim_im : (((Q₁tilde.eval μ : ℝ) : ℂ) / (w ^ p * ((M₁.eval μ : ℝ) : ℂ))).im =
          -(c * Real.sin ((p : ℝ) * θ)) := by
        have hrew : ((Q₁tilde.eval μ : ℝ) : ℂ) / (w ^ p * ((M₁.eval μ : ℝ) : ℂ)) =
            (c : ℂ) * Complex.exp (-(((p : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          rw [hw_pow, neg_mul, Complex.exp_neg, ← div_eq_mul_inv]
          dsimp [c]
          rw [Complex.ofReal_div, div_div, mul_comm]
        rw [hrew, ← Complex.ofReal_neg, Complex.exp_mul_I]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
          Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
          Complex.sin_ofReal_re, Complex.sin_ofReal_im, Real.sin_neg]
        ring
      simpa only [Function.comp_def, Pi.div_apply, hlim_im] using him
    have hnonpos : ∀ k, (QC.eval (t k) / (w ^ p * M₁C.eval (t k))).im ≤ 0 := by
      intro k
      have hDM_ne : Polynomial.aeval (t k) (D₀ * Mtilde) ≠ 0 := hnoM (t k) (ht_im k)
      have hD_ne : Polynomial.aeval (t k) D₀ ≠ 0 := by
        intro h0; rw [map_mul, h0, zero_mul] at hDM_ne; exact hDM_ne rfl
      have hMt_eval_ne : Polynomial.aeval (t k) Mtilde ≠ 0 := by
        intro h0; rw [map_mul, h0, mul_zero] at hDM_ne; exact hDM_ne rfl
      let z : ℂ := Polynomial.aeval (t k) (D₀ * Q₁tilde) / Polynomial.aeval (t k) (D₀ * Mtilde)
      have hz_nonpos : z.im ≤ 0 := by
        by_contra hpos
        push Not at hpos
        apply hstab (t k) z (ht_im k) hpos
        dsimp [z]
        rw [div_mul_cancel₀ _ hDM_ne, sub_self]
      have hz_eq : z = (((ε k) ^ p : ℝ) : ℂ)⁻¹ * (QC.eval (t k) / (w ^ p * M₁C.eval (t k))) := by
        have hM₁_eval : Polynomial.aeval (t k) M₁ = M₁C.eval (t k) := by
          simp [M₁C, Polynomial.aeval_def, Polynomial.eval_map]
        have hM_fac_eval : Polynomial.aeval (t k) Mtilde =
            ((ε k : ℂ) ^ p) * (w ^ p * M₁C.eval (t k)) := by
          conv_lhs => rw [hfac]
          simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, hM₁_eval,
            t, add_sub_cancel_left, mul_pow, p]
          ring
        have hM₁k_ne : M₁C.eval (t k) ≠ 0 := by
          intro h0; rw [h0, mul_zero, mul_zero] at hM_fac_eval; exact hMt_eval_ne hM_fac_eval
        have hQk : Polynomial.aeval (t k) Q₁tilde = QC.eval (t k) := by
          simp [QC, Polynomial.aeval_def, Polynomial.eval_map]
        dsimp [z]
        rw [map_mul, map_mul, mul_div_mul_left _ _ hD_ne, hQk, hM_fac_eval, Complex.ofReal_pow]
        field_simp [Complex.ofReal_ne_zero.mpr (hε_pos k).ne', hw_pow_ne, hM₁k_ne]
      rw [hz_eq, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at hz_nonpos
      exact nonpos_of_mul_nonpos_right hz_nonpos (inv_pos.mpr (pow_pos (hε_pos k) p))
    have hlim_nonpos : -(c * Real.sin ((p : ℝ) * θ)) ≤ 0 :=
      le_of_tendsto hquot_tendsto (Filter.Eventually.of_forall hnonpos)
    linarith
  have hp1 : p = 1 := by
    by_contra hne1
    have hp2 : 2 ≤ p := by omega
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have h1 := hsin_nonneg (Real.pi / (2 * p)) (by positivity) (by
      have : (Real.pi / (2 * p)) < Real.pi / 1 :=
        div_lt_div_of_pos_left Real.pi_pos zero_lt_one (by linarith)
      simpa using this)
    have h2 := hsin_nonneg (3 * Real.pi / (2 * p)) (by positivity) (by
      have hlt : (3 : ℝ) < 2 * (p : ℝ) := by linarith
      calc
        3 * Real.pi / (2 * p) < (2 * p) * Real.pi / (2 * p) := by gcongr
        _ = Real.pi := mul_div_cancel_left₀ Real.pi (by positivity))
    have hsin1 : Real.sin ((p : ℝ) * (Real.pi / (2 * p))) = 1 := by
      have : (p : ℝ) * (Real.pi / (2 * p)) = Real.pi / 2 := by field_simp
      rw [this, Real.sin_pi_div_two]
    have hsin2 : Real.sin ((p : ℝ) * (3 * Real.pi / (2 * p))) = -1 := by
      have : (p : ℝ) * (3 * Real.pi / (2 * p)) = Real.pi / 2 + Real.pi := by field_simp; ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin1, mul_one] at h1
    rw [hsin2, mul_neg_one] at h2
    exact hc_ne (le_antisymm (by linarith) h1)
  have hc_pos : 0 < c := by
    have h := hsin_nonneg (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos])
    rw [hp1, Nat.cast_one, one_mul, Real.sin_pi_div_two, mul_one] at h
    exact lt_of_le_of_ne h (Ne.symm hc_ne)
  refine ⟨hp1, fun M₁' hfac' => ?_⟩
  rw [show Mtilde.rootMultiplicity μ = 1 from hp1, pow_one] at hfac
  have hM₁_eq : M₁' = M₁ :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero μ) (hfac'.symm.trans hfac)
  rw [hM₁_eq]
  exact hc_pos

/-- Lemma 2 (Arrowhead Realization): Given bivariate-stable `H(t, z) = z M(t) - Q₁(t)` with
`Q₀ = (1 - m) g₀`, `Q₁ = m g₁`, `M = Q₀ + Q₁`, there exists a real symmetric arrowhead matrix
`K = blockMatrix (diagonal γ) u m` whose characteristic polynomial is `X Q₀ + (X - 1) Q₁` and
whose Schur-complement matrices `K⁰, K¹` have characteristic polynomials `g₀, g₁`. -/
theorem exists_arrowhead_realization {n : ℕ} {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    {g₀ g₁ : Polynomial ℝ}
    (hg₀_mon : g₀.Monic) (hg₀_deg : g₀.natDegree = n)
    (hg₁_mon : g₁.Monic) (hg₁_deg : g₁.natDegree = n)
    (hstab : ∀ t z : ℂ, 0 < t.im → 0 < z.im →
      z * Polynomial.aeval t (Polynomial.C (1 - m) * g₀ + Polynomial.C m * g₁) -
        Polynomial.aeval t (Polynomial.C m * g₁) ≠ 0) :
    ∃ (γ u : Fin n → ℝ),
      (blockMatrix (Matrix.diagonal γ) u m).charpoly =
        Polynomial.X * (Polynomial.C (1 - m) * g₀) +
        (Polynomial.X - 1) * (Polynomial.C m * g₁) ∧
      (Matrix.diagonal γ + (1 - m)⁻¹ • Matrix.vecMulVec u u).charpoly = g₀ ∧
      (Matrix.diagonal γ - m⁻¹ • Matrix.vecMulVec u u).charpoly = g₁ := by
  let Q₀ : Polynomial ℝ := Polynomial.C (1 - m) * g₀
  let Q₁ : Polynomial ℝ := Polynomial.C m * g₁
  let M : Polynomial ℝ := Q₀ + Q₁
  have h1m : 1 - m ≠ 0 := by linarith
  -- Step 1: `M` is monic of degree `n` and splits over `ℝ`.
  have hM_coeff_gt : ∀ d, n < d → M.coeff d = 0 := by
    intro d hd
    simp only [M, Q₀, Q₁, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hg₀_deg.symm ▸ hd),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hg₁_deg.symm ▸ hd)]
    ring
  have hM_coeff_n : M.coeff n = 1 := by
    simp only [M, Q₀, Q₁, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h0 : g₀.coeff n = 1 := (congrArg (fun d => g₀.coeff d) hg₀_deg.symm).trans hg₀_mon.coeff_natDegree
    have h1 : g₁.coeff n = 1 := (congrArg (fun d => g₁.coeff d) hg₁_deg.symm).trans hg₁_mon.coeff_natDegree
    rw [h0, h1]; ring
  have hM_deg : M.natDegree = n := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; exact hM_coeff_gt
    · apply Polynomial.le_natDegree_of_ne_zero; rw [hM_coeff_n]; exact one_ne_zero
  have hM_mon : M.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hM_deg, hM_coeff_n]
  have hM_no_uhp : ∀ t₀ : ℂ, 0 < t₀.im → Polynomial.aeval t₀ M ≠ 0 :=
    no_uhp_roots_M hM_mon.ne_zero hstab
  obtain ⟨γ_all, hM_prod⟩ := exists_real_roots_of_no_uhp_roots hM_mon hM_deg hM_no_uhp
  have hM_splits : M.Splits := by
    rw [hM_prod]
    exact Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C _
  -- Step 2: Monic GCD factorization `M = D₀ * Mtilde`, `Q₁ = D₀ * Q₁tilde`.
  let G : Polynomial ℝ := EuclideanDomain.gcd Q₁ M
  have hG_dvd_Q₁ : G ∣ Q₁ := EuclideanDomain.gcd_dvd_left Q₁ M
  have hG_dvd_M : G ∣ M := EuclideanDomain.gcd_dvd_right Q₁ M
  have hG_ne : G ≠ 0 := fun h0 => hM_mon.ne_zero (zero_dvd_iff.mp (h0 ▸ hG_dvd_M))
  let D₀ : Polynomial ℝ := Polynomial.C G.leadingCoeff⁻¹ * G
  have hD₀_mon : D₀.Monic := by
    have hlc_ne : G.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG_ne
    rw [Polynomial.Monic, Polynomial.leadingCoeff,
      Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne), Polynomial.coeff_C_mul,
      ← Polynomial.leadingCoeff, inv_mul_cancel₀ hlc_ne]
  have hD₀_dvd_Q₁ : D₀ ∣ Q₁ := by
    obtain ⟨q, hq⟩ := hG_dvd_Q₁
    refine ⟨Polynomial.C G.leadingCoeff * q, ?_⟩
    dsimp [D₀]
    rw [← mul_assoc, mul_comm (Polynomial.C G.leadingCoeff⁻¹ * G), ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hG_ne), map_one, one_mul]
    exact hq
  have hD₀_dvd_M : D₀ ∣ M := by
    obtain ⟨q, hq⟩ := hG_dvd_M
    refine ⟨Polynomial.C G.leadingCoeff * q, ?_⟩
    dsimp [D₀]
    rw [← mul_assoc, mul_comm (Polynomial.C G.leadingCoeff⁻¹ * G), ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hG_ne), map_one, one_mul]
    exact hq
  obtain ⟨Mtilde, hM_eq⟩ := hD₀_dvd_M
  obtain ⟨Q₁tilde, hQ₁_eq⟩ := hD₀_dvd_Q₁
  have hMt_mon : Mtilde.Monic := hD₀_mon.of_mul_monic_left (hM_eq ▸ hM_mon)
  have hD₀_splits : D₀.Splits := hM_splits.of_dvd hM_mon.ne_zero ⟨Mtilde, hM_eq⟩
  have hMt_splits : Mtilde.Splits :=
    hM_splits.of_dvd hM_mon.ne_zero ⟨D₀, by rw [mul_comm, ← hM_eq]⟩
  have hcoprime_eval : ∀ r : ℝ, Mtilde.IsRoot r → Q₁tilde.eval r ≠ 0 := by
    intro r hr hQr
    have hd1 : Polynomial.X - Polynomial.C r ∣ Mtilde := Polynomial.dvd_iff_isRoot.mpr hr
    have hd2 : Polynomial.X - Polynomial.C r ∣ Q₁tilde := Polynomial.dvd_iff_isRoot.mpr hQr
    obtain ⟨a, ha⟩ := hd1
    obtain ⟨b, hb⟩ := hd2
    have hdiv_M : D₀ * (Polynomial.X - Polynomial.C r) ∣ M := ⟨a, by rw [hM_eq, ha]; ring⟩
    have hdiv_Q₁ : D₀ * (Polynomial.X - Polynomial.C r) ∣ Q₁ := ⟨b, by rw [hQ₁_eq, hb]; ring⟩
    have hdiv_G : D₀ * (Polynomial.X - Polynomial.C r) ∣ G :=
      EuclideanDomain.dvd_gcd hdiv_Q₁ hdiv_M
    have hdiv_D₀ : D₀ * (Polynomial.X - Polynomial.C r) ∣ D₀ :=
      hdiv_G.trans ⟨Polynomial.C G.leadingCoeff⁻¹, by dsimp [D₀]; ring⟩
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdiv_D₀ hD₀_mon.ne_zero
    have hdeg_mul : (D₀ * (Polynomial.X - Polynomial.C r)).natDegree = D₀.natDegree + 1 := by
      rw [Polynomial.Monic.natDegree_mul' hD₀_mon (Polynomial.X_sub_C_ne_zero r),
        Polynomial.natDegree_X_sub_C]
    omega
  -- Step 3: Enumerate roots of `Mtilde` (`μ : Fin s → ℝ`) and `D₀` (`ν : Fin d → ℝ`).
  let s : ℕ := Mtilde.natDegree
  let d : ℕ := D₀.natDegree
  have hds_eq : s + d = n := by
    have := congrArg Polynomial.natDegree hM_eq
    rw [hM_deg, Polynomial.Monic.natDegree_mul' hD₀_mon hMt_mon.ne_zero] at this
    omega
  have hMt_card : Mtilde.roots.card = s := Polynomial.splits_iff_card_roots.mp hMt_splits
  have hD₀_card : D₀.roots.card = d := Polynomial.splits_iff_card_roots.mp hD₀_splits
  let lμ : List ℝ := Mtilde.roots.toList
  have hlμ_len : lμ.length = s := by rw [Multiset.length_toList, hMt_card]
  let μ : Fin s → ℝ := fun j => lμ.get (j.cast hlμ_len.symm)
  have hMt_prod : Mtilde = ∏ j : Fin s, (Polynomial.X - Polynomial.C (μ j)) := by
    have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hMt_mon hMt_card
    have hms : Mtilde.roots = Multiset.map μ Finset.univ.val := by
      have h1 : Mtilde.roots = (lμ : Multiset ℝ) := (Multiset.coe_toList _).symm
      have h2 : lμ = List.ofFn μ := by
        refine List.ext_get (by rw [List.length_ofFn, hlμ_len]) fun k hk1 hk2 => ?_
        rw [List.get_ofFn]; rfl
      calc
        Mtilde.roots = (lμ : Multiset ℝ) := h1
        _ = (List.ofFn μ : Multiset ℝ) := congrArg _ h2
        _ = Multiset.map μ Finset.univ.val := by rw [← Fin.univ_val_map]
    rw [← hfac, hms, Multiset.map_map]
    rfl
  let lν : List ℝ := D₀.roots.toList
  have hlν_len : lν.length = d := by rw [Multiset.length_toList, hD₀_card]
  let ν : Fin d → ℝ := fun j => lν.get (j.cast hlν_len.symm)
  have hD₀_prod : D₀ = ∏ j : Fin d, (Polynomial.X - Polynomial.C (ν j)) := by
    have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hD₀_mon hD₀_card
    have hms : D₀.roots = Multiset.map ν Finset.univ.val := by
      have h1 : D₀.roots = (lν : Multiset ℝ) := (Multiset.coe_toList _).symm
      have h2 : lν = List.ofFn ν := by
        refine List.ext_get (by rw [List.length_ofFn, hlν_len]) fun k hk1 hk2 => ?_
        rw [List.get_ofFn]; rfl
      calc
        D₀.roots = (lν : Multiset ℝ) := h1
        _ = (List.ofFn ν : Multiset ℝ) := congrArg _ h2
        _ = Multiset.map ν Finset.univ.val := by rw [← Fin.univ_val_map]
    rw [← hfac, hms, Multiset.map_map]
    rfl
  -- Step 4: Simple poles (`μ` injective) and strictly positive residues `c j > 0`.
  have hsimple_and_pos : ∀ j : Fin s,
      Mtilde.rootMultiplicity (μ j) = 1 ∧
        0 < Q₁tilde.eval (μ j) / ∏ l ∈ Finset.univ.erase j, (μ j - μ l) := by
    intro j
    have hroot : Mtilde.IsRoot (μ j) := by
      rw [Polynomial.IsRoot, hMt_prod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have hsp := simple_pole_pos_residue hMt_mon.ne_zero
      (fun t z ht hz => by rw [← hM_eq, ← hQ₁_eq]; exact hstab t z ht hz)
      (fun t ht => by rw [← hM_eq]; exact hM_no_uhp t ht) hroot (hcoprime_eval (μ j) hroot)
    refine ⟨hsp.1, ?_⟩
    have hfac_j : Mtilde = (Polynomial.X - Polynomial.C (μ j)) *
        ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (μ l)) := by
      rw [hMt_prod]
      exact (Finset.mul_prod_erase Finset.univ (fun l : Fin s => Polynomial.X - Polynomial.C (μ l))
        (Finset.mem_univ j)).symm
    have hpos := hsp.2 _ hfac_j
    simpa [Polynomial.eval_prod] using hpos
  have hμ_inj : Function.Injective μ := by
    intro j₁ j₂ heq
    by_contra hne
    have hcard_ge : 2 ≤ Mtilde.rootMultiplicity (μ j₁) := by
      have hcount : Mtilde.rootMultiplicity (μ j₁) = Multiset.count (μ j₁) Mtilde.roots :=
        (Polynomial.count_roots Mtilde).symm
      have hms : Mtilde.roots = Multiset.map μ Finset.univ.val := by
        rw [hMt_prod, Polynomial.roots_prod _ _
          (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
        simp [Polynomial.roots_X_sub_C]
      rw [hcount, hms, Multiset.count_map]
      have hpair : ({j₁, j₂} : Finset (Fin s)) ⊆ Finset.univ.filter (fun i => μ j₁ = μ i) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hi with rfl | rfl
        · rfl
        · exact heq
      have hcard2 : ({j₁, j₂} : Finset (Fin s)).card = 2 := Finset.card_pair hne
      have hle := Finset.card_le_card hpair
      rw [hcard2] at hle
      exact hle
    have h1 := (hsimple_and_pos j₁).1
    omega
  let c : Fin s → ℝ := fun j => Q₁tilde.eval (μ j) / ∏ l ∈ Finset.univ.erase j, (μ j - μ l)
  have hc_pos : ∀ j : Fin s, 0 < c j := fun j => (hsimple_and_pos j).2
  -- Step 5: Lagrange interpolation identity `Q₁tilde - C m * Mtilde = ∑ c_j ∏_{l ≠ j} (X - μ_l)`.
  have hQ₁t_coeff_s : Q₁tilde.coeff s = m ∧ ∀ k, s < k → Q₁tilde.coeff k = 0 := by
    have hQ₁_deg : Q₁.natDegree = n := by
      rw [Polynomial.natDegree_C_mul hm0.ne', hg₁_deg]
    have hQ₁_lc : Q₁.leadingCoeff = m := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hg₁_mon.leadingCoeff, mul_one]
    have hQ₁t_ne : Q₁tilde ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hQ₁_eq
      exact (Polynomial.C_ne_zero.mpr hm0.ne') (by
        have := congrArg Polynomial.leadingCoeff hQ₁_eq
        rw [hQ₁_lc, Polynomial.leadingCoeff_zero] at this
        exact Polynomial.C_eq_zero.mpr this)
    have hQ₁t_deg : Q₁tilde.natDegree = s := by
      have := congrArg Polynomial.natDegree hQ₁_eq
      rw [hQ₁_deg, Polynomial.Monic.natDegree_mul' hD₀_mon hQ₁t_ne] at this
      omega
    have hQ₁t_lc : Q₁tilde.leadingCoeff = m := by
      have := congrArg Polynomial.leadingCoeff hQ₁_eq
      rw [hQ₁_lc, Polynomial.leadingCoeff_mul, hD₀_mon.leadingCoeff, one_mul] at this
      exact this.symm
    refine ⟨?_, fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (hQ₁t_deg.symm ▸ hk)⟩
    rw [← hQ₁t_deg, ← Polynomial.leadingCoeff, hQ₁t_lc]
  have hlagrange :
      Q₁tilde - Polynomial.C m * Mtilde =
        ∑ j : Fin s, Polynomial.C (c j) *
          ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (μ l)) := by
    let Δ : Polynomial ℝ :=
      (Q₁tilde - Polynomial.C m * Mtilde) -
        ∑ j : Fin s, Polynomial.C (c j) *
          ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (μ l))
    suffices hΔ : Δ = 0 from sub_eq_zero.mp hΔ
    have hΔ_coeff_ge : ∀ k, s ≤ k → Δ.coeff k = 0 := by
      intro k hk
      have hterm_zero : ∀ j : Fin s,
          (Polynomial.C (c j) *
            ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (μ l))).coeff k = 0 := by
        intro j
        have hdeg_lt : (Polynomial.C (c j) *
            ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (μ l))).natDegree < s := by
          refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun l _ => Polynomial.monic_X_sub_C _)]
          simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          have hs_pos : 0 < s := Fin.pos j
          omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg_lt hk)
      simp only [Δ, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_zero fun j _ => hterm_zero j, sub_zero, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hk with rfl | hgt
      · have hMt_c : Mtilde.coeff s = 1 := hMt_mon.coeff_natDegree
        rw [hQ₁t_coeff_s.1, hMt_c, mul_one, sub_self]
      · rw [hQ₁t_coeff_s.2 k hgt, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, sub_self]
    by_cases hs0 : s = 0
    · ext k
      exact hΔ_coeff_ge k (hs0 ▸ Nat.zero_le k)
    · by_contra hΔ_ne
      have hΔ_deg_lt : Δ.natDegree < s := by
        by_contra hge
        push Not at hge
        exact Polynomial.leadingCoeff_ne_zero.mpr hΔ_ne (hΔ_coeff_ge Δ.natDegree hge)
      have hroots_sub : (Finset.univ.image μ) ⊆ Δ.roots.toFinset := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨r, _, rfl⟩ := hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hΔ_ne]
        simp only [Δ, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_X]
        have hMtr : Mtilde.eval (μ r) = 0 := by
          rw [hMt_prod, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
        rw [hMtr, mul_zero, sub_zero]
        have hsum_r : ∑ j : Fin s, c j * ∏ l ∈ Finset.univ.erase j, (μ r - μ l) = Q₁tilde.eval (μ r) := by
          rw [Finset.sum_eq_single r]
          · have hden_ne : ∏ l ∈ Finset.univ.erase r, (μ r - μ l) ≠ 0 := by
              refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
              have hne : l ≠ r := (Finset.mem_erase.mp hl).1
              exact sub_ne_zero.mpr fun h => hne (hμ_inj h).symm
            exact div_mul_cancel₀ _ hden_ne
          · intro j _ hjr
            have hr_mem : r ∈ Finset.univ.erase j :=
              Finset.mem_erase.mpr ⟨hjr.symm, Finset.mem_univ r⟩
            rw [Finset.prod_eq_zero hr_mem (sub_self _), mul_zero]
          · intro hr_not; exact (hr_not (Finset.mem_univ r)).elim
        rw [hsum_r, sub_self]
      have hcard_le : s ≤ Δ.natDegree := by
        calc
          s = (Finset.univ : Finset (Fin s)).card := by simp
          _ = (Finset.univ.image μ).card := (Finset.card_image_of_injective _ hμ_inj).symm
          _ ≤ Δ.roots.toFinset.card := Finset.card_le_card hroots_sub
          _ ≤ Δ.roots.card := Multiset.toFinset_card_le _
          _ ≤ Δ.natDegree := Polynomial.card_roots' Δ
      omega
  -- Step 6: Concatenate `μ` and `ν` into `γ : Fin n → ℝ`, and `√c` and `0` into `u : Fin n → ℝ`.
  let e : Fin s ⊕ Fin d ≃ Fin n := finSumFinEquiv.trans (finCongr hds_eq)
  let γ : Fin n → ℝ := Sum.elim μ ν ∘ e.symm
  let u : Fin n → ℝ := Sum.elim (fun j => Real.sqrt (c j)) (fun _ => 0) ∘ e.symm
  have hprod_γ : ∏ j : Fin n, (Polynomial.X - Polynomial.C (γ j)) = M := by
    rw [← Fintype.prod_equiv e (fun x : Fin s ⊕ Fin d => Polynomial.X - Polynomial.C (Sum.elim μ ν x))
      _ (fun x => by simp [γ]), Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← hMt_prod, ← hD₀_prod, mul_comm, ← hM_eq]
  have hsum_u : ∑ j : Fin n, Polynomial.C (u j ^ 2) *
      ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (γ l)) =
      Q₁ - Polynomial.C m * M := by
    rw [← Fintype.sum_equiv e (fun x : Fin s ⊕ Fin d =>
          Polynomial.C (u (e x) ^ 2) *
            ∏ l ∈ Finset.univ.erase (e x), (Polynomial.X - Polynomial.C (γ l))) _ (fun _ => rfl),
        Fintype.sum_sum_type]
    have hright0 : ∑ y : Fin d,
        Polynomial.C (u (e (Sum.inr y)) ^ 2) *
          ∏ l ∈ Finset.univ.erase (e (Sum.inr y)), (Polynomial.X - Polynomial.C (γ l)) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [u]
    rw [hright0, add_zero]
    have hleft : ∀ x : Fin s,
        Polynomial.C (u (e (Sum.inl x)) ^ 2) *
          ∏ l ∈ Finset.univ.erase (e (Sum.inl x)), (Polynomial.X - Polynomial.C (γ l)) =
        D₀ * (Polynomial.C (c x) *
          ∏ l ∈ Finset.univ.erase x, (Polynomial.X - Polynomial.C (μ l))) := by
      intro x
      have hu2 : u (e (Sum.inl x)) ^ 2 = c x := by
        simp only [u, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        exact Real.sq_sqrt (hc_pos x).le
      rw [hu2]
      have herase : ∏ l ∈ Finset.univ.erase (e (Sum.inl x)), (Polynomial.X - Polynomial.C (γ l)) =
          D₀ * ∏ l ∈ Finset.univ.erase x, (Polynomial.X - Polynomial.C (μ l)) := by
        have h1 : (Polynomial.X - Polynomial.C (μ x)) *
            ∏ l ∈ Finset.univ.erase (e (Sum.inl x)), (Polynomial.X - Polynomial.C (γ l)) =
            (Polynomial.X - Polynomial.C (μ x)) *
              (D₀ * ∏ l ∈ Finset.univ.erase x, (Polynomial.X - Polynomial.C (μ l))) := by
          have hγx : γ (e (Sum.inl x)) = μ x := by simp [γ]
          calc
            (Polynomial.X - Polynomial.C (μ x)) *
                ∏ l ∈ Finset.univ.erase (e (Sum.inl x)), (Polynomial.X - Polynomial.C (γ l))
                = (Polynomial.X - Polynomial.C (γ (e (Sum.inl x)))) *
                    ∏ l ∈ Finset.univ.erase (e (Sum.inl x)), (Polynomial.X - Polynomial.C (γ l)) := by
                    rw [hγx]
            _ = ∏ l : Fin n, (Polynomial.X - Polynomial.C (γ l)) :=
                  Finset.mul_prod_erase Finset.univ
                    (fun l : Fin n => Polynomial.X - Polynomial.C (γ l)) (Finset.mem_univ _)
            _ = D₀ * Mtilde := by rw [hprod_γ, hM_eq]
            _ = D₀ * ((Polynomial.X - Polynomial.C (μ x)) *
                  ∏ l ∈ Finset.univ.erase x, (Polynomial.X - Polynomial.C (μ l))) := by
                  rw [hMt_prod, ← Finset.mul_prod_erase Finset.univ
                    (fun l : Fin s => Polynomial.X - Polynomial.C (μ l)) (Finset.mem_univ x)]
            _ = (Polynomial.X - Polynomial.C (μ x)) *
                  (D₀ * ∏ l ∈ Finset.univ.erase x, (Polynomial.X - Polynomial.C (μ l))) := by ring
        exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (μ x)) h1
      rw [herase]; ring
    rw [Finset.sum_congr rfl fun x _ => hleft x, ← Finset.mul_sum, ← hlagrange]
    rw [hQ₁_eq, hM_eq]; ring
  refine ⟨γ, u, ?_, ?_, ?_⟩
  · rw [charpoly_blockMatrix_eq_arrowhead, hprod_γ, hsum_u]
    dsimp [M, Q₀, Q₁]
    ring
  · have h := schur_charpoly_K0 γ u hm1
    rw [hprod_γ, hsum_u] at h
    have hsimp : Polynomial.C (1 - m) * M - (Q₁ - Polynomial.C m * M) = Polynomial.C (1 - m) * g₀ := by
      dsimp [M, Q₀, Q₁]
      rw [map_sub, map_one]
      ring
    rw [hsimp] at h
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr h1m) h
  · have h := schur_charpoly_K1 γ u hm0
    rw [hprod_γ, hsum_u] at h
    have hsimp : Polynomial.C (-m) * M - (Q₁ - Polynomial.C m * M) = Polynomial.C (-m) * g₁ := by
      dsimp [M, Q₀, Q₁]
      rw [map_neg]
      ring
    rw [hsimp] at h
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (by linarith)) h

end Alishahi2006SrMajorization
