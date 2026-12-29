module

public import DxzUnitaryDecomp63.Kramers
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace DxzUnitaryDecomp63

open Matrix

/-! ### Compactness of `U(6)` and `Sp(3)` -/

/-- The compact symplectic group `Sp(3) = {R ∈ U(6) : R♯ = R}`. -/
def IsSp3 (R : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  R ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧ matSharp R = R

/-- The Lie algebra `u(6) = {A : Aᴴ = -A}` of skew-Hermitian `6 × 6` matrices. -/
def IsSkewHerm (A : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  star A = -A

/-- The Lie algebra `sp(3) = {A : Aᴴ = -A ∧ A♯ = A}`. -/
def IsSp3Alg (A : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  star A = -A ∧ matSharp A = A

theorem isSp3_one : IsSp3 (1 : Matrix (Fin 6) (Fin 6) ℂ) :=
  ⟨one_mem _, matSharp_one⟩

theorem isSp3_mul {A B : Matrix (Fin 6) (Fin 6) ℂ} (hA : IsSp3 A) (hB : IsSp3 B) :
    IsSp3 (A * B) :=
  ⟨Submonoid.mul_mem _ hA.1 hB.1, by rw [matSharp_mul, hA.2, hB.2]⟩

theorem isSp3_star {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : IsSp3 A) :
    IsSp3 (star A) :=
  ⟨Unitary.star_mem hA.1, by rw [← star_matSharp, hA.2]⟩

theorem continuous_matrix_star : Continuous (star : Matrix (Fin 6) (Fin 6) ℂ → Matrix (Fin 6) (Fin 6) ℂ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun M : Matrix (Fin 6) (Fin 6) ℂ => star (M j i))
  exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

theorem continuous_matrix_map_star :
    Continuous (fun M : Matrix (Fin 6) (Fin 6) ℂ => M.map star) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun M : Matrix (Fin 6) (Fin 6) ℂ => star (M i j))
  exact continuous_star.comp ((continuous_apply j).comp (continuous_apply i))

theorem continuous_matSharp : Continuous matSharp := by
  unfold matSharp
  exact (continuous_const.mul continuous_matrix_map_star).mul continuous_const

theorem continuous_matrix_det : Continuous (Matrix.det : Matrix (Fin 6) (Fin 6) ℂ → ℂ) := by
  have h : (Matrix.det : Matrix (Fin 6) (Fin 6) ℂ → ℂ) =
      fun M => ∑ σ : Equiv.Perm (Fin 6), Equiv.Perm.sign σ • ∏ i : Fin 6, M (σ i) i :=
    funext Matrix.det_apply
  rw [h]
  fun_prop

theorem isClosed_unitaryGroup6 :
    IsClosed (Matrix.unitaryGroup (Fin 6) ℂ : Set (Matrix (Fin 6) (Fin 6) ℂ)) := by
  have hEq : (Matrix.unitaryGroup (Fin 6) ℂ : Set (Matrix (Fin 6) (Fin 6) ℂ)) =
      {U | U * star U = 1} := by
    ext U; exact Matrix.mem_unitaryGroup_iff
  rw [hEq]
  exact isClosed_eq (continuous_id.mul continuous_matrix_star) continuous_const

theorem isCompact_unitaryGroup6 :
    IsCompact (Matrix.unitaryGroup (Fin 6) ℂ : Set (Matrix (Fin 6) (Fin 6) ℂ)) := by
  let K : Set (Matrix (Fin 6) (Fin 6) ℂ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : (Matrix.unitaryGroup (Fin 6) ℂ : Set (Matrix (Fin 6) (Fin 6) ℂ)) ⊆ K := by
    intro U hU i _ j _
    change dist (U i j) 0 ≤ 1
    rw [dist_zero_right]
    have hdiag := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) i) i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte] at hdiag
    have hre := congrArg Complex.re hdiag
    have hsum : ∑ k : Fin 6, ‖U i k‖ ^ 2 = 1 := by
      have hterm : ∀ k : Fin 6, (U i k * star (U i k)).re = ‖U i k‖ ^ 2 := fun k => by
        rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      simpa only [Complex.re_sum, hterm, Complex.one_re] using hre
    have hle : ‖U i j‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U i k‖) (Finset.mem_univ j)
    nlinarith [norm_nonneg (U i j)]
  exact hK.of_isClosed_subset isClosed_unitaryGroup6 hsub

theorem isCompact_Sp3 : IsCompact {R : Matrix (Fin 6) (Fin 6) ℂ | IsSp3 R} := by
  have hcl : IsClosed {R : Matrix (Fin 6) (Fin 6) ℂ | IsSp3 R} :=
    isClosed_unitaryGroup6.inter (isClosed_eq continuous_matSharp continuous_id)
  exact isCompact_unitaryGroup6.of_isClosed_subset hcl fun R hR => hR.1

/-! ### Cayley transform on `u(6)` / `U(6)` and `sp(3)` / `Sp(3)` -/

/-- The Cayley transform `C(M) = (1 - M) * (1 + M)⁻¹`. -/
noncomputable def cayley (M : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  (1 - M) * (1 + M)⁻¹

theorem cayley_zero : cayley 0 = 1 := by
  simp [cayley]

theorem det_one_add_ne_zero_of_skewHerm {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : IsSkewHerm A) : (1 + A).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := 1 + A)).mpr hdet
  have hAv : A *ᵥ v = -v := by
    have h1 : v + A *ᵥ v = 0 := by simpa [Matrix.add_mulVec] using hv0
    exact eq_neg_of_add_eq_zero_right h1
  have hdot := dotProduct_star_mulVec_left A v v
  rw [hA, Matrix.neg_mulVec, hAv] at hdot
  have h1 : dotProduct (star (-v)) v = -dotProduct (star v) v := by simp [dotProduct]
  have h2 : dotProduct (star v) (-(-v)) = dotProduct (star v) v := by simp [dotProduct]
  rw [h1, h2] at hdot
  have hzero : dotProduct (star v) v = 0 := by
    have : (2 : ℂ) * dotProduct (star v) v = 0 := by linear_combination -hdot
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  apply hv_ne
  ext i
  have hre : (dotProduct (star v) v).re = 0 := by rw [hzero]; simp
  have hsum : ∑ j : Fin 6, ‖v j‖ ^ 2 = 0 := by
    have hterm : ∀ j : Fin 6, (star (v j) * v j).re = ‖v j‖ ^ 2 := fun j => by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa only [dotProduct, Pi.star_apply, Complex.re_sum, hterm] using hre
  have hi : ‖v i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j‖)).mp hsum i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

theorem det_one_sub_ne_zero_of_skewHerm {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : IsSkewHerm A) : (1 - A).det ≠ 0 := by
  have hneg : IsSkewHerm (-A) := by rw [IsSkewHerm, star_neg, hA]
  simpa [sub_eq_add_neg] using det_one_add_ne_zero_of_skewHerm hneg

private theorem mat_mul_inv {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.det ≠ 0) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)

private theorem mat_inv_mul {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.det ≠ 0) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)

theorem mat_star_inv {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.det ≠ 0) :
    star (M⁻¹) = (star M)⁻¹ := by
  have hdet : (star M).det ≠ 0 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
    exact star_ne_zero.mpr hM
  calc
    star (M⁻¹) = star (M⁻¹) * 1 := (mul_one _).symm
    _ = star (M⁻¹) * (star M * (star M)⁻¹) := by rw [mat_mul_inv hdet]
    _ = (star (M⁻¹) * star M) * (star M)⁻¹ := by rw [Matrix.mul_assoc]
    _ = star (M * M⁻¹) * (star M)⁻¹ := by rw [star_mul]
    _ = (star M)⁻¹ := by rw [mat_mul_inv hM, star_one, one_mul]

theorem matSharp_inv {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.det ≠ 0) :
    matSharp (M⁻¹) = (matSharp M)⁻¹ := by
  have hdet : (matSharp M).det ≠ 0 := by
    rw [det_matSharp]; exact star_ne_zero.mpr hM
  calc
    matSharp (M⁻¹) = 1 * matSharp (M⁻¹) := (one_mul _).symm
    _ = ((matSharp M)⁻¹ * matSharp M) * matSharp (M⁻¹) := by rw [mat_inv_mul hdet]
    _ = (matSharp M)⁻¹ * (matSharp M * matSharp (M⁻¹)) := by rw [Matrix.mul_assoc]
    _ = (matSharp M)⁻¹ * matSharp (M * M⁻¹) := by rw [matSharp_mul]
    _ = (matSharp M)⁻¹ := by rw [mat_mul_inv hM, matSharp_one, mul_one]

theorem cayley_comm {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : (1 + M).det ≠ 0) :
    (1 - M) * (1 + M)⁻¹ = (1 + M)⁻¹ * (1 - M) := by
  have hcomm : (1 + M) * (1 - M) = (1 - M) * (1 + M) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, one_mul, mul_one]
    abel
  calc
    (1 - M) * (1 + M)⁻¹ = 1 * (1 - M) * (1 + M)⁻¹ := by simp
    _ = ((1 + M)⁻¹ * (1 + M)) * (1 - M) * (1 + M)⁻¹ := by rw [mat_inv_mul hM]
    _ = (1 + M)⁻¹ * ((1 + M) * (1 - M)) * (1 + M)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (1 + M)⁻¹ * ((1 - M) * (1 + M)) * (1 + M)⁻¹ := by rw [hcomm]
    _ = (1 + M)⁻¹ * (1 - M) * ((1 + M) * (1 + M)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (1 + M)⁻¹ * (1 - M) := by rw [mat_mul_inv hM, mul_one]

theorem cayley_mem_unitaryGroup_of_skewHerm {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : IsSkewHerm A) : cayley A ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
  have hp := det_one_add_ne_zero_of_skewHerm hA
  have hm := det_one_sub_ne_zero_of_skewHerm hA
  have hstar_add : star (1 + A) = 1 - A := by rw [star_add, star_one, hA, sub_eq_add_neg]
  have hstar_sub : star (1 - A) = 1 + A := by rw [star_sub, star_one, hA, sub_neg_eq_add]
  rw [Matrix.mem_unitaryGroup_iff', cayley, star_mul, mat_star_inv hp, hstar_add, hstar_sub]
  calc
    (1 - A)⁻¹ * (1 + A) * ((1 - A) * (1 + A)⁻¹)
      = (1 - A)⁻¹ * ((1 + A) * ((1 + A)⁻¹ * (1 - A))) := by
        rw [cayley_comm hp, Matrix.mul_assoc]
    _ = (1 - A)⁻¹ * (((1 + A) * (1 + A)⁻¹) * (1 - A)) := by simp only [Matrix.mul_assoc]
    _ = (1 - A)⁻¹ * (1 - A) := by rw [mat_mul_inv hp, one_mul]
    _ = 1 := mat_inv_mul hm

theorem cayley_mem_Sp3_of_sp3Alg {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : IsSp3Alg A) : IsSp3 (cayley A) := by
  refine ⟨cayley_mem_unitaryGroup_of_skewHerm hA.1, ?_⟩
  have hp := det_one_add_ne_zero_of_skewHerm hA.1
  rw [cayley, matSharp_mul, matSharp_sub, matSharp_one, hA.2, matSharp_inv hp,
    matSharp_add, matSharp_one, hA.2]

theorem cayley_mem_skewHerm_of_unitary {W : Matrix (Fin 6) (Fin 6) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hdet : (1 + W).det ≠ 0) :
    IsSkewHerm (cayley W) := by
  have hdet_star : (1 + star W).det ≠ 0 := by
    have : star (1 + W) = 1 + star W := by rw [star_add, star_one]
    rw [← this, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
    exact star_ne_zero.mpr hdet
  have hsum : (1 + star W) * (star (cayley W) + cayley W) * (1 + W) = 0 := by
    have h1 : (1 + star W) * star (cayley W) = 1 - star W := by
      rw [cayley, star_mul, star_sub, star_one, mat_star_inv hdet, star_add, star_one,
        ← Matrix.mul_assoc, mat_mul_inv hdet_star, one_mul]
    have h2 : cayley W * (1 + W) = 1 - W := by
      rw [cayley, Matrix.mul_assoc, mat_inv_mul hdet, mul_one]
    calc
      (1 + star W) * (star (cayley W) + cayley W) * (1 + W)
        = ((1 + star W) * star (cayley W)) * (1 + W) +
            (1 + star W) * (cayley W * (1 + W)) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          abel
      _ = (1 - star W) * (1 + W) + (1 + star W) * (1 - W) := by rw [h1, h2]
      _ = 2 • (1 - star W * W) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            one_mul, mul_one, two_smul]
          abel
      _ = 0 := by rw [Matrix.mem_unitaryGroup_iff'.mp hW, sub_self, smul_zero]
  have hzero : star (cayley W) + cayley W = 0 := by
    calc
      star (cayley W) + cayley W
        = ((1 + star W)⁻¹ * (1 + star W)) * (star (cayley W) + cayley W) *
            ((1 + W) * (1 + W)⁻¹) := by rw [mat_inv_mul hdet_star, mat_mul_inv hdet, one_mul, mul_one]
      _ = (1 + star W)⁻¹ * ((1 + star W) * (star (cayley W) + cayley W) * (1 + W)) *
            (1 + W)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hsum, Matrix.mul_zero, Matrix.zero_mul]
  exact eq_neg_of_add_eq_zero_left hzero

theorem cayley_mem_sp3Alg_of_Sp3 {W : Matrix (Fin 6) (Fin 6) ℂ}
    (hW : IsSp3 W) (hdet : (1 + W).det ≠ 0) : IsSp3Alg (cayley W) := by
  refine ⟨cayley_mem_skewHerm_of_unitary hW.1 hdet, ?_⟩
  rw [cayley, matSharp_mul, matSharp_sub, matSharp_one, hW.2, matSharp_inv hdet,
    matSharp_add, matSharp_one, hW.2]

theorem cayley_cayley {M : Matrix (Fin 6) (Fin 6) ℂ}
    (hdet : (1 + M).det ≠ 0) :
    (1 + cayley M).det ≠ 0 ∧ cayley (cayley M) = M := by
  have h1p : 1 + cayley M = (2 : ℂ) • (1 + M)⁻¹ := by
    calc
      1 + cayley M = (1 + M) * (1 + M)⁻¹ + (1 - M) * (1 + M)⁻¹ := by
        rw [cayley, mat_mul_inv hdet]
      _ = ((1 + M) + (1 - M)) * (1 + M)⁻¹ := by rw [← Matrix.add_mul]
      _ = ((2 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) * (1 + M)⁻¹ := by
        congr 1; ext i j; simp; ring
      _ = (2 : ℂ) • (1 + M)⁻¹ := by rw [Matrix.smul_mul, one_mul]
  have h1m : 1 - cayley M = (2 : ℂ) • (M * (1 + M)⁻¹) := by
    calc
      1 - cayley M = (1 + M) * (1 + M)⁻¹ - (1 - M) * (1 + M)⁻¹ := by
        rw [cayley, mat_mul_inv hdet]
      _ = ((1 + M) - (1 - M)) * (1 + M)⁻¹ := by rw [← Matrix.sub_mul]
      _ = ((2 : ℂ) • M) * (1 + M)⁻¹ := by
        congr 1; ext i j; simp; ring
      _ = (2 : ℂ) • (M * (1 + M)⁻¹) := by rw [Matrix.smul_mul]
  have hdet_inv : (1 + M)⁻¹.det ≠ 0 := by
    intro h0
    have h1 : ((1 + M) * (1 + M)⁻¹).det = 1 := by rw [mat_mul_inv hdet, Matrix.det_one]
    rw [Matrix.det_mul, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hdet_1p : (1 + cayley M).det ≠ 0 := by
    rw [h1p, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero 6 two_ne_zero) hdet_inv
  have hinv_1p : (1 + cayley M)⁻¹ = (2⁻¹ : ℂ) • (1 + M) := by
    have hmul : (1 + cayley M) * ((2⁻¹ : ℂ) • (1 + M)) = 1 := by
      rw [h1p, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul, mat_inv_mul hdet]
    calc
      (1 + cayley M)⁻¹ = (1 + cayley M)⁻¹ * 1 := (mul_one _).symm
      _ = (1 + cayley M)⁻¹ * ((1 + cayley M) * ((2⁻¹ : ℂ) • (1 + M))) := by rw [hmul]
      _ = ((1 + cayley M)⁻¹ * (1 + cayley M)) * ((2⁻¹ : ℂ) • (1 + M)) := by rw [Matrix.mul_assoc]
      _ = (2⁻¹ : ℂ) • (1 + M) := by rw [mat_inv_mul hdet_1p, one_mul]
  refine ⟨hdet_1p, ?_⟩
  rw [cayley, h1m, hinv_1p, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul, Matrix.mul_assoc, mat_inv_mul hdet,
    mul_one]

/-- Finite Cayley atlas covering the compact group `Sp(3)`. -/
theorem exists_finset_Sp3_cayley_cover :
    ∃ S : Finset (Matrix (Fin 6) (Fin 6) ℂ),
      (∀ R₀ ∈ S, IsSp3 R₀) ∧
      ∀ R : Matrix (Fin 6) (Fin 6) ℂ, IsSp3 R →
        ∃ R₀ ∈ S, ∃ A : Matrix (Fin 6) (Fin 6) ℂ, IsSp3Alg A ∧ R = R₀ * cayley A := by
  let Uopen : {R₀ : Matrix (Fin 6) (Fin 6) ℂ // IsSp3 R₀} → Set (Matrix (Fin 6) (Fin 6) ℂ) :=
    fun R₀ => {R | (1 + star R₀.1 * R).det ≠ 0}
  have hU_open : ∀ R₀, IsOpen (Uopen R₀) := fun R₀ => by
    have hcont : Continuous (fun R : Matrix (Fin 6) (Fin 6) ℂ => (1 + star R₀.1 * R).det) := by
      have h : (fun R : Matrix (Fin 6) (Fin 6) ℂ => (1 + star R₀.1 * R).det) =
          fun R => ∑ σ : Equiv.Perm (Fin 6), Equiv.Perm.sign σ •
            ∏ i : Fin 6,
              ((1 : Matrix (Fin 6) (Fin 6) ℂ) (σ i) i + ∑ k : Fin 6, star R₀.1 (σ i) k * R k i) := by
        funext R
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
        simp [Matrix.mul_apply]
      rw [h]
      fun_prop
    exact isClosed_singleton.isOpen_compl.preimage hcont
  have hcover : {R : Matrix (Fin 6) (Fin 6) ℂ | IsSp3 R} ⊆ ⋃ R₀, Uopen R₀ := by
    intro R hR
    refine Set.mem_iUnion.mpr ⟨⟨R, hR⟩, ?_⟩
    change (1 + star R * R).det ≠ 0
    rw [Matrix.mem_unitaryGroup_iff'.mp hR.1]
    have h2 : (1 + 1 : Matrix (Fin 6) (Fin 6) ℂ) = (2 : ℂ) • 1 := by
      ext i j; simp; ring
    rw [h2, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact pow_ne_zero 6 two_ne_zero
  obtain ⟨t, ht⟩ := isCompact_Sp3.elim_finite_subcover Uopen hU_open hcover
  classical
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro R₀ hR₀
    rcases Finset.mem_image.mp hR₀ with ⟨⟨R, hR⟩, _, rfl⟩
    exact hR
  · intro R hR
    have hmem := ht hR
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨⟨R₀, hR₀⟩, hR₀_mem, hdet⟩ := hmem
    let W := star R₀ * R
    have hW_Sp3 : IsSp3 W := isSp3_mul (isSp3_star hR₀) hR
    let A := cayley W
    have hA_alg : IsSp3Alg A := cayley_mem_sp3Alg_of_Sp3 hW_Sp3 hdet
    have hC_A : cayley A = W := (cayley_cayley hdet).2
    refine ⟨R₀, Finset.mem_image.mpr ⟨⟨R₀, hR₀⟩, hR₀_mem, rfl⟩, A, hA_alg, ?_⟩
    rw [hC_A]
    dsimp only [W]
    rw [← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hR₀.1, one_mul]

/-! ### `3 × 3` grid of `2 × 2` blocks and Quaternion algebra `ℍ ↪ M₂(ℂ)` -/

/-- Assemble a `3 × 3` grid of `2 × 2` blocks into a `6 × 6` complex matrix. -/
def blockGrid (B : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    B ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩

@[simp]
theorem blockGrid_apply (B : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (a b : Fin 3) (r s : Fin 2) :
    blockGrid B (blockIdx a r) (blockIdx b s) = B a b r s := by
  have h1 : (blockIdx a r).1 / 2 = a.1 := by simp [blockIdx]; omega
  have h2 : (blockIdx b s).1 / 2 = b.1 := by simp [blockIdx]; omega
  have h3 : (blockIdx a r).1 % 2 = r.1 := by simp [blockIdx]; omega
  have h4 : (blockIdx b s).1 % 2 = s.1 := by simp [blockIdx]; omega
  simp only [blockGrid, Matrix.of_apply]
  congr 1
  · exact Fin.ext h1
  · exact Fin.ext h2
  · exact Fin.ext h3
  · exact Fin.ext h4

theorem star_blockGrid (B : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    star (blockGrid B) = blockGrid (fun a b => star (B b a)) := by
  ext i j
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
  change star (blockGrid B (blockIdx b s) (blockIdx a r)) =
    blockGrid (fun c d => star (B d c)) (blockIdx a r) (blockIdx b s)
  simp [Matrix.star_apply]

theorem blockGrid_mul (A B : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    blockGrid A * blockGrid B = blockGrid (fun a b => ∑ c : Fin 3, A a c * B c b) := by
  ext i j
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
  change (blockGrid A * blockGrid B) (blockIdx a r) (blockIdx b s) =
    blockGrid (fun a' b' => ∑ c : Fin 3, A a' c * B c b') (blockIdx a r) (blockIdx b s)
  rw [Matrix.mul_apply, sum_fin6_blockIdx, blockGrid_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Matrix.mul_apply]

theorem matSharp_blockGrid (B : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    matSharp (blockGrid B) =
      blockGrid (fun a b => -Omega2 * (B a b).map star * Omega2) := by
  have hOm : Omega = blockGrid (fun a b => if a = b then Omega2 else 0) := by
    ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    change blockDiagMat (fun _ => Omega2) (blockIdx a r) (blockIdx b s) =
      blockGrid (fun c d => if c = d then Omega2 else 0) (blockIdx a r) (blockIdx b s)
    simp only [blockDiagMat_apply, blockGrid_apply]
    split_ifs <;> rfl
  have hnegOm : -Omega = blockGrid (fun a b => if a = b then -Omega2 else 0) := by
    rw [hOm]
    ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    change (-blockGrid (fun c d => if c = d then Omega2 else 0)) (blockIdx a r) (blockIdx b s) =
      blockGrid (fun c d => if c = d then -Omega2 else 0) (blockIdx a r) (blockIdx b s)
    simp only [Matrix.neg_apply, blockGrid_apply]
    split_ifs <;> simp
  have hmap : (blockGrid B).map star = blockGrid (fun a b => (B a b).map star) := by
    ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    change star (blockGrid B (blockIdx a r) (blockIdx b s)) =
      blockGrid (fun c d => (B c d).map star) (blockIdx a r) (blockIdx b s)
    simp
  rw [matSharp, hnegOm, hmap, hOm, blockGrid_mul, blockGrid_mul]
  apply congrArg blockGrid; funext a b
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro c _ hc; simp [hc]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Quaternion `2 × 2` matrix `q(z₁, z₂) = [[z₁, -conj(z₂)], [z₂, conj(z₁)]]`. -/
def quatMat (z₁ z₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z₁, -star z₂; z₂, star z₁]

theorem quatMat_sharp (z₁ z₂ : ℂ) :
    -Omega2 * (quatMat z₁ z₂).map star * Omega2 = quatMat z₁ z₂ := by
  ext i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [Omega2, quatMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem quatMat_star (z₁ z₂ : ℂ) :
    star (quatMat z₁ z₂) = quatMat (star z₁) (-z₂) := by
  ext i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [quatMat, Matrix.star_apply]

theorem quatMat_mul (z₁ z₂ w₁ w₂ : ℂ) :
    quatMat z₁ z₂ * quatMat w₁ w₂ =
      quatMat (z₁ * w₁ - star z₂ * w₂) (z₂ * w₁ + star z₁ * w₂) := by
  ext i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem quatMat_mul_star (z₁ z₂ : ℂ) :
    quatMat z₁ z₂ * star (quatMat z₁ z₂) =
      ((‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : z₁ * star z₁ = ((‖z₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  have h2 : z₂ * star z₂ = ((‖z₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  ext i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp only [quatMat, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.ofReal_add,
      star_neg, star_star, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero]
  · linear_combination h1 + h2
  · ring
  · ring
  · linear_combination h1 + h2

theorem star_quatMat_mul (z₁ z₂ : ℂ) :
    star (quatMat z₁ z₂) * quatMat z₁ z₂ =
      ((‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [quatMat_star]
  have h := quatMat_mul_star (star z₁) (-z₂)
  rw [quatMat_star, star_star, neg_neg, norm_star, norm_neg] at h
  exact h

theorem eq_quatMat_of_sharp2 {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : -Omega2 * B.map star * Omega2 = B) :
    B = quatMat (B 0 0) (B 1 0) := by
  have h01 := congrFun (congrFun hB 0) 1
  have h11 := congrFun (congrFun hB 1) 1
  simp only [Omega2, Matrix.mul_apply, Matrix.neg_apply, Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
    neg_zero, zero_mul, zero_add, neg_neg, one_mul, mul_zero, add_zero, mul_neg, mul_one,
    neg_mul] at h01 h11
  ext i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simp [quatMat]
  · simp [quatMat, ← h01]
  · simp [quatMat]
  · simp [quatMat, ← h11]

/-! ### Explicit real parametrizations `sp(3) ≅ ℝ²¹` and `u(6) ≅ ℝ³⁶` -/

/-- Surjective `ℝ`-linear parametrization of `sp(3)` from `ℝ²¹`. -/
def sp3Param (v : Fin 21 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let d0 := quatMat (Complex.I * (v 0 : ℂ)) ((v 1 : ℂ) + Complex.I * (v 2 : ℂ))
  let d1 := quatMat (Complex.I * (v 3 : ℂ)) ((v 4 : ℂ) + Complex.I * (v 5 : ℂ))
  let d2 := quatMat (Complex.I * (v 6 : ℂ)) ((v 7 : ℂ) + Complex.I * (v 8 : ℂ))
  let u01 := quatMat ((v 9 : ℂ) + Complex.I * (v 10 : ℂ)) ((v 11 : ℂ) + Complex.I * (v 12 : ℂ))
  let u02 := quatMat ((v 13 : ℂ) + Complex.I * (v 14 : ℂ)) ((v 15 : ℂ) + Complex.I * (v 16 : ℂ))
  let u12 := quatMat ((v 17 : ℂ) + Complex.I * (v 18 : ℂ)) ((v 19 : ℂ) + Complex.I * (v 20 : ℂ))
  blockGrid
    ![![d0, u01, u02],
      ![-star u01, d1, u12],
      ![-star u02, -star u12, d2]]

private theorem star_su2_block (x y z : ℝ) :
    star (quatMat (Complex.I * (x : ℂ)) ((y : ℂ) + Complex.I * (z : ℂ))) =
      -quatMat (Complex.I * (x : ℂ)) ((y : ℂ) + Complex.I * (z : ℂ)) := by
  ext i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [quatMat, Matrix.star_apply, Complex.conj_I, Complex.conj_ofReal]

private theorem sharp2_neg_star_quat (z₁ z₂ : ℂ) :
    -Omega2 * (-star (quatMat z₁ z₂)).map star * Omega2 = -star (quatMat z₁ z₂) := by
  rw [quatMat_star]
  have h : -quatMat (star z₁) (-z₂) = quatMat (-star z₁) z₂ := by
    ext i j
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [quatMat]
  rw [h, quatMat_sharp]

theorem sp3Param_mem (v : Fin 21 → ℝ) : IsSp3Alg (sp3Param v) := by
  unfold sp3Param IsSp3Alg
  constructor
  · rw [star_blockGrid]
    have hneg : ∀ B : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ,
        -blockGrid B = blockGrid (fun a b => -B a b) := fun B => by
      ext i j
      obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
      obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
      change -(blockGrid B (blockIdx a r) (blockIdx b s)) =
        blockGrid (fun c d => -B c d) (blockIdx a r) (blockIdx b s)
      simp
    rw [hneg]
    apply congrArg blockGrid
    funext a b
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, star_neg, star_star, neg_neg]
    · exact star_su2_block _ _ _
    · exact star_su2_block _ _ _
    · exact star_su2_block _ _ _
  · rw [matSharp_blockGrid]
    apply congrArg blockGrid
    funext a b
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
    · exact quatMat_sharp _ _
    · exact quatMat_sharp _ _
    · exact quatMat_sharp _ _
    · exact sharp2_neg_star_quat _ _
    · exact quatMat_sharp _ _
    · exact quatMat_sharp _ _
    · exact sharp2_neg_star_quat _ _
    · exact sharp2_neg_star_quat _ _
    · exact quatMat_sharp _ _

theorem sp3Param_surj {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : IsSp3Alg A) :
    ∃ v : Fin 21 → ℝ, sp3Param v = A := by
  let B : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun a b => Matrix.of fun r s => A (blockIdx a r) (blockIdx b s)
  have hA_grid : A = blockGrid B := by
    ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    simp [B]
  have hB_skew : ∀ a b, star (B b a) = -B a b := fun a b => by
    have h1 := hA.1
    rw [hA_grid, star_blockGrid] at h1
    ext r s
    have := congrFun (congrFun h1 (blockIdx a r)) (blockIdx b s)
    simpa [Matrix.neg_apply] using this
  have hB_sharp : ∀ a b, -Omega2 * (B a b).map star * Omega2 = B a b := fun a b => by
    have h1 := hA.2
    rw [hA_grid, matSharp_blockGrid] at h1
    ext r s
    have := congrFun (congrFun h1 (blockIdx a r)) (blockIdx b s)
    simpa using this
  have hB_quat : ∀ a b, B a b = quatMat (B a b 0 0) (B a b 1 0) :=
    fun a b => eq_quatMat_of_sharp2 (hB_sharp a b)
  have hB_diag_re : ∀ a, (B a a 0 0).re = 0 := fun a => by
    have h1 := congrFun (congrFun (hB_skew a a) 0) 0
    simp only [Matrix.star_apply, Matrix.neg_apply] at h1
    have hre := congrArg Complex.re h1
    simp only [RCLike.star_def, Complex.conj_re, Complex.neg_re] at hre
    linarith
  have hdiag_eq : ∀ a, B a a = quatMat (Complex.I * ((B a a 0 0).im : ℂ))
      (((B a a 1 0).re : ℂ) + Complex.I * ((B a a 1 0).im : ℂ)) := fun a => by
    conv_lhs => rw [hB_quat a a]
    congr 1
    · apply Complex.ext
      · simp [hB_diag_re a]
      · simp
    · apply Complex.ext <;> simp
  have hoff_eq : ∀ a b, B a b = quatMat (((B a b 0 0).re : ℂ) + Complex.I * ((B a b 0 0).im : ℂ))
      (((B a b 1 0).re : ℂ) + Complex.I * ((B a b 1 0).im : ℂ)) := fun a b => by
    conv_lhs => rw [hB_quat a b]
    congr 1 <;> (apply Complex.ext <;> simp)
  let v : Fin 21 → ℝ := fun k =>
    match k.1 with
    | 0 => (B 0 0 0 0).im | 1 => (B 0 0 1 0).re | 2 => (B 0 0 1 0).im
    | 3 => (B 1 1 0 0).im | 4 => (B 1 1 1 0).re | 5 => (B 1 1 1 0).im
    | 6 => (B 2 2 0 0).im | 7 => (B 2 2 1 0).re | 8 => (B 2 2 1 0).im
    | 9 => (B 0 1 0 0).re | 10 => (B 0 1 0 0).im | 11 => (B 0 1 1 0).re | 12 => (B 0 1 1 0).im
    | 13 => (B 0 2 0 0).re | 14 => (B 0 2 0 0).im | 15 => (B 0 2 1 0).re | 16 => (B 0 2 1 0).im
    | 17 => (B 1 2 0 0).re | 18 => (B 1 2 0 0).im | 19 => (B 1 2 1 0).re | 20 => (B 1 2 1 0).im
    | _ => 0
  refine ⟨v, ?_⟩
  rw [hA_grid]
  unfold sp3Param
  apply congrArg blockGrid
  funext a b
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  · exact (hdiag_eq 0).symm
  · exact (hoff_eq 0 1).symm
  · exact (hoff_eq 0 2).symm
  · change -star (quatMat (((B 0 1 0 0).re : ℂ) + Complex.I * ((B 0 1 0 0).im : ℂ))
        (((B 0 1 1 0).re : ℂ) + Complex.I * ((B 0 1 1 0).im : ℂ))) = B 1 0
    rw [← hoff_eq 0 1, hB_skew 1 0, neg_neg]
  · exact (hdiag_eq 1).symm
  · exact (hoff_eq 1 2).symm
  · change -star (quatMat (((B 0 2 0 0).re : ℂ) + Complex.I * ((B 0 2 0 0).im : ℂ))
        (((B 0 2 1 0).re : ℂ) + Complex.I * ((B 0 2 1 0).im : ℂ))) = B 2 0
    rw [← hoff_eq 0 2, hB_skew 2 0, neg_neg]
  · change -star (quatMat (((B 1 2 0 0).re : ℂ) + Complex.I * ((B 1 2 0 0).im : ℂ))
        (((B 1 2 1 0).re : ℂ) + Complex.I * ((B 1 2 1 0).im : ℂ))) = B 2 1
    rw [← hoff_eq 1 2, hB_skew 2 1, neg_neg]
  · exact (hdiag_eq 2).symm

/-- Real `36`-coordinate chart for `u(6)` via `Fin 6 × Fin 6 ≃ Fin 36`. -/
def u6CoordPair (X : Matrix (Fin 6) (Fin 6) ℂ) (p : Fin 6 × Fin 6) : ℝ :=
  if p.1 < p.2 then (X p.1 p.2).re
  else if p.2 < p.1 then (X p.2 p.1).im
  else (X p.1 p.1).im

def u6FromCoordPair (v : Fin 6 × Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    if i < j then (v (i, j) : ℂ) + (v (j, i) : ℂ) * Complex.I
    else if j < i then (-(v (j, i)) : ℂ) + (v (i, j) : ℂ) * Complex.I
    else (v (i, i) : ℂ) * Complex.I

def u6Coord36 (X : Matrix (Fin 6) (Fin 6) ℂ) : Fin 36 → ℝ :=
  fun k => u6CoordPair X ((finProdFinEquiv (m := 6) (n := 6)).symm k)

def u6FromCoord36 (v : Fin 36 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  u6FromCoordPair (fun p => v (finProdFinEquiv (m := 6) (n := 6) p))

theorem u6FromCoord36_mem (v : Fin 36 → ℝ) : IsSkewHerm (u6FromCoord36 v) := by
  ext i j
  simp only [u6FromCoord36, u6FromCoordPair, Matrix.star_apply, Matrix.neg_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnot : ¬ j < i := not_lt_of_gt hij
    simp only [hij, hnot, ↓reduceIte]
    apply Complex.ext <;> simp
  · simp only [lt_irrefl, ↓reduceIte]
    apply Complex.ext <;> simp
  · have hnot : ¬ i < j := not_lt_of_gt hji
    simp only [hnot, hji, ↓reduceIte]
    apply Complex.ext <;> simp

theorem u6Coord36_fromCoord36 (v : Fin 36 → ℝ) :
    u6Coord36 (u6FromCoord36 v) = v := by
  ext k
  simp only [u6Coord36, u6CoordPair, u6FromCoord36, u6FromCoordPair, Matrix.of_apply]
  rcases h : (finProdFinEquiv (m := 6) (n := 6)).symm k with ⟨i, j⟩
  have hk : finProdFinEquiv (m := 6) (n := 6) (i, j) = k := by
    rw [← h]; exact (finProdFinEquiv (m := 6) (n := 6)).apply_symm_apply k
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hk]
  · simp [hk]
  · have hnot : ¬ i < j := not_lt_of_gt hji
    simp [hnot, hji, hk]

theorem u6FromCoord36_zero : u6FromCoord36 0 = 0 := by
  ext i j
  simp only [u6FromCoord36, u6FromCoordPair, Matrix.of_apply, Pi.zero_apply, Matrix.zero_apply]
  split_ifs <;> (apply Complex.ext <;> simp)

theorem continuous_u6FromCoord36 : Continuous u6FromCoord36 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [u6FromCoord36, u6FromCoordPair, Matrix.of_apply]
  split_ifs <;> fun_prop

/-! ### Explicit `C^∞` charts `Q_chart : ℂ² × ℂ² → Sp(3)` and block transpositions `P_trans` -/

/-- Explicit smooth quaternionic Gram–Schmidt chart `Q(z, w) ∈ Sp(3)` for `ℍP²`. -/
noncomputable def Q_chart (z w : Fin 2 → ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let q₁ := quatMat (z 0) (z 1)
  let q₂ := quatMat (w 0) (w 1)
  let a : ℝ := Real.sqrt (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)
  let b : ℝ := Real.sqrt (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)
  blockGrid
    ![![((a⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
        ((-(a * b)⁻¹ : ℝ) : ℂ) • (q₁ * star q₂),
        ((b⁻¹ : ℝ) : ℂ) • q₁],
      ![(0 : Matrix (Fin 2) (Fin 2) ℂ),
        ((a / b : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
        ((b⁻¹ : ℝ) : ℂ) • q₂],
      ![((-a⁻¹ : ℝ) : ℂ) • star q₁,
        ((-(a * b)⁻¹ : ℝ) : ℂ) • star q₂,
        ((b⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)]]

private theorem sharp2_real_smul {r : ℝ} {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : -Omega2 * B.map star * Omega2 = B) :
    -Omega2 * (((r : ℂ) • B).map star) * Omega2 = (r : ℂ) • B := by
  have hmap : ((r : ℂ) • B).map star = (r : ℂ) • B.map star := by
    ext i j; simp [Complex.conj_ofReal]
  rw [hmap, Matrix.mul_smul, Matrix.smul_mul, hB]

private theorem sharp2_mul {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : -Omega2 * A.map star * Omega2 = A) (hB : -Omega2 * B.map star * Omega2 = B) :
    -Omega2 * (A * B).map star * Omega2 = A * B := by
  have hOm_neg : Omega2 * (-Omega2) = 1 := by rw [Matrix.mul_neg, Omega2_mul_self, neg_neg]
  calc
    -Omega2 * (A * B).map star * Omega2
      = -Omega2 * (A.map star * B.map star) * Omega2 := by rw [map_star_mul]
    _ = -Omega2 * A.map star * (Omega2 * (-Omega2)) * B.map star * Omega2 := by
        rw [hOm_neg]; simp [Matrix.mul_assoc]
    _ = (-Omega2 * A.map star * Omega2) * (-Omega2 * B.map star * Omega2) := by
        simp [Matrix.mul_assoc]
    _ = A * B := by rw [hA, hB]

theorem Q_chart_mem_Sp3 (z w : Fin 2 → ℂ) : IsSp3 (Q_chart z w) := by
  let q₁ := quatMat (z 0) (z 1)
  let q₂ := quatMat (w 0) (w 1)
  let nz : ℝ := ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2
  let nw : ℝ := ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2
  let a : ℝ := Real.sqrt (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)
  let b : ℝ := Real.sqrt (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos)
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb_pos)
  have ha_sq : (a : ℂ) ^ 2 = 1 + (nz : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast [nz]; ring
  have hb_sq : (b : ℂ) ^ 2 = 1 + (nz : ℂ) + (nw : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast [nz, nw]; ring
  have hq1_r : q₁ * star q₁ = (nz : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := quatMat_mul_star (z 0) (z 1)
  have hq1_l : star q₁ * q₁ = (nz : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := star_quatMat_mul (z 0) (z 1)
  have hq2_r : q₂ * star q₂ = (nw : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := quatMat_mul_star (w 0) (w 1)
  have hq2_l : star q₂ * q₂ = (nw : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := star_quatMat_mul (w 0) (w 1)
  have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
    rw [RCLike.star_def, Complex.conj_ofReal]
  constructor
  · -- Prove `star (Q_chart z w) * Q_chart z w = 1` via `blockGrid_mul`
    rw [Matrix.mem_unitaryGroup_iff']
    change star (Q_chart z w) * Q_chart z w = 1
    have h1grid : (1 : Matrix (Fin 6) (Fin 6) ℂ) = blockGrid (fun c d => if c = d then 1 else 0) := by
      ext i j
      obtain ⟨⟨c, r⟩, rfl⟩ := blockIdx_bijective'.2 i
      obtain ⟨⟨d, s⟩, rfl⟩ := blockIdx_bijective'.2 j
      change (1 : Matrix (Fin 6) (Fin 6) ℂ) (blockIdx c r) (blockIdx d s) =
        blockGrid (fun c' d' => if c' = d' then 1 else 0) (blockIdx c r) (blockIdx d s)
      rw [blockGrid_apply, Matrix.one_apply]
      simp only [blockIdx_eq_iff']
      by_cases hcd : c = d
      · subst hcd; simp [Matrix.one_apply]
      · simp [hcd]
    unfold Q_chart
    rw [star_blockGrid, blockGrid_mul, h1grid]
    apply congrArg blockGrid
    funext c d
    have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
    have hd : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> simp
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
    all_goals simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, star_smul, star_one, star_zero,
      star_mul, star_star, hstar_real, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      one_mul, mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, smul_zero, ↓reduceIte,
      (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
      (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
      (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)]
    · -- (0, 0)
      change (((a⁻¹ : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (((-a⁻¹ : ℝ) : ℂ) * ((-a⁻¹ : ℝ) : ℂ)) • (q₁ * star q₁) = 1
      rw [hq1_r, smul_smul, ← add_smul]
      have hcoef : ((a⁻¹ : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ) +
          (((-a⁻¹ : ℝ) : ℂ) * ((-a⁻¹ : ℝ) : ℂ)) * (nz : ℂ) = 1 := by
        push_cast; field_simp [ha_ne]; linear_combination -ha_sq
      rw [hcoef, one_smul]
    · -- (0, 1)
      change (((-(a * b)⁻¹ : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ)) • (q₁ * star q₂) +
          (((-(a * b)⁻¹ : ℝ) : ℂ) * ((-a⁻¹ : ℝ) : ℂ)) • (q₁ * star q₂) = 0
      rw [← add_smul]
      have hcoef : ((-(a * b)⁻¹ : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ) +
          ((-(a * b)⁻¹ : ℝ) : ℂ) * ((-a⁻¹ : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [hcoef, zero_smul]
    · -- (0, 2)
      change (((b⁻¹ : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ)) • q₁ +
          (((b⁻¹ : ℝ) : ℂ) * ((-a⁻¹ : ℝ) : ℂ)) • q₁ = 0
      rw [← add_smul]
      have hcoef : ((b⁻¹ : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ) +
          ((b⁻¹ : ℝ) : ℂ) * ((-a⁻¹ : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [hcoef, zero_smul]
    · -- (1, 0)
      change (((a⁻¹ : ℝ) : ℂ) * ((-(a * b)⁻¹ : ℝ) : ℂ)) • (q₂ * star q₁) +
          (((-a⁻¹ : ℝ) : ℂ) * ((-(a * b)⁻¹ : ℝ) : ℂ)) • (q₂ * star q₁) = 0
      rw [← add_smul]
      have hcoef : ((a⁻¹ : ℝ) : ℂ) * ((-(a * b)⁻¹ : ℝ) : ℂ) +
          ((-a⁻¹ : ℝ) : ℂ) * ((-(a * b)⁻¹ : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [hcoef, zero_smul]
    · -- (1, 1)
      change (((-(a * b)⁻¹ : ℝ) : ℂ) * ((-(a * b)⁻¹ : ℝ) : ℂ)) • ((q₂ * star q₁) * (q₁ * star q₂)) +
          (((a / b : ℝ) : ℂ) * ((a / b : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (((-(a * b)⁻¹ : ℝ) : ℂ) * ((-(a * b)⁻¹ : ℝ) : ℂ)) • (q₂ * star q₂) = 1
      have hqq : (q₂ * star q₁) * (q₁ * star q₂) = ((nz : ℂ) * (nw : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        calc
          (q₂ * star q₁) * (q₁ * star q₂) = q₂ * (star q₁ * q₁) * star q₂ := by simp only [Matrix.mul_assoc]
          _ = (nz : ℂ) • (q₂ * star q₂) := by rw [hq1_l, Matrix.mul_smul, Matrix.smul_mul, mul_one]
          _ = ((nz : ℂ) * (nw : ℂ)) • 1 := by rw [hq2_r, smul_smul]
      rw [hqq, hq2_r, smul_smul, smul_smul, ← add_smul, ← add_smul]
      have hcoef : (((-(a * b)⁻¹ : ℝ) : ℂ) * ((-(a * b)⁻¹ : ℝ) : ℂ)) * ((nz : ℂ) * (nw : ℂ)) +
          ((a / b : ℝ) : ℂ) * ((a / b : ℝ) : ℂ) +
          (((-(a * b)⁻¹ : ℝ) : ℂ) * ((-(a * b)⁻¹ : ℝ) : ℂ)) * (nw : ℂ) = 1 := by
        push_cast; field_simp [ha_ne, hb_ne]
        have h1 : (a : ℂ) ^ 2 * (b : ℂ) ^ 2 = (a : ℂ) ^ 4 + (a : ℂ) ^ 2 * (nw : ℂ) := by
          linear_combination (a : ℂ) ^ 2 * (hb_sq - ha_sq)
        have h2 : (nz : ℂ) * (nw : ℂ) + (nw : ℂ) = (a : ℂ) ^ 2 * (nw : ℂ) := by
          linear_combination -(nw : ℂ) * ha_sq
        linear_combination h2 - h1
      rw [hcoef, one_smul]
    · -- (1, 2)
      change (((b⁻¹ : ℝ) : ℂ) * ((-(a * b)⁻¹ : ℝ) : ℂ)) • ((q₂ * star q₁) * q₁) +
          (((b⁻¹ : ℝ) : ℂ) * ((a / b : ℝ) : ℂ)) • q₂ +
          (((b⁻¹ : ℝ) : ℂ) * ((-(a * b)⁻¹ : ℝ) : ℂ)) • q₂ = 0
      have hqq : (q₂ * star q₁) * q₁ = (nz : ℂ) • q₂ := by
        rw [Matrix.mul_assoc, hq1_l, Matrix.mul_smul, mul_one]
      rw [hqq, smul_smul, ← add_smul, ← add_smul]
      have hcoef : (((b⁻¹ : ℝ) : ℂ) * ((-(a * b)⁻¹ : ℝ) : ℂ)) * (nz : ℂ) +
          ((b⁻¹ : ℝ) : ℂ) * ((a / b : ℝ) : ℂ) +
          ((b⁻¹ : ℝ) : ℂ) * ((-(a * b)⁻¹ : ℝ) : ℂ) = 0 := by
        push_cast; field_simp [ha_ne, hb_ne]; linear_combination ha_sq
      rw [hcoef, zero_smul]
    · -- (2, 0)
      change (((a⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ)) • star q₁ +
          (((-a⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ)) • star q₁ = 0
      rw [← add_smul]
      have hcoef : ((a⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) +
          ((-a⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [hcoef, zero_smul]
    · -- (2, 1)
      change (((-(a * b)⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ)) • (star q₁ * (q₁ * star q₂)) +
          (((a / b : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ)) • star q₂ +
          (((-(a * b)⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ)) • star q₂ = 0
      have hqq : star q₁ * (q₁ * star q₂) = (nz : ℂ) • star q₂ := by
        rw [← Matrix.mul_assoc, hq1_l, Matrix.smul_mul, one_mul]
      rw [hqq, smul_smul, ← add_smul, ← add_smul]
      have hcoef : (((-(a * b)⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ)) * (nz : ℂ) +
          ((a / b : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) +
          ((-(a * b)⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) = 0 := by
        push_cast; field_simp [ha_ne, hb_ne]; linear_combination ha_sq
      rw [hcoef, zero_smul]
    · -- (2, 2)
      change (((b⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ)) • (star q₁ * q₁) +
          (((b⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ)) • (star q₂ * q₂) +
          (((b⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
      rw [hq1_l, hq2_l, smul_smul, smul_smul, ← add_smul, ← add_smul]
      have hcoef : (((b⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ)) * (nz : ℂ) +
          (((b⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ)) * (nw : ℂ) +
          ((b⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) = 1 := by
        push_cast; field_simp [hb_ne]; linear_combination -hb_sq
      rw [hcoef, one_smul]
  · -- Prove `matSharp (Q_chart z w) = Q_chart z w`
    unfold Q_chart
    rw [matSharp_blockGrid]
    apply congrArg blockGrid; funext c d
    have h1 : -Omega2 * (1 : Matrix (Fin 2) (Fin 2) ℂ).map star * Omega2 = 1 := by
      have hm : (1 : Matrix (Fin 2) (Fin 2) ℂ).map star = 1 := by
        ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
      rw [hm, mul_one, Matrix.neg_mul, Omega2_mul_self, neg_neg]
    have h0 : -Omega2 * (0 : Matrix (Fin 2) (Fin 2) ℂ).map star * Omega2 = 0 := by
      have hm : (0 : Matrix (Fin 2) (Fin 2) ℂ).map star = 0 := by ext i j; simp
      rw [hm, Matrix.mul_zero, Matrix.zero_mul]
    have hq1s : -Omega2 * (star q₁).map star * Omega2 = star q₁ := by
      rw [quatMat_star, quatMat_sharp]
    have hq2s : -Omega2 * (star q₂).map star * Omega2 = star q₂ := by
      rw [quatMat_star, quatMat_sharp]
    have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
    have hd : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> simp
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
    · exact sharp2_real_smul h1
    · exact sharp2_real_smul (sharp2_mul (quatMat_sharp _ _) hq2s)
    · exact sharp2_real_smul (quatMat_sharp _ _)
    · exact h0
    · exact sharp2_real_smul h1
    · exact sharp2_real_smul (quatMat_sharp _ _)
    · exact sharp2_real_smul hq1s
    · exact sharp2_real_smul hq2s
    · exact sharp2_real_smul h1

/-- Symmetric `2 × 2`-block transposition swapping block `j` with block `2` (for `j = 2`, `I₆`). -/
def P_trans (j : Fin 3) : Matrix (Fin 6) (Fin 6) ℂ :=
  blockGrid fun a b => if Equiv.swap j 2 a = b then 1 else 0

theorem star_P_trans (j : Fin 3) : star (P_trans j) = P_trans j := by
  unfold P_trans
  rw [star_blockGrid]
  apply congrArg blockGrid; funext a b
  have hiff : (Equiv.swap j 2 b = a) ↔ (Equiv.swap j 2 a = b) := by
    constructor
    · intro h; rw [← h, Equiv.swap_apply_self]
    · intro h; rw [← h, Equiv.swap_apply_self]
  by_cases h : Equiv.swap j 2 a = b
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

theorem P_trans_mul_self (j : Fin 3) : P_trans j * P_trans j = 1 := by
  unfold P_trans
  rw [blockGrid_mul]
  ext i k
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 k
  change blockGrid _ (blockIdx a r) (blockIdx b s) =
    (1 : Matrix (Fin 6) (Fin 6) ℂ) (blockIdx a r) (blockIdx b s)
  rw [blockGrid_apply, Matrix.one_apply, Finset.sum_eq_single (Equiv.swap j 2 a)]
  · simp only [blockIdx_eq_iff', ↓reduceIte, Equiv.swap_apply_self, one_mul]
    by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply]
    · simp [hab]
  · intro c _ hc; simp [Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem P_trans_mem_Sp3 (j : Fin 3) : IsSp3 (P_trans j) := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, star_P_trans, P_trans_mul_self]
  · unfold P_trans
    rw [matSharp_blockGrid]
    apply congrArg blockGrid; funext a b
    split_ifs
    · have hm : (1 : Matrix (Fin 2) (Fin 2) ℂ).map star = 1 := by
        ext i k; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
      rw [hm, mul_one, Matrix.neg_mul, Omega2_mul_self, neg_neg]
    · have hm : (0 : Matrix (Fin 2) (Fin 2) ℂ).map star = 0 := by ext i k; simp
      rw [hm, Matrix.mul_zero, Matrix.zero_mul]

end DxzUnitaryDecomp63
