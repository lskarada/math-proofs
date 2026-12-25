module

public import Lyons1406DppMixture.Defs
public import Lyons1406DppMixture.Determinant
public import Lyons1406DppMixture.Hurwitz
public import Lyons1406DppMixture.Kolmogorov
public import Lyons1406DppMixture.Part1Counterexample
public import Lyons1406DppMixture.Proof
public import Lyons1406DppMixture.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Countable Resolution of Lyons ICM 2014 §2.5 (Part 1 & Part 2)

Implements:
1. **Projection kernels on `ℓ²(E)`:** `projSubspace`, `projKernel`, `hasSum_projKernel`,
   `projKernel_eq_tsum`, `projKernel_posSemidef_and_le_one`, `norm_projKernel_le_one`.
2. **Step 1 (Finite-window dilation):** For finite `F ⊆ E`, `J ⊆ ι`, and Strongly Rayleigh `pI` on
   `2^J`, dilates `V = (v_k(e))_{e ∈ F, k ∈ J}` to an isometry `U_tilde : (F ⊕ J) × J`, applies
   `lyons_1406_sr_mixture_strongly_rayleigh_impl`, and specializes auxiliary coordinates to `1` via
   `genPolyStable_specCoeff` to prove the truncated mixture on `F` is Strongly Rayleigh.
3. **Step 2 (Uniform convergence & Bochner integral):** Exhausts countable `ι` by monotone finite
   `J N`, proves uniform entrywise tail decay via `hasSum_projKernel`, uniform convergence of
   `massOfMat S` via compactness of the closed unit polydisc in `F → F → ℂ`, measurability,
   integrability, and `μ_trunc N S → ∫ ω, (pH ω cyl_{F,S}).toReal ∂ν`.
4. **Step 3 (Hurwitz closure & Kolmogorov extension):** Applies `isStronglyRayleigh_of_tendsto`,
   `exists_projectiveLimit_of_marginals`, `branden_rayleigh_of_genPolyStable`, and
   `neg_corr_of_stronglyRayleigh` to prove `lyons_1406_sr_mixture_countable_strongly_rayleigh_impl`
   and `lyons_1406_dpp_mixture_countable_strongly_rayleigh_impl`.
5. **Part 1 `ℕ` lift (`lyons_1406_dpp_mixture_countable_not_determinantal_impl`):** Pads `(U_ce, D_ce)`
   with `I` and `0` on `k ≥ 4`, builds a `HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2)`, and lifts
   `not_isDetProb_ce_mixture` to refute every `Q : ℕ → ℕ → ℂ`.
-/

@[expose] public section

open Filter Topology Matrix MvPolynomial MeasureTheory
open scoped ComplexOrder ENNReal

namespace Lyons1406DppMixture

/-! ### Section 1: Projection Subspace & Kernel on `ℓ²(E)` -/

/-- Closed linear span `H_ω = cl(span {v_k : ω k = true})` inside `ℓ²(E)`. -/
noncomputable abbrev projSubspace {E ι : Type*}
    (v : ι → lp (fun _ : E => ℂ) 2) (ω : ι → Bool) :
    Submodule ℂ (lp (fun _ : E => ℂ) 2) :=
  (Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure

/-- Matrix entry `⟨δ_e, P_{H_ω} δ_f⟩` of the orthogonal projection onto `H_ω`. -/
noncomputable abbrev projKernel {E ι : Type*} [DecidableEq E]
    (v : ι → lp (fun _ : E => ℂ) 2) (ω : ι → Bool) (e f : E) : ℂ :=
  inner ℂ (lp.single 2 e (1 : ℂ)) ((projSubspace v ω).starProjection (lp.single 2 f (1 : ℂ)))

lemma hasSum_projKernel {E ι : Type*} [DecidableEq E] [DecidableEq ι]
    (v : ι → lp (fun _ : E => ℂ) 2) (hv : Orthonormal ℂ v)
    (ω : ι → Bool) (e f : E) :
    HasSum (fun k : ι => if ω k then (v k : E → ℂ) e * star ((v k : E → ℂ) f) else 0)
      (projKernel v ω e f) := by
  let H : Submodule ℂ (lp (fun _ : E => ℂ) 2) :=
    (Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure
  let idx := {k : ι // ω k = true}
  let u : idx → H := fun k => ⟨v k.1, subset_closure (Submodule.subset_span ⟨k.1, k.2, rfl⟩)⟩
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    have := orthonormal_iff_ite.mp hv i.1 j.1
    change inner ℂ (v i.1) (v j.1) = if i = j then 1 else 0
    rw [this]
    simp [Subtype.val_injective.eq_iff]
  have hu_top : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hmaps : Submodule.map H.subtype (Submodule.span ℂ (Set.range u)) =
        Submodule.span ℂ {y | ∃ k, ω k = true ∧ y = v k} := by
      rw [Submodule.map_span]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq, Submodule.coe_subtype]
      constructor
      · rintro ⟨_, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
        exact ⟨k, hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨u ⟨k, hk⟩, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
    change (⟨x, hx⟩ : H) ∈ closure (Submodule.span ℂ (Set.range u) : Set H)
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have himg : Subtype.val '' (Submodule.span ℂ (Set.range u) : Set H) =
        (Submodule.span ℂ {y | ∃ k, ω k = true ∧ y = v k} : Set (lp (fun _ : E => ℂ) 2)) := by
      rw [← hmaps]; rfl
    change x ∈ closure (Subtype.val '' (Submodule.span ℂ (Set.range u) : Set H))
    rw [himg]
    exact hx
  let b : HilbertBasis idx ℂ H := HilbertBasis.mk hu_orth hu_top.ge
  have hproj := b.hasSum_orthogonalProjectionOnto (lp.single 2 f (1 : ℂ))
  have hproj_amb : HasSum (fun k : idx =>
      inner ℂ (b k : lp (fun _ : E => ℂ) 2) (lp.single 2 f (1 : ℂ)) • (b k : lp (fun _ : E => ℂ) 2))
      (H.starProjection (lp.single 2 f (1 : ℂ))) := by
    simpa [Submodule.coe_orthogonalProjectionOnto_apply] using hproj.mapL H.subtypeL
  have hmap := hproj_amb.mapL (innerSL ℂ (lp.single 2 e (1 : ℂ)))
  have hcoe : ∀ k : idx, (b k : lp (fun _ : E => ℂ) 2) = v k.1 := by
    intro k; simp [b, u]
  have hterm : (fun k : idx =>
      innerSL ℂ (lp.single 2 e (1 : ℂ))
        (inner ℂ (b k : lp (fun _ : E => ℂ) 2) (lp.single 2 f (1 : ℂ)) •
          (b k : lp (fun _ : E => ℂ) 2))) =
      fun k : idx => (v k.1 : E → ℂ) e * star ((v k.1 : E → ℂ) f) := by
    ext k
    simp only [innerSL_apply_apply, hcoe, inner_smul_right, lp.inner_single_left, lp.inner_single_right,
      RCLike.inner_apply, map_one, one_mul, Complex.star_def, mul_comm]
  rw [hterm] at hmap
  have hsub : HasSum (fun k : idx =>
      (fun j : ι => if ω j then (v j : E → ℂ) e * star ((v j : E → ℂ) f) else 0) k.1)
      (projKernel v ω e f) := by
    refine hmap.congr_fun fun k => ?_
    simp [k.2]
  exact (hasSum_subtype_iff_of_support_subset (s := {k : ι | ω k = true}) (fun k hk => by
    simp only [Function.mem_support, ne_eq] at hk
    by_contra hnot
    have hfalse : ω k ≠ true := hnot
    exact hk (by simp [hfalse]))).mp hsub

lemma projKernel_eq_tsum {E ι : Type*} [DecidableEq E] [DecidableEq ι]
    (v : ι → lp (fun _ : E => ℂ) 2) (hv : Orthonormal ℂ v)
    (ω : ι → Bool) (e f : E) :
    projKernel v ω e f =
      ∑' k : ι, if ω k then (v k : E → ℂ) e * star ((v k : E → ℂ) f) else 0 :=
  (hasSum_projKernel v hv ω e f).tsum_eq.symm

lemma summable_norm_sq_coord {E ι : Type*} [DecidableEq E] [DecidableEq ι]
    (v : ι → lp (fun _ : E => ℂ) 2) (hv : Orthonormal ℂ v) (e : E) :
    Summable fun k : ι => ‖(v k : E → ℂ) e‖ ^ 2 := by
  have hs : Summable fun k : ι => (v k : E → ℂ) e * star ((v k : E → ℂ) e) := by
    simpa using (hasSum_projKernel v hv (fun _ => true) e e).summable
  have hre := (Complex.reCLM.hasSum hs.hasSum).summable
  refine hre.congr fun k => ?_
  change (((v k : E → ℂ) e) * star ((v k : E → ℂ) e)).re = ‖(v k : E → ℂ) e‖ ^ 2
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma summable_norm_prod_coord {E ι : Type*} [DecidableEq E] [DecidableEq ι]
    (v : ι → lp (fun _ : E => ℂ) 2) (hv : Orthonormal ℂ v) (e f : E) :
    Summable fun k : ι => ‖(v k : E → ℂ) e * star ((v k : E → ℂ) f)‖ := by
  have hsum := ((summable_norm_sq_coord v hv e).add (summable_norm_sq_coord v hv f)).mul_left (1 / 2 : ℝ)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum
  simp only [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖(v k : E → ℂ) e‖ - ‖(v k : E → ℂ) f‖)]

lemma norm_projKernel_le_one {E ι : Type*} [DecidableEq E]
    (v : ι → lp (fun _ : E => ℂ) 2) (ω : ι → Bool) (e f : E) :
    ‖projKernel v ω e f‖ ≤ 1 := by
  have h1 : ‖(lp.single 2 e (1 : ℂ) : lp (fun _ : E => ℂ) 2)‖ = 1 := by simp [lp.norm_single]
  have h2 : ‖(lp.single 2 f (1 : ℂ) : lp (fun _ : E => ℂ) 2)‖ = 1 := by simp [lp.norm_single]
  calc ‖projKernel v ω e f‖
      ≤ ‖(lp.single 2 e (1 : ℂ) : lp (fun _ : E => ℂ) 2)‖ *
          ‖(projSubspace v ω).starProjection (lp.single 2 f (1 : ℂ))‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖(lp.single 2 e (1 : ℂ) : lp (fun _ : E => ℂ) 2)‖ *
          ‖(lp.single 2 f (1 : ℂ) : lp (fun _ : E => ℂ) 2)‖ := by
        gcongr
        exact Submodule.norm_starProjection_apply_le _ _
    _ = 1 := by rw [h1, h2, mul_one]

/-- Every finite principal submatrix of `projKernel v ω` is a Hermitian positive contraction
`0 ≤ K|_F ≤ I`. -/
lemma projKernel_posSemidef_and_le_one {E ι : Type*} [DecidableEq E]
    (v : ι → lp (fun _ : E => ℂ) 2) (ω : ι → Bool) (F : Finset E) :
    (Matrix.of fun i j : F => projKernel v ω i j).PosSemidef ∧
    (1 - Matrix.of fun i j : F => projKernel v ω i j).PosSemidef := by
  let K : Matrix F F ℂ := Matrix.of fun i j : F => projKernel v ω i j
  have hK_herm : K.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, K, Matrix.of_apply, projKernel]
    rw [Complex.star_def, inner_conj_symm, Submodule.inner_starProjection_left_eq_right]
  have hquad : ∀ x : F → ℂ,
      let u : lp (fun _ : E => ℂ) 2 := ∑ i : F, x i • lp.single 2 (i : E) (1 : ℂ)
      star x ⬝ᵥ (K *ᵥ x) =
        inner ℂ ((projSubspace v ω).starProjection u) ((projSubspace v ω).starProjection u) ∧
      star x ⬝ᵥ ((1 - K) *ᵥ x) =
        inner ℂ (u - (projSubspace v ω).starProjection u)
          (u - (projSubspace v ω).starProjection u) := by
    intro x u
    have hKu : star x ⬝ᵥ (K *ᵥ x) = inner ℂ u ((projSubspace v ω).starProjection u) := by
      simp only [u, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        dotProduct, Matrix.mulVec, Pi.star_apply, K, Matrix.of_apply, projKernel, Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.star_def]
      ring
    have huu : star x ⬝ᵥ x = inner ℂ u u := by
      simp only [u, sum_inner, inner_sum, inner_smul_left, inner_smul_right, dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hji
        have hne : (j : E) ≠ (i : E) := fun h => hji (Subtype.ext h)
        simp [lp.inner_single_left, lp.single_apply, hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hidem : (projSubspace v ω).starProjection ((projSubspace v ω).starProjection u) =
        (projSubspace v ω).starProjection u :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ u)
    have hP_eq : inner ℂ u ((projSubspace v ω).starProjection u) =
        inner ℂ ((projSubspace v ω).starProjection u) ((projSubspace v ω).starProjection u) := by
      rw [Submodule.inner_starProjection_left_eq_right, hidem]
    have h1K : star x ⬝ᵥ ((1 - K) *ᵥ x) =
        inner ℂ (u - (projSubspace v ω).starProjection u)
          (u - (projSubspace v ω).starProjection u) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, huu, hKu, hP_eq]
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      have hsub2 : inner ℂ ((projSubspace v ω).starProjection u) u =
          inner ℂ ((projSubspace v ω).starProjection u) ((projSubspace v ω).starProjection u) := by
        rw [Submodule.inner_starProjection_left_eq_right]
        exact hP_eq
      rw [hP_eq, hsub2]
      ring
    exact ⟨hKu.trans hP_eq, h1K⟩
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hK_herm, fun x => ?_⟩
    rw [(hquad x).1, inner_self_eq_norm_sq_to_K]
    simp [Complex.coe_algebraMap]
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub hK_herm, fun x => ?_⟩
    rw [(hquad x).2, inner_self_eq_norm_sq_to_K]
    simp [Complex.coe_algebraMap]

/-! ### Section 2: Step 1 — Finite-Window Dilation and Specialization -/

/-- Truncated finite-window kernel matrix on `F` built from `{v_k : k ∈ K}` (`K ⊆ J`). -/
noncomputable def truncKernel {E ι : Type*}
    (v : ι → lp (fun _ : E => ℂ) 2) (F : Finset E) (J : Finset ι) (K : Finset J) :
    Matrix F F ℂ :=
  Matrix.of fun e f : F => ∑ k ∈ K, (v k.1 : E → ℂ) e.1 * star ((v k.1 : E → ℂ) f.1)

/-- Continuous real-valued elementary cylinder probability map `A ↦ Re(det(mixCols A (1 - A) S))`. -/
noncomputable def massOfMat {F : Type*} [Fintype F] [DecidableEq F]
    (S : Finset F) (A : Matrix F F ℂ) : ℝ :=
  ((mixCols A (1 - A) S).det).re

lemma continuous_massOfMat {F : Type*} [Fintype F] [DecidableEq F] (S : Finset F) :
    Continuous (fun A : F → F → ℂ => massOfMat S (Matrix.of A)) := by
  have hmix : Continuous (fun A : F → F → ℂ => mixCols (Matrix.of A) (1 - Matrix.of A) S) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous fun A : F → F → ℂ =>
      if j ∈ S then A i j else ((1 : Matrix F F ℂ) i j - A i j)
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      exact (continuous_apply j).comp (continuous_apply i)
    · simp only [hj, ↓reduceIte]
      exact continuous_const.sub ((continuous_apply j).comp (continuous_apply i))
  exact Complex.continuous_re.comp hmix.matrix_det

/-- Specializing all auxiliary coordinates `Sum.inr j` (`j ∈ A`) to `1 : ℝ` preserves `GenPolyStable`. -/
private lemma exists_spec_inr_one {F J : Type*} [Fintype F] [DecidableEq F]
    [Fintype J] [DecidableEq J]
    (A : Finset J) {c : Finset (F ⊕ J) → ℝ} (hst : GenPolyStable c) :
    ∃ cA : Finset (F ⊕ J) → ℝ,
      GenPolyStable cA ∧
      ∀ T : Finset (F ⊕ J),
        cA T = if (∀ j ∈ A, Sum.inr j ∉ T) then
          ∑ B ∈ A.powerset, c (T ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩) else 0 := by
  induction A using Finset.induction_on with
  | empty =>
      refine ⟨c, hst, fun T => ?_⟩
      simp
  | @insert a A ha ih =>
      rcases ih with ⟨cA, hstA, hvalA⟩
      refine ⟨specCoeff (Sum.inr a) 1 cA, genPolyStable_specCoeff (Sum.inr a) 1 hstA, fun T => ?_⟩
      by_cases haT : Sum.inr a ∈ T
      · have hnot : ¬ ∀ j ∈ insert a A, Sum.inr j ∉ T := fun h => h a (Finset.mem_insert_self a A) haT
        simp only [specCoeff, haT, hnot, ↓reduceIte]
      · simp only [specCoeff, haT, ↓reduceIte, one_mul]
        by_cases hAT : ∀ j ∈ A, Sum.inr j ∉ T
        · have hall : ∀ j ∈ insert a A, Sum.inr j ∉ T := by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hjA
            · exact haT
            · exact hAT j hjA
          have hAT_ins : ∀ j ∈ A, Sum.inr j ∉ insert (Sum.inr a) T := by
            intro j hj hmem
            rcases Finset.mem_insert.mp hmem with hEq | hT
            · exact ha (Sum.inr.inj hEq ▸ hj)
            · exact hAT j hj hT
          rw [hvalA T, hvalA (insert (Sum.inr a) T)]
          simp only [eq_true hall, eq_true hAT, eq_true hAT_ins, ↓reduceIte]
          rw [Finset.powerset_insert, Finset.sum_union]
          · congr 1
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun B _ => ?_
              congr 1
              ext x
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_map,
                Function.Embedding.coeFn_mk]
              constructor
              · rintro ((rfl | hx) | ⟨b, hb, rfl⟩)
                · exact Or.inr ⟨a, Or.inl rfl, rfl⟩
                · exact Or.inl hx
                · exact Or.inr ⟨b, Or.inr hb, rfl⟩
              · rintro (hx | ⟨b, rfl | hb, rfl⟩)
                · exact Or.inl (Or.inr hx)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inr ⟨b, hb, rfl⟩
            · intro B₁ hB₁ B₂ hB₂ hEq
              have ha1 : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁ h)
              have ha2 : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂ h)
              have := congrArg (fun X => X.erase a) hEq
              simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
          · rw [Finset.disjoint_left]
            intro B hBA hBim
            rcases Finset.mem_image.mp hBim with ⟨B', _, rfl⟩
            exact ha (Finset.mem_powerset.mp hBA (Finset.mem_insert_self a B'))
        · have hnot : ¬ ∀ j ∈ insert a A, Sum.inr j ∉ T :=
            fun h => hAT fun j hj => h j (Finset.mem_insert_of_mem hj)
          have hnot_ins : ¬ ∀ j ∈ A, Sum.inr j ∉ insert (Sum.inr a) T :=
            fun h => hAT fun j hj hT => h j hj (Finset.mem_insert_of_mem hT)
          simp only [hnot, hvalA, hAT, hnot_ins, ↓reduceIte, add_zero]

/-- Marginalizing a Strongly Rayleigh probability measure on `F ⊕ J` onto `F` stays Strongly Rayleigh. -/
private lemma isStronglyRayleigh_marginal_inl {F J : Type*} [Fintype F] [DecidableEq F]
    [Fintype J] [DecidableEq J]
    {μ : Finset (F ⊕ J) → ℝ} (hμ : IsStronglyRayleigh μ) :
    IsStronglyRayleigh (fun S : Finset F =>
      ∑ B : Finset J, μ (S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩)) := by
  let μF : Finset F → ℝ := fun S =>
    ∑ B : Finset J, μ (S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩)
  have hnn : ∀ S, 0 ≤ μF S := fun S => Finset.sum_nonneg fun B _ => hμ.1 _
  have hsum : ∑ S : Finset F, μF S = 1 := by
    have hbij : (∑ S : Finset F, ∑ B : Finset J,
        μ (S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩)) =
        ∑ T : Finset (F ⊕ J), μ T := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij
        (fun p _ => p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ p.2.map ⟨Sum.inr, Sum.inr_injective⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ _ p₂ _ hEq => by
          ext x
          · have hx := Finset.ext_iff.mp hEq (Sum.inl x)
            simpa using hx
          · have hx := Finset.ext_iff.mp hEq (Sum.inr x)
            simpa using hx)
        (fun T _ => by
          refine ⟨(Finset.univ.filter fun e : F => Sum.inl e ∈ T,
                   Finset.univ.filter fun j : J => Sum.inr j ∈ T), Finset.mem_univ _, ?_⟩
          ext x
          rcases x with e | j <;> simp)
        (fun _ _ => rfl)
    exact hbij.trans hμ.2.1
  rcases exists_spec_inr_one (Finset.univ : Finset J) (Or.inr hμ.2.2) with ⟨c', hst', hval'⟩
  have haeval_eq : ∀ z : F → ℂ,
      aeval (Sum.elim z (fun _ : J => Complex.I)) (genPoly c') = aeval z (genPoly μF) := by
    intro z
    simp only [genPoly, map_sum, map_mul, map_prod, aeval_C, aeval_X, Complex.coe_algebraMap]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun T : Finset (F ⊕ J) => ∀ j : J, Sum.inr j ∉ T)]
    have hz : (∑ T ∈ Finset.univ.filter (fun T : Finset (F ⊕ J) => ¬∀ j : J, Sum.inr j ∉ T),
        (c' T : ℂ) * ∏ x ∈ T, Sum.elim z (fun _ => Complex.I) x) = 0 := by
      refine Finset.sum_eq_zero fun T hT => ?_
      have hnot : ¬ ∀ j ∈ (Finset.univ : Finset J), Sum.inr j ∉ T := by
        simpa using (Finset.mem_filter.mp hT).2
      simp only [hval' T, hnot, ↓reduceIte, Complex.ofReal_zero, zero_mul]
    rw [hz, add_zero]
    symm
    refine Finset.sum_bij (fun S _ => S.map ⟨Sum.inl, Sum.inl_injective⟩)
      (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun S₁ _ S₂ _ hEq => Finset.map_injective _ hEq)
      (fun T hT => by
        have hnoR : ∀ j : J, Sum.inr j ∉ T := (Finset.mem_filter.mp hT).2
        refine ⟨Finset.univ.filter fun e : F => Sum.inl e ∈ T, Finset.mem_univ _, ?_⟩
        ext x
        rcases x with e | j
        · simp
        · simp [hnoR j])
      (fun S _ => by
        have hnoR : ∀ j ∈ (Finset.univ : Finset J), Sum.inr j ∉ S.map ⟨Sum.inl, Sum.inl_injective⟩ := by
          simp
        rw [hval']
        simp only [eq_true hnoR, ↓reduceIte, Finset.powerset_univ, Finset.prod_map, μF,
          Function.Embedding.coeFn_mk, Sum.elim_inl, Complex.ofReal_sum])
  refine ⟨hnn, hsum, fun z hz => ?_⟩
  rcases hst' with h0 | hne
  · exfalso
    have h1 := congrArg (aeval (Sum.elim (fun _ : F => (1 : ℂ)) (fun _ : J => Complex.I))) h0
    rw [map_zero, haeval_eq] at h1
    have hval1 : aeval (fun _ : F => (1 : ℂ)) (genPoly μF) = 1 := by
      simp only [genPoly, map_sum, map_mul, map_prod, aeval_C, aeval_X, Complex.coe_algebraMap,
        Finset.prod_const_one, mul_one]
      rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]
    rw [hval1] at h1
    exact one_ne_zero h1
  · rw [← haeval_eq z]
    exact hne (Sum.elim z (fun _ => Complex.I)) (fun x => by rcases x with e | j <;> simp [hz])

/-- **Step 1 (Finite-window dilation):** For any finite `F ⊆ E`, finite `J ⊆ ι`, orthonormal
family `v` in `ℓ²(E)`, and Strongly Rayleigh law `pI` on `2^J`, the truncated mixture on `F` is
Strongly Rayleigh. -/
theorem isStronglyRayleigh_trunc_mixture {E ι : Type*} [DecidableEq E] [DecidableEq ι]
    (v : ι → lp (fun _ : E => ℂ) 2) (hv : Orthonormal ℂ v)
    (F : Finset E) (J : Finset ι)
    (pI : Finset J → ℝ) (hpI : IsStronglyRayleigh pI) :
    IsStronglyRayleigh (fun S : Finset F =>
      ∑ K : Finset J, pI K * massOfMat S (truncKernel v F J K)) := by
  let V : Matrix F J ℂ := Matrix.of fun e k => (v k.1 : E → ℂ) e.1
  have hcontr : (1 - Vᴴ * V).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub (Matrix.posSemidef_conjTranspose_mul_self V).1, fun x => ?_⟩
    let w : lp (fun _ : E => ℂ) 2 := ∑ k : J, x k • v k.1
    have hww : inner ℂ w w = star x ⬝ᵥ x := by
      simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right, dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [inner_self_eq_norm_sq_to_K, hv.1 k.1]
        simp [mul_comm]
      · intro j _ hjk
        have hne : (j : ι) ≠ (k : ι) := fun h => hjk (Subtype.ext h)
        have h0 : inner ℂ (v j.1) (v k.1) = 0 := by
          have := orthonormal_iff_ite.mp hv j.1 k.1
          simpa [hne] using this
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hw_eval : ∀ e : F, (V *ᵥ x) e = (w : E → ℂ) e.1 := by
      intro e
      simp only [V, Matrix.mulVec, dotProduct, Matrix.of_apply, w, lp.coeFn_sum, lp.coeFn_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hVV : star x ⬝ᵥ ((Vᴴ * V) *ᵥ x) = ∑ e : F, ((‖(w : E → ℂ) e.1‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star x ⬝ᵥ ((Vᴴ * V) *ᵥ x) = star (V *ᵥ x) ⬝ᵥ (V *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, star_mulVec]
      rw [h1]
      simp only [dotProduct, Pi.star_apply, hw_eval]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hnorm_tsum : ‖w‖ ^ 2 = ∑' e : E, ‖(w : E → ℂ) e‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) w
      simpa using h
    have hsumm : Summable fun e : E => ‖(w : E → ℂ) e‖ ^ 2 := by
      have h := (lp.memℓp w).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      simpa using h
    have hle : ∑ e ∈ F, ‖(w : E → ℂ) e‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [hnorm_tsum]
      exact hsumm.sum_le_tsum F (fun _ _ => sq_nonneg _)
    have hsum_F : (∑ e : F, ‖(w : E → ℂ) e.1‖ ^ 2) = ∑ e ∈ F, ‖(w : E → ℂ) e‖ ^ 2 :=
      Finset.sum_coe_sort F fun e => ‖(w : E → ℂ) e‖ ^ 2
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← hww, inner_self_eq_norm_sq_to_K, hVV,
      ← Complex.ofReal_sum, hsum_F]
    have hnn : (0 : ℂ) ≤ ((‖w‖ ^ 2 - ∑ e ∈ F, ‖(w : E → ℂ) e‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast sub_nonneg.mpr hle
    simpa [Complex.coe_algebraMap] using hnn
  rcases exists_hermitian_sqrt hcontr with ⟨W, hWH, hWW⟩
  let U_tilde : Matrix (F ⊕ J) J ℂ := Matrix.of fun r k =>
    match r with
    | Sum.inl e => V e k
    | Sum.inr j => W j k
  have hU_tilde : U_tildeᴴ * U_tilde = 1 := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_tilde, Matrix.of_apply,
      Fintype.sum_sum_type]
    have h1 : (∑ e : F, star (V e k₁) * V e k₂) = (Vᴴ * V) k₁ k₂ := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have h2 : (∑ j : J, star (W j k₁) * W j k₂) = (W * W) k₁ k₂ := by
      have : (∑ j : J, star (W j k₁) * W j k₂) = (Wᴴ * W) k₁ k₂ := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [this, hWH.eq]
    rw [h1, h2, hWW]
    change (Vᴴ * V) k₁ k₂ + ((1 : Matrix J J ℂ) - Vᴴ * V) k₁ k₂ = (1 : Matrix J J ℂ) k₁ k₂
    simp
  let P_tilde : Finset J → Matrix (F ⊕ J) (F ⊕ J) ℂ := fun K =>
    U_tilde * diagonal (fun k : J => if k ∈ K then (1 : ℂ) else 0) * U_tildeᴴ
  have hex_pH : ∀ K : Finset J, ∃ p : Finset (F ⊕ J) → ℝ, IsDetProb (P_tilde K) p := by
    intro K
    let Λ : Matrix J J ℂ := diagonal (fun k : J => if k ∈ K then (1 : ℂ) else 0)
    have hΛ_psd : Λ.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro k; split_ifs <;> norm_num
    have hP_psd : (P_tilde K).PosSemidef := by
      simpa [P_tilde, Λ, Matrix.mul_assoc] using hΛ_psd.mul_mul_conjTranspose_same U_tilde
    have hP_idem : P_tilde K * P_tilde K = P_tilde K := by
      have hΛ2 : Λ * Λ = Λ := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; by_cases hi : i ∈ K <;> simp [Λ, hi]
        · simp [Λ, hij]
      calc P_tilde K * P_tilde K
          = U_tilde * Λ * (U_tildeᴴ * U_tilde) * Λ * U_tildeᴴ := by simp only [P_tilde, Λ, Matrix.mul_assoc]
        _ = U_tilde * (Λ * Λ) * U_tildeᴴ := by rw [hU_tilde, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = P_tilde K := by rw [hΛ2]
    have h1P_psd : (1 - P_tilde K).PosSemidef := by
      have heq : 1 - P_tilde K = (1 - P_tilde K)ᴴ * (1 - P_tilde K) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_psd.1.eq,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP_idem]
        simp only [Matrix.one_mul, Matrix.mul_one]
        abel
      rw [heq]
      exact Matrix.posSemidef_conjTranspose_mul_self (1 - P_tilde K)
    exact exists_isDetProb_impl (P_tilde K) hP_psd h1P_psd
  choose pH_tilde hpH_tilde using hex_pH
  have hSR_tilde : IsStronglyRayleigh (fun T : Finset (F ⊕ J) => ∑ K : Finset J, pI K * pH_tilde K T) :=
    (lyons_1406_sr_mixture_strongly_rayleigh_impl U_tilde hU_tilde pI hpI pH_tilde hpH_tilde).1
  have hSR_marg := isStronglyRayleigh_marginal_inl hSR_tilde
  have heq_fn : (fun S : Finset F =>
      ∑ B : Finset J, ∑ K : Finset J,
        pI K * pH_tilde K (S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩)) =
      fun S : Finset F => ∑ K : Finset J, pI K * massOfMat S (truncKernel v F J K) := by
    ext S
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    let qK : Finset F → ℝ := fun S' =>
      ∑ B : Finset J, pH_tilde K (S'.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩)
    have hqK : IsDetProb (truncKernel v F J K) qK := by
      refine ⟨fun S' => Finset.sum_nonneg fun B _ => (hpH_tilde K).1 _, fun R => ?_⟩
      let R_inl : Finset (F ⊕ J) := R.map ⟨Sum.inl, Sum.inl_injective⟩
      have hsum_eq : (∑ S' : Finset F with R ⊆ S', (qK S' : ℂ)) =
          ∑ T : Finset (F ⊕ J) with R_inl ⊆ T, (pH_tilde K T : ℂ) := by
        simp only [qK, Complex.ofReal_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_bij
          (fun p _ => p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ p.2.map ⟨Sum.inr, Sum.inr_injective⟩)
          (fun p hp => by
            have hR : R ⊆ p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            intro x hx
            rcases Finset.mem_map.mp hx with ⟨e, he, rfl⟩
            exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e, hR he, rfl⟩))
          (fun p₁ _ p₂ _ hEq => by
            ext x
            · simpa using Finset.ext_iff.mp hEq (Sum.inl x)
            · simpa using Finset.ext_iff.mp hEq (Sum.inr x))
          (fun T hT => by
            have hRT : R_inl ⊆ T := (Finset.mem_filter.mp hT).2
            refine ⟨(Finset.univ.filter fun e : F => Sum.inl e ∈ T,
                     Finset.univ.filter fun j : J => Sum.inr j ∈ T), ?_, ?_⟩
            · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                Finset.mem_univ _⟩
              intro e he
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRT (Finset.mem_map.mpr ⟨e, he, rfl⟩)⟩
            · ext x; rcases x with e | j <;> simp)
          (fun _ _ => rfl)
      rw [hsum_eq, (hpH_tilde K).2 R_inl]
      let eR : R ≃ R_inl :=
        { toFun := fun x => ⟨Sum.inl x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y =>
            match hy : y.1 with
            | Sum.inl e => ⟨e, by
                rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
                simp only [Function.Embedding.coeFn_mk] at hxy
                rw [hy] at hxy
                exact Sum.inl.inj hxy ▸ hx⟩
            | Sum.inr j => False.elim (by
                rcases Finset.mem_map.mp y.2 with ⟨x, _, hxy⟩
                simp only [Function.Embedding.coeFn_mk] at hxy
                rw [hy] at hxy
                cases hxy)
          left_inv := fun ⟨x, _⟩ => rfl
          right_inv := fun ⟨y, hy⟩ => by
            rcases Finset.mem_map.mp hy with ⟨x, hx, hxy⟩
            simp only [Function.Embedding.coeFn_mk] at hxy
            cases hxy; rfl }
      rw [← Matrix.det_submatrix_equiv_self eR]
      congr 1
      ext i j
      simp only [Matrix.submatrix_apply, eR, Equiv.coe_fn_mk, P_tilde, truncKernel, Matrix.of_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, U_tilde, V]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext k; simp) fun k _ => rfl
    have hdet := isDetProb_eq_det_mixCols hqK S
    have hre := congrArg Complex.re hdet
    simpa [massOfMat] using hre
  rwa [← heq_fn]

/-! ### Section 3: Step 2 — Exhaustion, Uniform Convergence, and Bochner Integral -/

private lemma exists_exhausting_finsets (ι : Type*) [Countable ι] [DecidableEq ι] :
    ∃ J : ℕ → Finset ι, (∀ N, J N ⊆ J (N + 1)) ∧ ∀ k : ι, ∃ N, k ∈ J N := by
  by_cases h : IsEmpty ι
  · exact ⟨fun _ => ∅, fun _ => Finset.Subset.refl _, fun k => h.elim k⟩
  · rw [not_isEmpty_iff] at h
    obtain ⟨f, hf⟩ := exists_surjective_nat ι
    refine ⟨fun N => (Finset.range N).image f, ?_, ?_⟩
    · intro N
      exact Finset.image_subset_image (Finset.range_mono (Nat.le_succ N))
    · intro k
      obtain ⟨n, rfl⟩ := hf k
      exact ⟨n + 1, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩⟩

private lemma tendsto_exhausting_finsets {ι : Type*} [DecidableEq ι]
    {J : ℕ → Finset ι} (hmono : ∀ N, J N ⊆ J (N + 1)) (hexh : ∀ k : ι, ∃ N, k ∈ J N) :
    Tendsto J atTop atTop := by
  have hle : ∀ {m n}, m ≤ n → J m ⊆ J n := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans (hmono _)
  rw [tendsto_atTop_atTop]
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => Finset.empty_subset _⟩
  | @insert a s _ ih =>
      rcases ih with ⟨N₁, hN₁⟩
      rcases hexh a with ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, fun N hN => ?_⟩
      refine Finset.insert_subset_iff.mpr ⟨hle (le_trans (le_max_right N₁ N₂) hN) hN₂,
        hN₁ N (le_trans (le_max_left N₁ N₂) hN)⟩

/-- Key Step 2 lemma: for every finite window `F` and `S : Finset F`, the Bochner integrand
`ω ↦ (pH ω cyl_{F,S}).toReal` is measurable, integrable, and the `N → ∞` limit of the
truncated Strongly Rayleigh mixture probabilities. -/
private lemma countable_window_limit {E ι : Type*} [Countable E] [DecidableEq E]
    [Countable ι] [DecidableEq ι]
    (v : ι → lp (fun _ : E => ℂ) 2) (hv : Orthonormal ℂ v)
    (ν : Measure (ι → Bool)) [IsProbabilityMeasure ν]
    (hν : ∀ J : Finset ι,
      IsStronglyRayleigh (fun K : Finset J => (ν {ω | ∀ k : J, ω (k : ι) = decide (k ∈ K)}).toReal))
    (pH : (ι → Bool) → Measure (E → Bool))
    (hpH : ∀ ω, IsDetProbMeas (projKernel v ω) (pH ω))
    (F : Finset E) :
    (∀ S : Finset F, Integrable (fun ω => (pH ω {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal) ν) ∧
    IsStronglyRayleigh (fun S : Finset F =>
      ∫ ω, (pH ω {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal ∂ν) := by
  rcases exists_exhausting_finsets ι with ⟨J, hJ_mono, hJ_exh⟩
  have hJ_top : Tendsto J atTop atTop := tendsto_exhausting_finsets hJ_mono hJ_exh
  let K_full : (ι → Bool) → F → F → ℂ := fun ω e f => projKernel v ω e.1 f.1
  let K_trunc : ℕ → (ι → Bool) → F → F → ℂ := fun N ω e f =>
    truncKernel v F (J N) (Finset.univ.filter fun k : J N => ω k.1 = true) e f
  have hK_trunc_eq : ∀ N ω e f, K_trunc N ω e f =
      projKernel v (fun k => decide (k ∈ J N) && ω k) e.1 f.1 := by
    intro N ω e f
    simp only [K_trunc, truncKernel, Matrix.of_apply]
    rw [projKernel_eq_tsum v hv, tsum_eq_sum (s := J N)]
    · rw [Finset.sum_filter,
        Finset.sum_coe_sort (J N) fun k => if ω k = true then (v k : E → ℂ) e.1 * star ((v k : E → ℂ) f.1) else 0]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [hk]
    · intro k hk
      simp [hk]
  have hfull_eq : ∀ (S : Finset F) (ω : ι → Bool),
      (pH ω {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal = massOfMat S (Matrix.of (K_full ω)) := by
    intro S ω
    have hdet := isDetProb_eq_det_mixCols (isDetProb_marginal_of_isDetProbMeas (hpH ω) F) S
    have hre := congrArg Complex.re hdet
    simpa [massOfMat, K_full] using hre
  have hK_full_ball : ∀ ω (e f : F), ‖K_full ω e f‖ ≤ 1 :=
    fun ω e f => norm_projKernel_le_one v ω e.1 f.1
  have hK_trunc_ball : ∀ N ω (e f : F), ‖K_trunc N ω e f‖ ≤ 1 := by
    intro N ω e f
    rw [hK_trunc_eq N ω e f]
    exact norm_projKernel_le_one v _ e.1 f.1
  -- Uniform entrywise convergence `sup_ω ‖K_trunc N ω e f - K_full ω e f‖ ≤ tail N e f → 0`.
  let tail : ℕ → F → F → ℝ := fun N e f =>
    (∑' k : ι, ‖(v k : E → ℂ) e.1 * star ((v k : E → ℂ) f.1)‖) -
      ∑ k ∈ J N, ‖(v k : E → ℂ) e.1 * star ((v k : E → ℂ) f.1)‖
  have htail_bound : ∀ N ω (e f : F), ‖K_trunc N ω e f - K_full ω e f‖ ≤ tail N e f := by
    intro N ω e f
    let g : ι → ℂ := fun k => (v k : E → ℂ) e.1 * star ((v k : E → ℂ) f.1)
    let gω : ι → ℂ := fun k => if ω k then g k else 0
    have hsumm_norm : Summable fun k : ι => ‖g k‖ := summable_norm_prod_coord v hv e.1 f.1
    have hsumm_ω : Summable gω := Summable.of_norm_bounded hsumm_norm fun k => by
      by_cases hk : ω k <;> simp [gω, hk]
    have hK_full_val : K_full ω e f = ∑' k : ι, gω k := by
      simpa [K_full, gω, g] using projKernel_eq_tsum v hv ω e.1 f.1
    have hK_trunc_val : K_trunc N ω e f = ∑ k ∈ J N, gω k := by
      simp only [K_trunc, truncKernel, Matrix.of_apply]
      rw [Finset.sum_filter, Finset.sum_coe_sort (J N) fun k => gω k]
    have hsplit_ω := hsumm_ω.sum_add_tsum_compl (s := J N)
    have hdiff : K_trunc N ω e f - K_full ω e f = -(∑' k : ((J N : Set ι)ᶜ : Set ι), gω k.1) := by
      rw [hK_full_val, hK_trunc_val, ← hsplit_ω]
      ring
    have hsplit_norm := hsumm_norm.sum_add_tsum_compl (s := J N)
    have htail_eq : tail N e f = ∑' k : ((J N : Set ι)ᶜ : Set ι), ‖g k.1‖ := by
      dsimp only [tail, g]
      linarith
    rw [hdiff, norm_neg, htail_eq]
    have hsumm_compl_norm : Summable fun k : ((J N : Set ι)ᶜ : Set ι) => ‖g k.1‖ :=
      hsumm_norm.subtype _
    have hsumm_compl_ω : Summable fun k : ((J N : Set ι)ᶜ : Set ι) => ‖gω k.1‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by by_cases hk : ω k.1 <;> simp [gω, hk]) hsumm_compl_norm
    calc ‖∑' k : ((J N : Set ι)ᶜ : Set ι), gω k.1‖
        ≤ ∑' k : ((J N : Set ι)ᶜ : Set ι), ‖gω k.1‖ := norm_tsum_le_tsum_norm hsumm_compl_ω
      _ ≤ ∑' k : ((J N : Set ι)ᶜ : Set ι), ‖g k.1‖ :=
          hsumm_compl_ω.tsum_le_tsum (fun k => by by_cases hk : ω k.1 <;> simp [gω, hk]) hsumm_compl_norm
  have htail_zero : ∀ e f : F, Tendsto (fun N => tail N e f) atTop (𝓝 0) := by
    intro e f
    have hsumm := summable_norm_prod_coord v hv e.1 f.1
    have ht : Tendsto (fun N => ∑ k ∈ J N, ‖(v k : E → ℂ) e.1 * star ((v k : E → ℂ) f.1)‖)
        atTop (𝓝 (∑' k : ι, ‖(v k : E → ℂ) e.1 * star ((v k : E → ℂ) f.1)‖)) :=
      hsumm.hasSum.comp hJ_top
    simpa [tail] using
      (tendsto_const_nhds (x := ∑' k : ι, ‖(v k : E → ℂ) e.1 * star ((v k : E → ℂ) f.1)‖)).sub ht
  -- Uniform convergence of `massOfMat S (Matrix.of (K_trunc N ω)) → massOfMat S (Matrix.of (K_full ω))`.
  have hunif : ∀ (S : Finset F) (ε : ℝ), 0 < ε →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ω : ι → Bool,
        |massOfMat S (Matrix.of (K_trunc N ω)) - massOfMat S (Matrix.of (K_full ω))| < ε := by
    intro S ε hε
    let B : Set (F → F → ℂ) := {A | ∀ e f : F, ‖A e f‖ ≤ 1}
    have hB_compact : IsCompact B := by
      have hBeq : B = Set.pi Set.univ fun _ : F =>
          Set.pi Set.univ fun _ : F => Metric.closedBall (0 : ℂ) 1 := by
        ext A
        simp only [B, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
          Metric.mem_closedBall, dist_zero_right]
      rw [hBeq]
      exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
    have huc := hB_compact.uniformContinuousOn_of_continuous (continuous_massOfMat S).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    rcases huc ε hε with ⟨δ, hδ, hδ_uc⟩
    have hEv : ∀ p : F × F, ∀ᶠ N in atTop, tail N p.1 p.2 < δ := fun p =>
      (htail_zero p.1 p.2).eventually (Iio_mem_nhds hδ)
    have hEv_all : ∀ᶠ N in atTop, ∀ p : F × F, tail N p.1 p.2 < δ :=
      eventually_all.mpr hEv
    rcases eventually_atTop.mp hEv_all with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN ω => ?_⟩
    have hdist : dist (K_trunc N ω) (K_full ω) < δ := by
      rw [dist_pi_lt_iff hδ]
      intro e
      rw [dist_pi_lt_iff hδ]
      intro f
      rw [dist_eq_norm]
      exact (htail_bound N ω e f).trans_lt (hN₀ N hN (e, f))
    simpa [Real.dist_eq] using hδ_uc (K_trunc N ω) (hK_trunc_ball N ω) (K_full ω) (hK_full_ball ω) hdist
  -- Truncated mixture pmf `μ_trunc N S` and cylinder integral representation.
  let μ_trunc : ℕ → Finset F → ℝ := fun N S =>
    ∑ K : Finset (J N),
      (ν {ω | ∀ k : J N, ω (k : ι) = decide (k ∈ K)}).toReal *
        massOfMat S (truncKernel v F (J N) K)
  have htrunc_ind : ∀ (N : ℕ) (S : Finset F) (ω : ι → Bool),
      massOfMat S (Matrix.of (K_trunc N ω)) =
        ∑ K : Finset (J N),
          ({ω' : ι → Bool | ∀ k : J N, ω' (k : ι) = decide (k ∈ K)}).indicator
            (fun _ => massOfMat S (truncKernel v F (J N) K)) ω := by
    intro N S ω
    let K₀ : Finset (J N) := Finset.univ.filter fun k : J N => ω k.1 = true
    rw [Finset.sum_eq_single K₀]
    · have hmem : ω ∈ {ω' : ι → Bool | ∀ k : J N, ω' (k : ι) = decide (k ∈ K₀)} := by
        intro k; simp [K₀]
      rw [Set.indicator_of_mem hmem]
      rfl
    · intro K _ hKne
      have hnot : ω ∉ {ω' : ι → Bool | ∀ k : J N, ω' (k : ι) = decide (k ∈ K)} := by
        intro hmem
        apply hKne
        ext k
        have hk : ω k.1 = decide (k ∈ K) := hmem k
        simp only [K₀, Finset.mem_filter, Finset.mem_univ, true_and, hk, decide_eq_true_eq]
      rw [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ K₀) h
  have htrunc_meas : ∀ (N : ℕ) (S : Finset F),
      Measurable (fun ω => massOfMat S (Matrix.of (K_trunc N ω))) := by
    intro N S
    have heq : (fun ω => massOfMat S (Matrix.of (K_trunc N ω))) = fun ω =>
        ∑ K : Finset (J N),
          ({ω' : ι → Bool | ∀ k : J N, ω' (k : ι) = decide (k ∈ K)}).indicator
            (fun _ => massOfMat S (truncKernel v F (J N) K)) ω :=
      funext (htrunc_ind N S)
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun K _ => ?_
    exact measurable_const.indicator (measurableSet_cyl_finset (J N) K)
  have htrunc_int : ∀ (N : ℕ) (S : Finset F),
      Integrable (fun ω => massOfMat S (Matrix.of (K_trunc N ω))) ν ∧
      (∫ ω, massOfMat S (Matrix.of (K_trunc N ω)) ∂ν) = μ_trunc N S := by
    intro N S
    have heq : (fun ω => massOfMat S (Matrix.of (K_trunc N ω))) = fun ω =>
        ∑ K : Finset (J N),
          ({ω' : ι → Bool | ∀ k : J N, ω' (k : ι) = decide (k ∈ K)}).indicator
            (fun _ => massOfMat S (truncKernel v F (J N) K)) ω :=
      funext (htrunc_ind N S)
    have hterm_int : ∀ K : Finset (J N),
        Integrable (({ω' : ι → Bool | ∀ k : J N, ω' (k : ι) = decide (k ∈ K)}).indicator
          (fun _ => massOfMat S (truncKernel v F (J N) K))) ν := fun K =>
      (integrable_const _).indicator (measurableSet_cyl_finset (J N) K)
    rw [heq]
    refine ⟨integrable_finsetSum Finset.univ fun K _ => hterm_int K, ?_⟩
    rw [integral_finsetSum Finset.univ fun K _ => hterm_int K]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [integral_indicator_const _ (measurableSet_cyl_finset (J N) K), Measure.real, smul_eq_mul]
  have hfull_int : ∀ S : Finset F,
      Integrable (fun ω => (pH ω {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal) ν := by
    intro S
    have hmeas : Measurable (fun ω => massOfMat S (Matrix.of (K_full ω))) := by
      refine measurable_of_tendsto_metrizable (htrunc_meas · S) (tendsto_pi_nhds.mpr fun ω => ?_)
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases hunif S ε hε with ⟨N₀, hN₀⟩
      exact ⟨N₀, fun N hN => by simpa [Real.dist_eq] using hN₀ N hN ω⟩
    have heq : (fun ω => (pH ω {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal) =
        fun ω => massOfMat S (Matrix.of (K_full ω)) := funext (hfull_eq S)
    rw [heq]
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    rw [← hfull_eq S ω, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have : IsProbabilityMeasure (pH ω) := (hpH ω).1
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hlim : ∀ S : Finset F,
      Tendsto (fun N => μ_trunc N S) atTop
        (𝓝 (∫ ω, (pH ω {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal ∂ν)) := by
    intro S
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hunif S (ε / 2) (half_pos hε) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, ← (htrunc_int N S).2]
    have heq : (fun ω => (pH ω {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal) =
        fun ω => massOfMat S (Matrix.of (K_full ω)) := funext (hfull_eq S)
    have hfull_int' : Integrable (fun ω => massOfMat S (Matrix.of (K_full ω))) ν :=
      heq ▸ hfull_int S
    rw [heq, ← integral_sub (htrunc_int N S).1 hfull_int']
    have hle : |∫ ω, (massOfMat S (Matrix.of (K_trunc N ω)) -
        massOfMat S (Matrix.of (K_full ω))) ∂ν| ≤ ε / 2 := by
      calc |∫ ω, (massOfMat S (Matrix.of (K_trunc N ω)) -
              massOfMat S (Matrix.of (K_full ω))) ∂ν|
          = ‖∫ ω, (massOfMat S (Matrix.of (K_trunc N ω)) -
              massOfMat S (Matrix.of (K_full ω))) ∂ν‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ ω, ‖massOfMat S (Matrix.of (K_trunc N ω)) -
              massOfMat S (Matrix.of (K_full ω))‖ ∂ν :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ω, (ε / 2 : ℝ) ∂ν := by
            refine integral_mono ((htrunc_int N S).1.sub hfull_int').norm (integrable_const _) fun ω => ?_
            rw [Real.norm_eq_abs]
            exact le_of_lt (hN₀ N hN ω)
        _ = ε / 2 := by simp [Measure.real]
    linarith
  have hSR_trunc : ∀ N, IsStronglyRayleigh (μ_trunc N) :=
    fun N => isStronglyRayleigh_trunc_mixture v hv F (J N) _ (hν (J N))
  exact ⟨hfull_int, isStronglyRayleigh_of_tendsto μ_trunc _ hSR_trunc hlim⟩

/-! ### Section 4: Step 3 — Main Countable Part 2 Theorems -/

/-- **Part 2 Generalization (Countable `E, ι`):** Strong Rayleighness on every finite window,
Brändén's differential inequality, and negative correlations for all finite disjoint `A, B ⊆ E`,
for any mixing law `ν` with Strongly Rayleigh finite-window marginals. -/
theorem lyons_1406_sr_mixture_countable_strongly_rayleigh_impl
    {E ι : Type*} [Countable E] [DecidableEq E] [Countable ι] [DecidableEq ι]
    (v : ι → lp (fun _ : E => ℂ) 2) (hv : Orthonormal ℂ v)
    (ν : Measure (ι → Bool)) [IsProbabilityMeasure ν]
    (hν : ∀ J : Finset ι,
      IsStronglyRayleigh (fun K : Finset J => (ν {ω | ∀ k : J, ω (k : ι) = decide (k ∈ K)}).toReal))
    (pH : (ι → Bool) → Measure (E → Bool))
    (hpH : ∀ ω, IsDetProbMeas
      (fun e f => inner ℂ (lp.single 2 e (1 : ℂ))
        (((Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure).starProjection
          (lp.single 2 f (1 : ℂ))))
      (pH ω)) :
    ∃ μ : Measure (E → Bool),
      IsProbabilityMeasure μ ∧
      (∀ (F : Finset E) (S : Finset F),
        (μ {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal =
          ∫ ω, (pH ω {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal ∂ν) ∧
      (∀ F : Finset E,
        let μF : Finset F → ℝ := fun S => (μ {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal
        IsStronglyRayleigh μF ∧
        (∀ i j : F, i ≠ j → ∀ x : F → ℝ,
          eval x (genPoly μF) * eval x (pderiv i (pderiv j (genPoly μF))) ≤
            eval x (pderiv i (genPoly μF)) * eval x (pderiv j (genPoly μF)))) ∧
      (∀ A B : Finset E, Disjoint A B →
        (μ {σ | ∀ e ∈ A ∪ B, σ e = true}).toReal ≤
          (μ {σ | ∀ e ∈ A, σ e = true}).toReal * (μ {σ | ∀ e ∈ B, σ e = true}).toReal) := by
  have hwin : ∀ F : Finset E,
      (∀ S : Finset F, Integrable (fun ω => (pH ω {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal) ν) ∧
      IsStronglyRayleigh (fun S : Finset F =>
        ∫ ω, (pH ω {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal ∂ν) :=
    fun F => countable_window_limit v hv ν hν pH hpH F
  let p : ∀ F : Finset E, Finset F → ℝ := fun F S =>
    ∫ ω, (pH ω {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal ∂ν
  have hnn : ∀ (F : Finset E) (S : Finset F), 0 ≤ p F S := fun F S => (hwin F).2.1 S
  have hsum : ∀ F : Finset E, ∑ S : Finset F, p F S = 1 := fun F => (hwin F).2.2.1
  have hcons : ∀ (F₁ F₂ : Finset E) (h : F₁ ⊆ F₂) (σ : F₁ → Bool),
      p F₁ (boolEquivFinset F₁ σ) =
        ∑ τ : F₂ → Bool with Finset.restrict₂ (π := fun _ : E => Bool) h τ = σ,
          p F₂ (boolEquivFinset F₂ τ) := by
    intro F₁ F₂ h σ
    let A : Finset (F₂ → Bool) :=
      Finset.univ.filter fun τ : F₂ → Bool => Finset.restrict₂ (π := fun _ : E => Bool) h τ = σ
    have hpt : ∀ ω : ι → Bool,
        (pH ω {ρ | ∀ e : F₁, ρ (e : E) = decide (e ∈ boolEquivFinset F₁ σ)}).toReal =
          ∑ τ ∈ A, (pH ω {ρ | ∀ e : F₂, ρ (e : E) = decide (e ∈ boolEquivFinset F₂ τ)}).toReal := by
      intro ω
      have : IsProbabilityMeasure (pH ω) := (hpH ω).1
      have hunion : {ρ : E → Bool | ∀ e : F₁, ρ (e : E) = decide (e ∈ boolEquivFinset F₁ σ)} =
          ⋃ τ ∈ A, {ρ : E → Bool | ∀ e : F₂, ρ (e : E) = decide (e ∈ boolEquivFinset F₂ τ)} := by
        ext ρ
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A, Finset.mem_filter, Finset.mem_univ,
          true_and, boolEquivFinset, Equiv.coe_fn_mk]
        constructor
        · intro hρ
          refine ⟨fun e : F₂ => ρ (e : E), ?_, fun e => by simp⟩
          ext e
          simpa [Finset.restrict₂] using hρ e
        · rintro ⟨τ, hτ, hρ⟩ e
          have h1 : ρ (e : E) = τ ⟨e.1, h e.2⟩ := by simpa using hρ ⟨e.1, h e.2⟩
          have h2 : τ ⟨e.1, h e.2⟩ = σ e := congrFun hτ e
          simpa [h2] using h1
      have hdisj : Set.PairwiseDisjoint (A : Set (F₂ → Bool))
          (fun τ => {ρ : E → Bool | ∀ e : F₂, ρ (e : E) = decide (e ∈ boolEquivFinset F₂ τ)}) := by
        intro τ₁ _ τ₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ρ h1 h2
        apply hne
        ext e
        have he := (h1 e).symm.trans (h2 e)
        simpa [boolEquivFinset] using he
      rw [hunion, measure_biUnion_finset hdisj (fun τ _ => measurableSet_cyl_finset F₂ _),
        ENNReal.toReal_sum (fun τ _ => measure_ne_top (pH ω) _)]
    change (∫ ω, (pH ω {ρ | ∀ e : F₁, ρ (e : E) = decide (e ∈ boolEquivFinset F₁ σ)}).toReal ∂ν) =
      ∑ τ ∈ A, ∫ ω, (pH ω {ρ | ∀ e : F₂, ρ (e : E) = decide (e ∈ boolEquivFinset F₂ τ)}).toReal ∂ν
    rw [← integral_finsetSum A (fun τ _ => (hwin F₂).1 (boolEquivFinset F₂ τ))]
    exact integral_congr_ae (Eventually.of_forall hpt)
  rcases exists_projectiveLimit_of_marginals p hnn hsum hcons with ⟨μ, hμ_prob, hμ_cyl⟩
  refine ⟨μ, hμ_prob, hμ_cyl, ?_, ?_⟩
  · intro F
    have hμF_eq : (fun S : Finset F => (μ {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal) = p F :=
      funext (hμ_cyl F)
    dsimp only
    rw [hμF_eq]
    refine ⟨(hwin F).2, fun i j hij x => ?_⟩
    exact branden_rayleigh_of_genPolyStable (Or.inr (hwin F).2.2.2) i j hij x
  · intro A B hAB
    let F : Finset E := A ∪ B
    let A' : Finset F := Finset.univ.filter fun e : F => (e : E) ∈ A
    let B' : Finset F := Finset.univ.filter fun e : F => (e : E) ∈ B
    have hdisj' : Disjoint A' B' := by
      rw [Finset.disjoint_left]
      intro e heA heB
      exact Finset.disjoint_left.mp hAB (Finset.mem_filter.mp heA).2 (Finset.mem_filter.mp heB).2
    have hμF_eq : (fun S : Finset F => (μ {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal) = p F :=
      funext (hμ_cyl F)
    have hnc := neg_corr_of_stronglyRayleigh (hwin F).2 A' B' hdisj'
    change (∑ S : Finset F with A' ∪ B' ⊆ S, p F S) ≤
        (∑ S : Finset F with A' ⊆ S, p F S) * (∑ S : Finset F with B' ⊆ S, p F S) at hnc
    rw [← hμF_eq] at hnc
    have hfilt_eq : ∀ (R : Finset E) (hRF : R ⊆ F),
        (Finset.univ.filter fun S : Finset F => (Finset.univ.filter fun e : F => (e : E) ∈ R) ⊆ S) =
          (Finset.univ.filter fun S : Finset F => ∀ e : F, (e : E) ∈ R → e ∈ S) := by
      intro R _
      ext S
      simp [Finset.subset_iff]
    have hAB_eq : A' ∪ B' = Finset.univ.filter fun e : F => (e : E) ∈ A ∪ B := by
      ext e; simp [A', B', Finset.mem_union.mp e.2]
    rw [measure_inclusion_eq_sum_marginal μ F (A ∪ B) Finset.Subset.rfl,
      measure_inclusion_eq_sum_marginal μ F A Finset.subset_union_left,
      measure_inclusion_eq_sum_marginal μ F B Finset.subset_union_right,
      ← hfilt_eq (A ∪ B) Finset.Subset.rfl, ← hfilt_eq A Finset.subset_union_left,
      ← hfilt_eq B Finset.subset_union_right, ← hAB_eq]
    exact hnc

/-- **Part 2 Main Theorem (Countable `E, ι`, Lyons ICM 2014, §2.5, `arXiv:1406.2707`):** -/
theorem lyons_1406_dpp_mixture_countable_strongly_rayleigh_impl
    {E ι : Type*} [Countable E] [DecidableEq E] [Countable ι] [DecidableEq ι]
    (v : ι → lp (fun _ : E => ℂ) 2) (hv : Orthonormal ℂ v)
    (D : ι → ι → ℂ)
    (hD : ∀ J : Finset ι,
      (Matrix.of fun i j : J => D i j).PosSemidef ∧
      (1 - Matrix.of fun i j : J => D i j).PosSemidef)
    (ν : Measure (ι → Bool)) (hν : IsDetProbMeas D ν)
    (pH : (ι → Bool) → Measure (E → Bool))
    (hpH : ∀ ω, IsDetProbMeas
      (fun e f => inner ℂ (lp.single 2 e (1 : ℂ))
        (((Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure).starProjection
          (lp.single 2 f (1 : ℂ))))
      (pH ω)) :
    ∃ μ : Measure (E → Bool),
      IsProbabilityMeasure μ ∧
      (∀ (F : Finset E) (S : Finset F),
        (μ {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal =
          ∫ ω, (pH ω {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal ∂ν) ∧
      (∀ F : Finset E,
        let μF : Finset F → ℝ := fun S => (μ {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal
        IsStronglyRayleigh μF ∧
        (∀ i j : F, i ≠ j → ∀ x : F → ℝ,
          eval x (genPoly μF) * eval x (pderiv i (pderiv j (genPoly μF))) ≤
            eval x (pderiv i (genPoly μF)) * eval x (pderiv j (genPoly μF)))) ∧
      (∀ A B : Finset E, Disjoint A B →
        (μ {σ | ∀ e ∈ A ∪ B, σ e = true}).toReal ≤
          (μ {σ | ∀ e ∈ A, σ e = true}).toReal * (μ {σ | ∀ e ∈ B, σ e = true}).toReal) := by
  have : IsProbabilityMeasure ν := hν.1
  exact lyons_1406_sr_mixture_countable_strongly_rayleigh_impl v hv ν
    (fun J => isStronglyRayleigh_of_isDetProb (hD J).1 (isDetProb_marginal_of_isDetProbMeas hν J))
    pH hpH

/-! ### Section 5: Countably Infinite `E = ℕ` Lift of Part 1 Counterexample -/

/-- Orthonormal basis vectors of `ℓ²(ℕ)` extending `U_ce` on `{0, 1, 2, 3}` by `δ_k` for `k ≥ 4`. -/
private noncomputable def bVec_nat (k : ℕ) : lp (fun _ : ℕ => ℂ) 2 :=
  if hk : k < 4 then
    ∑ i : Fin 4, U_ce i ⟨k, hk⟩ • lp.single 2 (i : ℕ) (1 : ℂ)
  else
    lp.single 2 k (1 : ℂ)

private lemma bVec_nat_apply (k n : ℕ) :
    (bVec_nat k : ℕ → ℂ) n =
      if hk : k < 4 then
        if hn : n < 4 then U_ce ⟨n, hn⟩ ⟨k, hk⟩ else 0
      else
        if n = k then 1 else 0 := by
  by_cases hk : k < 4
  · simp only [bVec_nat, hk, ↓reduceDIte, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, lp.single_apply]
    by_cases hn : n < 4
    · simp only [hn, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin 4)]
      · simp
      · intro i _ hi
        have hne : n ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hn, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : n ≠ (i : ℕ) := fun h => hn (h ▸ i.2)
      simp [hne]
  · simp only [bVec_nat, hk, ↓reduceDIte, lp.single_apply]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [hnk]

private lemma orthonormal_bVec_nat : Orthonormal ℂ bVec_nat := by
  rw [orthonormal_iff_ite]
  intro k₁ k₂
  by_cases h1 : k₁ < 4 <;> by_cases h2 : k₂ < 4
  · simp only [bVec_nat, h1, h2, ↓reduceDIte, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right]
    have hsum : (∑ j : Fin 4, U_ce j ⟨k₂, h2⟩ * ∑ i : Fin 4,
        (starRingEnd ℂ) (U_ce i ⟨k₁, h1⟩) *
          inner ℂ (lp.single 2 (i : ℕ) (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2)
            (lp.single 2 (j : ℕ) (1 : ℂ))) =
        (U_ceᴴ * U_ce) ⟨k₁, h1⟩ ⟨k₂, h2⟩ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hij
        have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
        simp [lp.inner_single_left, lp.single_apply, hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum, U_ce_unitary]
    by_cases heq : k₁ = k₂
    · subst heq; simp
    · have hne : (⟨k₁, h1⟩ : Fin 4) ≠ ⟨k₂, h2⟩ := fun h => heq (congrArg Fin.val h)
      simp [heq, hne]
  · have hne : k₁ ≠ k₂ := by omega
    simp only [bVec_nat, h1, h2, ↓reduceDIte, sum_inner, inner_smul_left, hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnik : (k₂ : ℕ) ≠ (i : ℕ) := by omega
    simp [lp.inner_single_left, lp.single_apply, hnik]
  · have hne : k₁ ≠ k₂ := by omega
    simp only [bVec_nat, h1, h2, ↓reduceDIte, inner_sum, inner_smul_right, hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnkj : (j : ℕ) ≠ k₁ := by omega
    simp [lp.inner_single_left, lp.single_apply, hnkj]
  · simp only [bVec_nat, h1, h2, ↓reduceDIte, lp.inner_single_left, lp.single_apply]
    by_cases heq : k₁ = k₂
    · subst heq; simp
    · simp [heq]

private lemma span_bVec_nat_dense :
    (Submodule.span ℂ (Set.range bVec_nat)).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  rw [eq_bot_iff]
  intro x hx
  have horth_b : ∀ k : ℕ, inner ℂ (bVec_nat k) x = 0 := by
    intro k
    have hmem : bVec_nat k ∈ (Submodule.span ℂ (Set.range bVec_nat)).topologicalClosure :=
      subset_closure (Submodule.subset_span ⟨k, rfl⟩)
    rw [Submodule.mem_orthogonal] at hx
    exact hx (bVec_nat k) hmem
  have horth_single : ∀ n : ℕ, inner ℂ (lp.single 2 n (1 : ℂ)) x = 0 := by
    intro n
    by_cases hn : n < 4
    · have hlin : (lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) =
          ∑ k : Fin 4, star (U_ce ⟨n, hn⟩ k) • bVec_nat k.1 := by
        ext m
        simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          bVec_nat_apply, Fin.is_lt, ↓reduceDIte, lp.single_apply]
        by_cases hm : m < 4
        · simp only [hm, ↓reduceDIte]
          have h1 : (∑ k : Fin 4, star (U_ce ⟨n, hn⟩ k) * U_ce ⟨m, hm⟩ k) =
              (U_ce * U_ceᴴ) ⟨m, hm⟩ ⟨n, hn⟩ := by
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
          rw [h1, U_ce_mul_conjTranspose]
          by_cases hmn : m = n
          · subst hmn; simp
          · have hne : (⟨m, hm⟩ : Fin 4) ≠ ⟨n, hn⟩ := fun h => hmn (congrArg Fin.val h)
            simp [hmn, hne]
        · simp only [hm, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
          have hnm : n ≠ m := by omega
          simp [hnm]
      rw [hlin, sum_inner]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [inner_smul_left, horth_b k.1, mul_zero]
    · simpa [bVec_nat, hn] using horth_b n
  ext n
  have h0 := horth_single n
  simpa [lp.inner_single_left] using h0

/-- Padding `D_ce` on `{0, 1, 2, 3}` with `0` on `k ≥ 4`. -/
private noncomputable def D_nat (i j : ℕ) : ℂ :=
  if hi : i < 4 then if hj : j < 4 then D_ce ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

private lemma D_nat_posSemidef_and_le_one (J : Finset ℕ) :
    (Matrix.of fun i j : J => D_nat i j).PosSemidef ∧
    (1 - Matrix.of fun i j : J => D_nat i j).PosSemidef := by
  let M : Matrix J J ℂ := Matrix.of fun i j : J => D_nat i j
  have hM_herm : M.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, M, Matrix.of_apply, D_nat]
    by_cases hi : (i : ℕ) < 4 <;> by_cases hj : (j : ℕ) < 4
    · simp only [hi, hj, ↓reduceDIte]
      have h := congrFun (congrFun D_ce_posSemidef.1.eq ⟨i.1, hi⟩) ⟨j.1, hj⟩
      simpa [Matrix.conjTranspose_apply] using h
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  have hquad : ∀ x : J → ℂ,
      let y : Fin 4 → ℂ := fun k => if hk : (k : ℕ) ∈ J then x ⟨k, hk⟩ else 0
      star x ⬝ᵥ (M *ᵥ x) = star y ⬝ᵥ (D_ce *ᵥ y) ∧
      star x ⬝ᵥ ((1 - M) *ᵥ x) =
        star y ⬝ᵥ ((1 - D_ce) *ᵥ y) +
          ∑ i ∈ Finset.univ.filter (fun i : J => ¬ ((i : ℕ) < 4)), ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
    intro x y
    have hDM : star x ⬝ᵥ (M *ᵥ x) = star y ⬝ᵥ (D_ce *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, M, Matrix.of_apply, D_nat, Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : J => (i : ℕ) < 4)]
      have hz1 : (∑ i ∈ Finset.univ.filter (fun i : J => ¬ (i : ℕ) < 4),
          ∑ j : J, star (x i) * ((if hi : (i : ℕ) < 4 then
            if hj : (j : ℕ) < 4 then D_ce ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0) * x j)) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
          have hnot : ¬ (i : ℕ) < 4 := (Finset.mem_filter.mp hi).2
          simp [hnot]
      rw [hz1, add_zero]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k : Fin 4 => (k : ℕ) ∈ J)]
      have hz2 : (∑ k ∈ Finset.univ.filter (fun k : Fin 4 => (k : ℕ) ∉ J),
          ∑ l : Fin 4, star (y k) * (D_ce k l * y l)) = 0 :=
        Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l _ => by
          have hnot : (k : ℕ) ∉ J := (Finset.mem_filter.mp hk).2
          simp [y, hnot]
      rw [hz2, add_zero]
      refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
        (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
        (fun k₁ _ k₂ _ hEq => Fin.ext (congrArg Subtype.val hEq))
        (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun k hk => ?_)
      have hkJ : (k : ℕ) ∈ J := (Finset.mem_filter.mp hk).2
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun l : Fin 4 => (l : ℕ) ∈ J)]
      have hz3 : (∑ l ∈ Finset.univ.filter (fun l : Fin 4 => (l : ℕ) ∉ J),
          star (y k) * (D_ce k l * y l)) = 0 :=
        Finset.sum_eq_zero fun l hl => by simp [y, (Finset.mem_filter.mp hl).2]
      rw [hz3, add_zero]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : J => (j : ℕ) < 4)]
      have hz4 : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ (j : ℕ) < 4),
          star (x ⟨k.1, hkJ⟩) * ((if hi : (k : ℕ) < 4 then
            if hj : (j : ℕ) < 4 then D_ce ⟨k.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0) * x j)) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      rw [hz4, add_zero]
      symm
      refine Finset.sum_bij (fun l hl => ⟨l.1, (Finset.mem_filter.mp hl).2⟩)
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
        (fun l₁ _ l₂ _ hEq => Fin.ext (congrArg Subtype.val hEq))
        (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun l hl => by
          have hlJ : (l : ℕ) ∈ J := (Finset.mem_filter.mp hl).2
          simp [y, hkJ, hlJ])
    have hnorm_split : star x ⬝ᵥ x =
        star y ⬝ᵥ y +
          ∑ i ∈ Finset.univ.filter (fun i : J => ¬ ((i : ℕ) < 4)), ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : J => (i : ℕ) < 4)]
      congr 1
      · symm
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k : Fin 4 => (k : ℕ) ∈ J)]
        have hz : (∑ k ∈ Finset.univ.filter (fun k : Fin 4 => (k : ℕ) ∉ J), star (y k) * y k) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [y, (Finset.mem_filter.mp hk).2]
        rw [hz, add_zero]
        refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
          (fun k₁ _ k₂ _ hEq => Fin.ext (congrArg Subtype.val hEq))
          (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
          (fun k hk => by simp [y, (Finset.mem_filter.mp hk).2])
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    refine ⟨hDM, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hnorm_split, hDM]
    ring
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun x => ?_⟩
    rw [(hquad x).1]
    exact D_ce_posSemidef.dotProduct_mulVec_nonneg _
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub hM_herm, fun x => ?_⟩
    rw [(hquad x).2]
    refine add_nonneg (one_sub_D_ce_posSemidef.dotProduct_mulVec_nonneg _) ?_
    rw [← Complex.ofReal_sum]
    exact_mod_cast Finset.sum_nonneg fun i _ => sq_nonneg ‖x i‖

/-- **Part 1 Main Theorem (Countably Infinite `E = ℕ`, Lyons ICM 2014, §2.5):**
Lifts the `Fin 4` rational counterexample `(U_ce, D_ce)` to a complete orthonormal basis `b` of
`ℓ²(ℕ)` and positive contraction `0 ≤ D_nat ≤ I`, refuting every kernel `Q : ℕ → ℕ → ℂ`. -/
theorem lyons_1406_dpp_mixture_countable_not_determinantal_impl :
    ∃ (b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2))
      (D : ℕ → ℕ → ℂ) (ν : Measure (ℕ → Bool))
      (pH : (ℕ → Bool) → Measure (ℕ → Bool)) (μ : Measure (ℕ → Bool)),
      (∀ J : Finset ℕ,
        (Matrix.of fun i j : J => D i j).PosSemidef ∧
        (1 - Matrix.of fun i j : J => D i j).PosSemidef) ∧
      IsDetProbMeas D ν ∧
      (∀ ω, IsDetProbMeas
        (fun e f => inner ℂ (lp.single 2 e (1 : ℂ))
          (((Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = b k}).topologicalClosure).starProjection
            (lp.single 2 f (1 : ℂ))))
        (pH ω)) ∧
      IsProbabilityMeasure μ ∧
      (∀ (F : Finset ℕ) (S : Finset F),
        (μ {σ | ∀ e : F, σ (e : ℕ) = decide (e ∈ S)}).toReal =
          ∫ ω, (pH ω {σ | ∀ e : F, σ (e : ℕ) = decide (e ∈ S)}).toReal ∂ν) ∧
      ∀ Q : ℕ → ℕ → ℂ, ¬ IsDetProbMeas Q μ := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) :=
    HilbertBasis.mk orthonormal_bVec_nat span_bVec_nat_dense.ge
  have hb_coe : ∀ k : ℕ, b k = bVec_nat k := fun k => by simp [b]
  obtain ⟨ν, hν⟩ := exists_isDetProbMeas_impl D_nat D_nat_posSemidef_and_le_one
  have : IsProbabilityMeasure ν := hν.1
  have hex_pH : ∀ ω : ℕ → Bool, ∃ m : Measure (ℕ → Bool), IsDetProbMeas (projKernel b ω) m :=
    fun ω => exists_isDetProbMeas_impl (projKernel b ω) (projKernel_posSemidef_and_le_one b ω)
  choose pH hpH using hex_pH
  obtain ⟨μ, hμ_prob, hμ_cyl, _, _⟩ :=
    lyons_1406_dpp_mixture_countable_strongly_rayleigh_impl b b.orthonormal D_nat
      D_nat_posSemidef_and_le_one ν hν pH hpH
  refine ⟨b, D_nat, ν, pH, μ, D_nat_posSemidef_and_le_one, hν, hpH, hμ_prob, hμ_cyl, ?_⟩
  intro Q hQ
  let F4 : Finset ℕ := Finset.range 4
  let e4 : Fin 4 ≃ F4 :=
    { toFun := fun i => ⟨i.1, Finset.mem_range.mpr i.2⟩
      invFun := fun x => ⟨x.1, Finset.mem_range.mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let lift4 : Finset (Fin 4) ≃ Finset F4 :=
    { toFun := fun S => S.map e4.toEmbedding
      invFun := fun S => S.map e4.symm.toEmbedding
      left_inv := fun S => by ext x; simp
      right_inv := fun S => by ext x; simp }
  -- Helper: transporting `IsDetProb` on `F4` along `e4 : Fin 4 ≃ F4`.
  have htrans : ∀ (M : ℕ → ℕ → ℂ) (m : Measure (ℕ → Bool)), IsDetProbMeas M m →
      IsDetProb (Matrix.of fun i j : Fin 4 => M i.1 j.1)
        (fun S : Finset (Fin 4) =>
          (m {σ | ∀ e : F4, σ (e : ℕ) = decide (e ∈ lift4 S)}).toReal) := by
    intro M m hm
    have hmarg := isDetProb_marginal_of_isDetProbMeas hm F4
    refine ⟨fun S => hmarg.1 (lift4 S), fun R => ?_⟩
    have hsum_eq : (∑ S : Finset (Fin 4) with R ⊆ S,
        ((m {σ | ∀ e : F4, σ (e : ℕ) = decide (e ∈ lift4 S)}).toReal : ℂ)) =
        ∑ T : Finset F4 with lift4 R ⊆ T,
          ((m {σ | ∀ e : F4, σ (e : ℕ) = decide (e ∈ T)}).toReal : ℂ) := by
      refine Finset.sum_bij (fun S _ => lift4 S)
        (fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.map_subset_map.mpr (Finset.mem_filter.mp hS).2⟩)
        (fun S₁ _ S₂ _ hEq => lift4.injective hEq)
        (fun T hT => ⟨lift4.symm T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          intro x hx
          have hmem : e4 x ∈ T := (Finset.mem_filter.mp hT).2 (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
          exact Finset.mem_map.mpr ⟨e4 x, hmem, e4.symm_apply_apply x⟩⟩, lift4.apply_symm_apply T⟩)
        (fun _ _ => rfl)
    rw [hsum_eq, hmarg.2 (lift4 R)]
    let eR : R ≃ lift4 R :=
      { toFun := fun x => ⟨e4 x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨e4.symm y.1, by
          rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
          have : e4.symm y.1 = x := by rw [← hxy]; exact e4.symm_apply_apply x
          rwa [this]⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (e4.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (e4.apply_symm_apply y) }
    rw [← Matrix.det_submatrix_equiv_self eR]
    congr 1
  -- Show `ν`-a.e. `ω` vanishes on `k ≥ 4`.
  have hae_zero : ∀ᵐ ω ∂ν, ∀ k : ℕ, 4 ≤ k → ω k = false := by
    let Bad : Set (ℕ → Bool) := ⋃ k : {k : ℕ // 4 ≤ k}, {ω : ℕ → Bool | ω k.1 = true}
    have hBad_null : ν Bad = 0 := by
      refine measure_iUnion_null fun k => ?_
      have hdet := hν.2 {k.1}
      have hset : {ω : ℕ → Bool | ∀ e ∈ ({k.1} : Finset ℕ), ω e = true} =
          {ω : ℕ → Bool | ω k.1 = true} := by ext ω; simp
      rw [hset] at hdet
      have hdet0 : (Matrix.of fun i j : ({k.1} : Finset ℕ) => D_nat i j).det = 0 := by
        let e1 : Fin 1 ≃ ({k.1} : Finset ℕ) :=
          { toFun := fun _ => ⟨k.1, Finset.mem_singleton_self k.1⟩
            invFun := fun _ => 0
            left_inv := fun x => by fin_cases x; rfl
            right_inv := fun ⟨x, hx⟩ => by rw [Finset.mem_singleton] at hx; subst hx; rfl }
        rw [← Matrix.det_submatrix_equiv_self e1]
        have hk4 : ¬ (k.1 < 4) := by omega
        simp [e1, D_nat, hk4]
      rw [hdet0] at hdet
      have hreal0 : (ν {ω : ℕ → Bool | ω k.1 = true}).toReal = 0 := Complex.ofReal_injective hdet
      exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top ν _)
    have hcompl : Badᶜ ∈ ae ν := mem_ae_iff.mpr (by simpa using hBad_null)
    filter_upwards [hcompl] with ω hω k hk
    have hnt : ω k ≠ true := fun ht => hω (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, ht⟩)
    cases h : ω k
    · rfl
    · exact (hnt h).elim
  -- Finite `Fin 4` counterparts `pD4` and `pH4`.
  let pD4 : Finset (Fin 4) → ℝ := fun K =>
    (ν {ω | ∀ e : F4, ω (e : ℕ) = decide (e ∈ lift4 K)}).toReal
  have hpD4 : IsDetProb D_ce pD4 := by
    have h := htrans D_nat ν hν
    have hD_eq : (Matrix.of fun i j : Fin 4 => D_nat i.1 j.1) = D_ce := by
      ext i j; simp [D_nat]
    rwa [hD_eq] at h
  have hex_pH4 : ∀ K : Finset (Fin 4), ∃ p : Finset (Fin 4) → ℝ, IsDetProb (projMat_ce K) p :=
    fun K => exists_isDetProb_impl (projMat_ce K) (projMat_ce_posSemidef K)
      (one_sub_projMat_ce_posSemidef K)
  choose pH4 hpH4 using hex_pH4
  -- Identify `(pH ω cyl_{F4, lift4 S}).toReal = pH4 (K ω) S` for `ν`-a.e. `ω`.
  have hae_pH : ∀ S : Finset (Fin 4),
      (fun ω => (pH ω {σ | ∀ e : F4, σ (e : ℕ) = decide (e ∈ lift4 S)}).toReal) =ᵐ[ν]
      fun ω => ∑ K : Finset (Fin 4),
        ({ω' : ℕ → Bool | ∀ e : F4, ω' (e : ℕ) = decide (e ∈ lift4 K)}).indicator
          (fun _ => pH4 K S) ω := by
    intro S
    filter_upwards [hae_zero] with ω hω
    let K₀ : Finset (Fin 4) := Finset.univ.filter fun k : Fin 4 => ω k.1 = true
    have hker : (Matrix.of fun i j : Fin 4 => projKernel b ω i.1 j.1) = projMat_ce K₀ := by
      ext i j
      simp only [Matrix.of_apply, projKernel_eq_tsum b b.orthonormal, projMat_ce_apply]
      rw [tsum_eq_sum (s := Finset.range 4)]
      · rw [Fin.sum_univ_four]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          hb_coe, bVec_nat_apply, K₀, Finset.mem_filter, Finset.mem_univ, true_and]
        norm_num
        simp only [← Complex.star_def, star_U_ce]
      · intro k hk
        have hk4 : 4 ≤ k := by simpa [Finset.mem_range] using hk
        simp [hω k hk4]
    have hdet_ω : IsDetProb (projMat_ce K₀)
        (fun T : Finset (Fin 4) => (pH ω {σ | ∀ e : F4, σ (e : ℕ) = decide (e ∈ lift4 T)}).toReal) := by
      rw [← hker]
      exact htrans (projKernel b ω) (pH ω) (hpH ω)
    have huniq := congrFun (isDetProb_unique hdet_ω (hpH4 K₀)) S
    rw [huniq]
    symm
    rw [Finset.sum_eq_single K₀]
    · have hmem : ω ∈ {ω' : ℕ → Bool | ∀ e : F4, ω' (e : ℕ) = decide (e ∈ lift4 K₀)} := by
        intro e
        have he : (e : ℕ) < 4 := Finset.mem_range.mp e.2
        have : e ∈ lift4 K₀ ↔ ω e.1 = true := by
          simp only [lift4, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply, e4,
            K₀, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk, hke⟩; rw [← congrArg Subtype.val hke]; exact hk
          · intro h; exact ⟨⟨e.1, he⟩, h, rfl⟩
        simp [this]
      rw [Set.indicator_of_mem hmem]
    · intro K _ hKne
      have hnot : ω ∉ {ω' : ℕ → Bool | ∀ e : F4, ω' (e : ℕ) = decide (e ∈ lift4 K)} := by
        intro hmem
        apply hKne
        ext k
        have hk : ω (k : ℕ) = decide (e4 k ∈ lift4 K) := hmem (e4 k)
        have hiff : e4 k ∈ lift4 K ↔ k ∈ K := by simp [lift4]
        simp only [K₀, Finset.mem_filter, Finset.mem_univ, true_and, hk, decide_eq_true_eq, hiff]
      rw [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ K₀) h
  -- Compute the `F4`-marginal of `μ` and contradict `not_isDetProb_ce_mixture`.
  let μ4 : Finset (Fin 4) → ℝ := fun S =>
    (μ {σ | ∀ e : F4, σ (e : ℕ) = decide (e ∈ lift4 S)}).toReal
  have hμ4_eq : μ4 = fun S => ∑ K : Finset (Fin 4), pD4 K * pH4 K S := by
    ext S
    change (μ {σ | ∀ e : F4, σ (e : ℕ) = decide (e ∈ lift4 S)}).toReal = _
    rw [hμ_cyl F4 (lift4 S), integral_congr_ae (hae_pH S)]
    rw [integral_finsetSum Finset.univ fun K _ =>
      (integrable_const _).indicator (measurableSet_cyl_finset F4 (lift4 K))]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [integral_indicator_const _ (measurableSet_cyl_finset F4 (lift4 K)), Measure.real, smul_eq_mul]
  let Q4 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j : Fin 4 => Q i.1 j.1
  have hQ4 : IsDetProb Q4 μ4 := htrans Q μ hQ
  rw [hμ4_eq] at hQ4
  exact not_isDetProb_ce_mixture pD4 hpD4 pH4 hpH4 Q4 hQ4

end Lyons1406DppMixture
