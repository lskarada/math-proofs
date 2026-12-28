module

public import Lyons1406DppMixture.Defs
public import Lyons1406DppMixture.Determinant
public import Lyons1406DppMixture.Part1Counterexample
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Tactic.Ring

/-!
# Kolmogorov Extension for Determinantal and Mixture Measures on `E → Bool`

Provides:
- `boolEquivFinset` and `finMeasure`: finite discrete probability measures on `F → Bool`.
- `exists_projectiveLimit_of_marginals`: builds a probability measure `μ : Measure (E → Bool)`
  from any consistent family of finite-window probability mass functions `p : ∀ F, Finset F → ℝ`
  via `MeasureTheory.projectiveLimit`.
- `exists_isDetProbMeas_impl`: Macchi–Soshnikov–Lyons existence of determinantal probability
  measures `IsDetProbMeas K ν` on `E → Bool` for every positive contraction `0 ≤ K ≤ I`.
- `isDetProb_marginal_of_isDetProbMeas`: finite-window marginal of `IsDetProbMeas K ν` satisfies
  `IsDetProb (K|_F)`.
- `measure_inclusion_eq_sum_marginal`: relates inclusion events `{σ | ∀ e ∈ R, σ e = true}` to
  sums over finite-window cylinder probabilities for any `R ⊆ F`.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ComplexOrder ENNReal

namespace Lyons1406DppMixture

/-- Equivalence between Boolean configurations `F → Bool` and subsets `Finset F`. -/
def boolEquivFinset {E : Type*} [DecidableEq E] (F : Finset E) : (F → Bool) ≃ Finset F where
  toFun σ := Finset.univ.filter fun e : F => σ e = true
  invFun S := fun e : F => decide (e ∈ S)
  left_inv σ := by ext e; simp
  right_inv S := by ext e; simp

lemma measurableSet_cyl_finset {E : Type*} [DecidableEq E] (F : Finset E) (S : Finset F) :
    MeasurableSet {σ : E → Bool | ∀ e : F, σ (e : E) = decide (e ∈ S)} := by
  have heq : {σ : E → Bool | ∀ e : F, σ (e : E) = decide (e ∈ S)} =
      ⋂ e : F, (fun σ : E → Bool => σ (e : E)) ⁻¹' {decide (e ∈ S)} := by
    ext σ; simp
  rw [heq]
  exact MeasurableSet.iInter fun e =>
    (measurable_pi_apply (e : E)) (MeasurableSet.singleton _)

lemma measurableSet_inclusion {E : Type*} [DecidableEq E] (R : Finset E) :
    MeasurableSet {σ : E → Bool | ∀ e ∈ R, σ e = true} := by
  have heq : {σ : E → Bool | ∀ e ∈ R, σ e = true} =
      ⋂ e ∈ R, (fun σ : E → Bool => σ e) ⁻¹' {true} := by
    ext σ; simp
  rw [heq]
  exact Finset.measurableSet_biInter R fun e _ =>
    (measurable_pi_apply e) (MeasurableSet.singleton true)

/-- Relating an inclusion event `{σ | ∀ e ∈ R, σ e = true}` to the finite disjoint union of
cylinder events on any containing finite window `F` (`R ⊆ F`). -/
lemma measure_inclusion_eq_sum_marginal {E : Type*} [DecidableEq E]
    (μ : Measure (E → Bool)) [IsProbabilityMeasure μ]
    (F R : Finset E) (hRF : R ⊆ F) :
    (μ {σ | ∀ e ∈ R, σ e = true}).toReal =
      ∑ S : Finset F with (∀ e : F, (e : E) ∈ R → e ∈ S),
        (μ {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal := by
  let A : Finset (Finset F) := Finset.univ.filter fun S : Finset F => ∀ e : F, (e : E) ∈ R → e ∈ S
  have hunion : {σ : E → Bool | ∀ e ∈ R, σ e = true} =
      ⋃ S ∈ A, {σ : E → Bool | ∀ e : F, σ (e : E) = decide (e ∈ S)} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hR
      refine ⟨Finset.univ.filter fun e : F => σ (e : E) = true, ?_, ?_⟩
      · intro e he; simp [hR (e : E) he]
      · intro e; simp
    · rintro ⟨S, hS, hσ⟩ e he
      have heF : e ∈ F := hRF he
      have h1 := hσ ⟨e, heF⟩
      have h2 : (⟨e, heF⟩ : F) ∈ S := hS ⟨e, heF⟩ he
      simpa [h2] using h1
  have hdisj : Set.PairwiseDisjoint (A : Set (Finset F))
      (fun S => {σ : E → Bool | ∀ e : F, σ (e : E) = decide (e ∈ S)}) := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro σ h1 h2
    apply hne
    ext e
    have he := (h1 e).symm.trans (h2 e)
    simpa [decide_eq_decide] using he
  rw [hunion, measure_biUnion_finset hdisj (fun S _ => measurableSet_cyl_finset F S),
    ENNReal.toReal_sum (fun S _ => measure_ne_top μ _)]

/-- Every finite-window marginal of `IsDetProbMeas K ν` satisfies `IsDetProb (K|_F)`. -/
theorem isDetProb_marginal_of_isDetProbMeas {E : Type*} [DecidableEq E]
    {K : E → E → ℂ} {ν : Measure (E → Bool)} (hν : IsDetProbMeas K ν) (F : Finset E) :
    IsDetProb (Matrix.of fun i j : F => K i j)
      (fun S : Finset F => (ν {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal) := by
  have : IsProbabilityMeasure ν := hν.1
  refine ⟨fun _ => ENNReal.toReal_nonneg, fun R => ?_⟩
  let R' : Finset E := R.map ⟨Subtype.val, Subtype.val_injective⟩
  have hR'F : R' ⊆ F := by
    intro e he
    rcases Finset.mem_map.mp he with ⟨x, _, rfl⟩
    exact x.2
  have hfilter : (Finset.univ.filter fun S : Finset F => R ⊆ S) =
      (Finset.univ.filter fun S : Finset F => ∀ e : F, (e : E) ∈ R' → e ∈ S) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, R', Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro hS e ⟨x, hx, hxe⟩
      have : x = e := Subtype.ext hxe
      subst this; exact hS hx
    · intro hS x hx
      exact hS x ⟨x, hx, rfl⟩
  have hsum_real : (∑ S : Finset F with R ⊆ S,
      (ν {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal) =
      (ν {σ | ∀ e ∈ R', σ e = true}).toReal := by
    rw [measure_inclusion_eq_sum_marginal ν F R' hR'F, ← hfilter]
  have hcast : (∑ S : Finset F with R ⊆ S,
      ((ν {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal : ℂ)) =
      ((ν {σ | ∀ e ∈ R', σ e = true}).toReal : ℂ) := by
    rw [← Complex.ofReal_sum, hsum_real]
  rw [hcast, hν.2 R']
  let e : R ≃ R' :=
    { toFun := fun x => ⟨(x.1 : E), Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y =>
        ⟨⟨y.1, hR'F y.2⟩, by
          rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
          have : x = ⟨y.1, hR'F y.2⟩ := Subtype.ext hxy
          rwa [← this]⟩
      left_inv := fun ⟨x, hx⟩ => rfl
      right_inv := fun ⟨y, hy⟩ => rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1

/-- Finite discrete measure on `F → Bool` with mass `p S` at configuration `decide (· ∈ S)`. -/
noncomputable def finMeasure {E : Type*} [DecidableEq E] (F : Finset E) (p : Finset F → ℝ) :
    Measure (F → Bool) :=
  Measure.sum fun σ : F → Bool => ENNReal.ofReal (p (boolEquivFinset F σ)) • Measure.dirac σ

lemma finMeasure_apply {E : Type*} [DecidableEq E] (F : Finset E) (p : Finset F → ℝ)
    (s : Set (F → Bool)) (hs : MeasurableSet s) :
    finMeasure F p s =
      ∑ σ : F → Bool, s.indicator (fun σ => ENNReal.ofReal (p (boolEquivFinset F σ))) σ := by
  classical
  rw [finMeasure, Measure.sum_apply_of_countable, tsum_fintype]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_apply, Measure.dirac_apply' σ hs, smul_eq_mul, Set.indicator_apply,
    Set.indicator_apply]
  split_ifs <;> simp

lemma finMeasure_singleton {E : Type*} [DecidableEq E] (F : Finset E) (p : Finset F → ℝ)
    (σ : F → Bool) :
    finMeasure F p {σ} = ENNReal.ofReal (p (boolEquivFinset F σ)) := by
  rw [finMeasure_apply F p {σ} (MeasurableSet.singleton σ)]
  simp [Set.indicator_apply]

lemma isProbabilityMeasure_finMeasure {E : Type*} [DecidableEq E] (F : Finset E)
    (p : Finset F → ℝ) (hnn : ∀ S, 0 ≤ p S) (hsum : ∑ S : Finset F, p S = 1) :
    IsProbabilityMeasure (finMeasure F p) := by
  constructor
  rw [finMeasure_apply F p Set.univ MeasurableSet.univ]
  simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => hnn _)]
  have heq : (∑ σ : F → Bool, p (boolEquivFinset F σ)) = ∑ S : Finset F, p S :=
    Fintype.sum_equiv (boolEquivFinset F) _ _ fun _ => rfl
  rw [heq, hsum, ENNReal.ofReal_one]

/-- **Projective-limit constructor from finite-window mass functions:**
Given nonnegative normalized finite-window probability mass functions `p F : Finset F → ℝ`
that are consistent under restriction `Finset.restrict₂`, Kolmogorov extension yields a
probability measure `μ : Measure (E → Bool)` realizing all finite-window cylinder probabilities. -/
theorem exists_projectiveLimit_of_marginals {E : Type*} [DecidableEq E]
    (p : ∀ F : Finset E, Finset F → ℝ)
    (hnn : ∀ (F : Finset E) (S : Finset F), 0 ≤ p F S)
    (hsum : ∀ F : Finset E, ∑ S : Finset F, p F S = 1)
    (hcons : ∀ (F₁ F₂ : Finset E) (h : F₁ ⊆ F₂) (σ : F₁ → Bool),
      p F₁ (boolEquivFinset F₁ σ) =
        ∑ τ : F₂ → Bool with Finset.restrict₂ (π := fun _ : E => Bool) h τ = σ,
          p F₂ (boolEquivFinset F₂ τ)) :
    ∃ μ : Measure (E → Bool),
      IsProbabilityMeasure μ ∧
      ∀ (F : Finset E) (S : Finset F),
        (μ {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal = p F S := by
  let P : ∀ F : Finset E, Measure (∀ e : F, (fun _ : E => Bool) (e : E)) :=
    fun F => finMeasure F (p F)
  have : ∀ F : Finset E, IsProbabilityMeasure (P F) :=
    fun F => isProbabilityMeasure_finMeasure F (p F) (hnn F) (hsum F)
  have hP : IsProjectiveMeasureFamily (α := fun _ : E => Bool) P := by
    intro I J hJI
    ext s hs
    have hmeas : Measurable (Finset.restrict₂ (π := fun _ : E => Bool) hJI) :=
      .of_eval fun _ => measurable_pi_apply _
    rw [Measure.map_apply hmeas hs, finMeasure_apply J (p J) s hs,
      finMeasure_apply I (p I) (Finset.restrict₂ (π := fun _ : E => Bool) hJI ⁻¹' s) (hmeas hs)]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (I → Bool)))
      (t := (Finset.univ : Finset (J → Bool)))
      (g := Finset.restrict₂ (π := fun _ : E => Bool) hJI)
      (f := fun τ : I → Bool =>
        (Finset.restrict₂ (π := fun _ : E => Bool) hJI ⁻¹' s).indicator
          (fun τ => ENNReal.ofReal (p I (boolEquivFinset I τ))) τ)
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : σ ∈ s
    · rw [Set.indicator_of_mem hσ]
      have hite : (∑ τ ∈ Finset.univ.filter (fun τ : I → Bool =>
            Finset.restrict₂ (π := fun _ : E => Bool) hJI τ = σ),
          (Finset.restrict₂ (π := fun _ : E => Bool) hJI ⁻¹' s).indicator
            (fun τ => ENNReal.ofReal (p I (boolEquivFinset I τ))) τ) =
          ∑ τ ∈ Finset.univ.filter (fun τ : I → Bool =>
            Finset.restrict₂ (π := fun _ : E => Bool) hJI τ = σ),
            ENNReal.ofReal (p I (boolEquivFinset I τ)) := by
        refine Finset.sum_congr rfl fun τ hτ => ?_
        have heq : Finset.restrict₂ (π := fun _ : E => Bool) hJI τ = σ := (Finset.mem_filter.mp hτ).2
        rw [Set.indicator_of_mem (by simpa [heq] using hσ)]
      rw [hite, ← ENNReal.ofReal_sum_of_nonneg (fun τ _ => hnn I _), ← hcons J I hJI σ]
    · rw [Set.indicator_of_notMem hσ]
      symm
      refine Finset.sum_eq_zero fun τ hτ => ?_
      have heq : Finset.restrict₂ (π := fun _ : E => Bool) hJI τ = σ := (Finset.mem_filter.mp hτ).2
      rw [Set.indicator_of_notMem (by simpa [heq] using hσ)]
  let μ : Measure (E → Bool) := projectiveLimit P hP
  have hlim : IsProjectiveLimit μ P := isProjectiveLimit_projectiveLimit hP
  have : IsProbabilityMeasure μ := isProbabilityMeasure_projectiveLimit hP
  refine ⟨μ, this, fun F S => ?_⟩
  let σ₀ : F → Bool := fun e => decide (e ∈ S)
  have hcyl : {σ : E → Bool | ∀ e : F, σ (e : E) = decide (e ∈ S)} =
      cylinder F ({σ₀} : Set (F → Bool)) := by
    ext σ
    simp [cylinder, σ₀, funext_iff]
  rw [hcyl, hlim.measure_cylinder F (MeasurableSet.singleton σ₀)]
  have hbe : boolEquivFinset F σ₀ = S := (boolEquivFinset F).apply_symm_apply S
  rw [show P F {σ₀} = ENNReal.ofReal (p F S) by
    simpa [P, hbe] using finMeasure_singleton F (p F) σ₀]
  exact ENNReal.toReal_ofReal (hnn F S)

/-- **Macchi–Soshnikov–Lyons existence on arbitrary `E` (`exists_isDetProbMeas_impl`):**
Every Hermitian positive contraction `0 ≤ K ≤ I` on `ℓ²(E)` admits a determinantal probability
measure `IsDetProbMeas K ν` on `E → Bool`. -/
theorem exists_isDetProbMeas_impl {E : Type*} [DecidableEq E]
    (K : E → E → ℂ)
    (hK : ∀ F : Finset E,
      (Matrix.of fun i j : F => K i j).PosSemidef ∧
      (1 - Matrix.of fun i j : F => K i j).PosSemidef) :
    ∃ ν : Measure (E → Bool), IsDetProbMeas K ν := by
  have hex : ∀ F : Finset E, ∃ p : Finset F → ℝ, IsDetProb (Matrix.of fun i j : F => K i j) p :=
    fun F => exists_isDetProb_impl (Matrix.of fun i j : F => K i j) (hK F).1 (hK F).2
  choose p hp using hex
  have hnn : ∀ (F : Finset E) (S : Finset F), 0 ≤ p F S := fun F S => (hp F).1 S
  have hsum : ∀ F : Finset E, ∑ S : Finset F, p F S = 1 := fun F => by
    have h0 := (hp F).2 ∅
    simp only [Finset.empty_subset, Finset.filter_true, Matrix.det_isEmpty] at h0
    have : ((∑ S : Finset F, p F S : ℝ) : ℂ) = (1 : ℂ) := by simpa [Complex.ofReal_sum] using h0
    exact_mod_cast this
  have hcons : ∀ (F₁ F₂ : Finset E) (h : F₁ ⊆ F₂) (σ : F₁ → Bool),
      p F₁ (boolEquivFinset F₁ σ) =
        ∑ τ : F₂ → Bool with Finset.restrict₂ (π := fun _ : E => Bool) h τ = σ,
          p F₂ (boolEquivFinset F₂ τ) := by
    intro F₁ F₂ h
    let q : Finset F₁ → ℝ := fun S =>
      ∑ τ : F₂ → Bool with Finset.restrict₂ (π := fun _ : E => Bool) h τ = (boolEquivFinset F₁).symm S,
        p F₂ (boolEquivFinset F₂ τ)
    have hq : IsDetProb (Matrix.of fun i j : F₁ => K i j) q := by
      refine ⟨fun S => Finset.sum_nonneg fun _ _ => hnn F₂ _, fun R => ?_⟩
      let liftR : Finset F₂ := R.map ⟨fun x : F₁ => ⟨x.1, h x.2⟩, fun a b hab =>
        Subtype.ext (congrArg (Subtype.val : F₂ → E) hab)⟩
      have hlhs : (∑ S : Finset F₁ with R ⊆ S, (q S : ℂ)) =
          ∑ T : Finset F₂ with liftR ⊆ T, (p F₂ T : ℂ) := by
        simp only [q, Complex.ofReal_sum]
        have hstep1 : (∑ S ∈ Finset.univ.filter (fun S : Finset F₁ => R ⊆ S),
            ∑ τ ∈ Finset.univ.filter (fun τ : F₂ → Bool =>
              Finset.restrict₂ (π := fun _ : E => Bool) h τ = (boolEquivFinset F₁).symm S),
              (p F₂ (boolEquivFinset F₂ τ) : ℂ)) =
            ∑ τ ∈ Finset.univ.filter (fun τ : F₂ → Bool =>
              R ⊆ boolEquivFinset F₁ (Finset.restrict₂ (π := fun _ : E => Bool) h τ)),
              (p F₂ (boolEquivFinset F₂ τ) : ℂ) := by
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter fun τ : F₂ → Bool =>
              R ⊆ boolEquivFinset F₁ (Finset.restrict₂ (π := fun _ : E => Bool) h τ))
            (t := Finset.univ.filter fun S : Finset F₁ => R ⊆ S)
            (g := fun τ => boolEquivFinset F₁ (Finset.restrict₂ (π := fun _ : E => Bool) h τ))
            (f := fun τ => (p F₂ (boolEquivFinset F₂ τ) : ℂ))
            (fun τ hτ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
              exact hτ)
          rw [← hfib]
          refine Finset.sum_congr rfl fun S hS => ?_
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
          constructor
          · intro hτ
            have heq : boolEquivFinset F₁ (Finset.restrict₂ (π := fun _ : E => Bool) h τ) = S := by
              rw [hτ]; exact (boolEquivFinset F₁).apply_symm_apply S
            exact ⟨by rwa [heq], heq⟩
          · rintro ⟨_, heq⟩
            rw [← heq]; exact ((boolEquivFinset F₁).symm_apply_apply _).symm
        rw [hstep1]
        refine Finset.sum_bij (fun τ _ => boolEquivFinset F₂ τ) ?_ ?_ ?_ ?_
        · intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          intro y hy
          rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
          have hx' := hτ hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2⟩
        · intro τ₁ _ τ₂ _ hEq
          exact (boolEquivFinset F₂).injective hEq
        · intro T hT
          refine ⟨(boolEquivFinset F₂).symm T, ?_, (boolEquivFinset F₂).apply_symm_apply T⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
          intro x hx
          have hmem : (⟨x.1, h x.2⟩ : F₂) ∈ T := hT (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
          simp [boolEquivFinset, Finset.restrict₂, hmem]
        · intro _ _; rfl
      rw [hlhs, (hp F₂).2 liftR]
      let e : R ≃ liftR :=
        { toFun := fun x => ⟨⟨x.1.1, h x.1.2⟩, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y =>
            ⟨⟨y.1.1, by
              rcases Finset.mem_map.mp y.2 with ⟨x, _, hxy⟩
              have : x.1 = y.1.1 := congrArg Subtype.val hxy
              rw [← this]; exact x.2⟩, by
              rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
              have hval : x.1 = y.1.1 := congrArg Subtype.val hxy
              have : x = ⟨y.1.1, by rw [← hval]; exact x.2⟩ := Subtype.ext hval
              rwa [← this]⟩
          left_inv := fun ⟨x, hx⟩ => rfl
          right_inv := fun ⟨y, hy⟩ => rfl }
      rw [← Matrix.det_submatrix_equiv_self e]
      congr 1
    have hpq : p F₁ = q := isDetProb_unique (hp F₁) hq
    intro σ
    have h1 := congrFun hpq (boolEquivFinset F₁ σ)
    simpa [q, (boolEquivFinset F₁).symm_apply_apply σ] using h1
  obtain ⟨ν, hprob, hcyl⟩ := exists_projectiveLimit_of_marginals p hnn hsum hcons
  refine ⟨ν, hprob, fun R => ?_⟩
  have hset : {σ : E → Bool | ∀ e ∈ R, σ e = true} =
      {σ : E → Bool | ∀ e : R, σ (e : E) = decide (e ∈ (Finset.univ : Finset R))} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, decide_true]
    exact ⟨fun h e => h e.1 e.2, fun h e he => h ⟨e, he⟩⟩
  rw [hset, hcyl R Finset.univ]
  have hdet := (hp R).2 Finset.univ
  have hfilt : (Finset.univ.filter fun S : Finset R => Finset.univ ⊆ S) = {Finset.univ} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact Finset.univ_subset_iff
  rw [hfilt, Finset.sum_singleton] at hdet
  rw [hdet]
  let e : (Finset.univ : Finset R) ≃ R :=
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1

end Lyons1406DppMixture
