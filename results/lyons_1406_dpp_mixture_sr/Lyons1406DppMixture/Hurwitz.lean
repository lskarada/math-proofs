module

public import Lyons1406DppMixture.Contraction
public import Lyons1406DppMixture.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Multivariate Hurwitz Closure for Multiaffine Real-Stable Polynomials

Proves closure of `IsStronglyRayleigh` under pointwise limits `μ_N S → μ S` on any finite
ground set `F`, using a purely algebraic bounded-degree univariate Hurwitz theorem via
`IsAlgClosed.splits` (zero contour integrals or Rouché machinery) lifted along complex
affine lines via `mvPoly_exists_uhp_ne_zero` (`Contraction.lean`).
-/

@[expose] public section

open Filter Topology

namespace Lyons1406DppMixture

private lemma norm_multiset_prod_complex (m : Multiset ℂ) : ‖m.prod‖ = (m.map norm).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_le_prod_nonneg {α : Type*} (m : Multiset α) (f g : α → ℝ)
    (hf : ∀ a ∈ m, 0 ≤ f a) (hfg : ∀ a ∈ m, f a ≤ g a) :
    (m.map f).prod ≤ (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have ha0 : 0 ≤ f a := hf a (Multiset.mem_cons_self a s)
      have ha : f a ≤ g a := hfg a (Multiset.mem_cons_self a s)
      have hs0 : 0 ≤ (s.map f).prod := Multiset.prod_nonneg fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
        exact hf b (Multiset.mem_cons_of_mem hb)
      have hs : (s.map f).prod ≤ (s.map g).prod :=
        ih (fun b hb => hf b (Multiset.mem_cons_of_mem hb))
           (fun b hb => hfg b (Multiset.mem_cons_of_mem hb))
      exact mul_le_mul ha hs hs0 (ha0.trans ha)

/-- **Elementary Bounded-Degree Univariate Hurwitz Theorem:**
If `pN N → p` pointwise with `deg(pN N) ≤ d`, `pN N` has no root in `{‖t‖ < δ}`, and
`p(0) = 0`, then `p = 0`. -/
theorem univariate_hurwitz_bounded_deg
    {d : ℕ} {pN : ℕ → Polynomial ℂ} {p : Polynomial ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hdeg : ∀ N, (pN N).natDegree ≤ d)
    (hconv : ∀ t : ℂ, Tendsto (fun N => (pN N).eval t) atTop (𝓝 (p.eval t)))
    (hnozero : ∀ N, ∀ t : ℂ, ‖t‖ < δ → (pN N).eval t ≠ 0)
    (hp0 : p.eval 0 = 0) :
    p = 0 := by
  have hbound : ∀ t : ℂ, ‖t‖ < δ → ∀ N, ‖(pN N).eval t‖ ≤ (2 : ℝ) ^ d * ‖(pN N).eval 0‖ := by
    intro t ht N
    have hsp : (pN N).Splits := IsAlgClosed.splits (pN N)
    have hfac := hsp.eq_prod_roots
    have heval : ∀ z : ℂ, (pN N).eval z =
        (pN N).leadingCoeff * ((pN N).roots.map fun r => z - r).prod := by
      intro z
      conv_lhs => rw [hfac]
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    rw [heval t, heval 0, norm_mul, norm_mul, norm_multiset_prod_complex, norm_multiset_prod_complex]
    have hcard : (pN N).roots.card ≤ d := (Polynomial.card_roots' (pN N)).trans (hdeg N)
    have hmul : (((pN N).roots.map fun r => t - r).map norm).prod ≤
        (2 : ℝ) ^ (pN N).roots.card * (((pN N).roots.map fun r => (0 : ℂ) - r).map norm).prod := by
      have h2prod : (2 : ℝ) ^ (pN N).roots.card = ((pN N).roots.map fun _ => (2 : ℝ)).prod := by
        simp
      rw [h2prod]
      simp only [Multiset.map_map]
      rw [← Multiset.prod_map_mul]
      refine multiset_prod_le_prod_nonneg (pN N).roots _ _ (fun _ _ => norm_nonneg _) fun r hr => ?_
      have hrt : (pN N).eval r = 0 := (Polynomial.mem_roots (by
        intro h0
        have := hnozero N 0 (by simpa using hδ)
        simp [h0] at this)).mp hr
      have hge : δ ≤ ‖r‖ := by
        by_contra hlt
        push Not at hlt
        exact hnozero N r hlt hrt
      change ‖t - r‖ ≤ 2 * ‖(0 : ℂ) - r‖
      calc ‖t - r‖ ≤ ‖t‖ + ‖r‖ := norm_sub_le t r
        _ ≤ ‖r‖ + ‖r‖ := by linarith
        _ = 2 * ‖(0 : ℂ) - r‖ := by simp [two_mul]
    have hpow : (2 : ℝ) ^ (pN N).roots.card ≤ (2 : ℝ) ^ d :=
      pow_le_pow_right₀ (by norm_num) hcard
    have hnn : 0 ≤ (((pN N).roots.map fun r => (0 : ℂ) - r).map norm).prod :=
      Multiset.prod_nonneg fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩
        exact norm_nonneg _
    calc ‖(pN N).leadingCoeff‖ * (((pN N).roots.map fun r => t - r).map norm).prod
        ≤ ‖(pN N).leadingCoeff‖ * ((2 : ℝ) ^ (pN N).roots.card *
            (((pN N).roots.map fun r => (0 : ℂ) - r).map norm).prod) := by
          gcongr
      _ ≤ ‖(pN N).leadingCoeff‖ * ((2 : ℝ) ^ d *
            (((pN N).roots.map fun r => (0 : ℂ) - r).map norm).prod) := by
          gcongr
      _ = (2 : ℝ) ^ d * (‖(pN N).leadingCoeff‖ *
            (((pN N).roots.map fun r => (0 : ℂ) - r).map norm).prod) := by ring
  have hzero_ball : ∀ t : ℂ, ‖t‖ < δ → p.eval t = 0 := by
    intro t ht
    have hle : ‖p.eval t‖ ≤ (2 : ℝ) ^ d * ‖p.eval 0‖ :=
      le_of_tendsto_of_tendsto (hconv t).norm ((hconv 0).norm.const_mul _)
        (Eventually.of_forall (hbound t ht))
    rw [hp0, norm_zero, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  by_contra hpne
  let pts : Finset ℂ := (Finset.range (p.natDegree + 1)).image
    fun n : ℕ => (((δ / (n + 2 : ℝ)) : ℝ) : ℂ)
  have hcard_pts : pts.card = p.natDegree + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro a b hab
      have hre : (δ / (a + 2 : ℝ)) = (δ / (b + 2 : ℝ)) := Complex.ofReal_injective hab
      have ha : (0 : ℝ) < a + 2 := by positivity
      have hb : (0 : ℝ) < b + 2 := by positivity
      have : (a : ℝ) + 2 = (b : ℝ) + 2 := by
        have := (div_eq_div_iff ha.ne' hb.ne').mp hre
        nlinarith
      exact_mod_cast add_right_cancel this
  have hsub : pts ⊆ p.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨n, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpne]
    apply hzero_ball
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_lt_self hδ (by linarith : (1 : ℝ) < n + 2)
  have hle := Finset.card_le_card hsub
  have hroots : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
  omega

/-- Affine complex line slice of a real-coefficient multiaffine generating polynomial. -/
private noncomputable def genPolyLineSlice {F : Type*} [Fintype F]
    (ξ₀ ξ₁ : F → ℂ) (μ : Finset F → ℝ) : Polynomial ℂ :=
  ∑ S : Finset F, Polynomial.C (μ S : ℂ) *
    ∏ e ∈ S, (Polynomial.C (ξ₀ e) + Polynomial.X * Polynomial.C (ξ₁ e - ξ₀ e))

private lemma eval_genPolyLineSlice {F : Type*} [Fintype F]
    (ξ₀ ξ₁ : F → ℂ) (μ : Finset F → ℝ) (t : ℂ) :
    (genPolyLineSlice ξ₀ ξ₁ μ).eval t =
      MvPolynomial.aeval (fun e => ξ₀ e + t * (ξ₁ e - ξ₀ e)) (genPoly μ) := by
  have hev : (genPolyLineSlice ξ₀ ξ₁ μ).eval t =
      (Polynomial.evalRingHom t) (genPolyLineSlice ξ₀ ξ₁ μ) := rfl
  rw [hev]
  simp only [genPolyLineSlice, genPoly, map_sum, map_mul, map_prod, map_add,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, Complex.coe_algebraMap]

private lemma natDegree_genPolyLineSlice_le {F : Type*} [Fintype F]
    (ξ₀ ξ₁ : F → ℂ) (μ : Finset F → ℝ) :
    (genPolyLineSlice ξ₀ ξ₁ μ).natDegree ≤ Fintype.card F := by
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun S _ => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ e ∈ S, (Polynomial.C (ξ₀ e) + Polynomial.X * Polynomial.C (ξ₁ e - ξ₀ e)).natDegree
      ≤ ∑ _e ∈ S, (1 : ℕ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
        exact (Polynomial.natDegree_mul_le).trans (by simp)
    _ = S.card := by simp
    _ ≤ Fintype.card F := Finset.card_le_univ S

private lemma tendsto_sum_finset {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset α) (f : α → ℕ → β) (g : α → β)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) :
    Tendsto (fun N => ∑ a ∈ s, f a N) atTop (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- **Multivariate Hurwitz Closure for `IsStronglyRayleigh`:**
If `μN N` is Strongly Rayleigh for all `N` and `μN N S → μ S` pointwise for every `S : Finset F`,
then `μ` is Strongly Rayleigh. -/
theorem isStronglyRayleigh_of_tendsto {F : Type*} [Fintype F]
    (μN : ℕ → Finset F → ℝ) (μ : Finset F → ℝ)
    (hSR : ∀ N, IsStronglyRayleigh (μN N))
    (hlim : ∀ S : Finset F, Tendsto (fun N => μN N S) atTop (𝓝 (μ S))) :
    IsStronglyRayleigh μ := by
  have hnn : ∀ S, 0 ≤ μ S := fun S =>
    ge_of_tendsto' (hlim S) fun N => (hSR N).1 S
  have hsum : ∑ S : Finset F, μ S = 1 := by
    have ht : Tendsto (fun N => ∑ S : Finset F, μN N S) atTop (𝓝 (∑ S : Finset F, μ S)) :=
      tendsto_sum_finset Finset.univ (fun S N => μN N S) μ fun S _ => hlim S
    have hconst : (fun N => ∑ S : Finset F, μN N S) = fun _ => (1 : ℝ) := by
      ext N; exact (hSR N).2.1
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  refine ⟨hnn, hsum, ?_⟩
  intro ξ₀ hξ₀_im hzero
  let P : MvPolynomial F ℂ := MvPolynomial.map (algebraMap ℝ ℂ) (genPoly μ)
  have heval_P : ∀ z : F → ℂ, MvPolynomial.eval z P = MvPolynomial.aeval z (genPoly μ) := by
    intro z
    simp [P, MvPolynomial.eval_map, MvPolynomial.aeval_def]
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ : F => (1 : ℂ))) h0
    rw [map_zero, heval_P] at h1
    simp only [genPoly, map_sum, map_mul, map_prod, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Complex.coe_algebraMap, Finset.prod_const_one, mul_one] at h1
    have : ((∑ S : Finset F, μ S : ℝ) : ℂ) = 0 := by simpa [Complex.ofReal_sum] using h1
    rw [hsum] at this
    exact one_ne_zero this
  rcases mvPoly_exists_uhp_ne_zero hP_ne with ⟨ξ₁, hξ₁_im, hP_ξ₁⟩
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℂ, ‖t‖ < δ → ∀ e : F, 0 < (ξ₀ e + t * (ξ₁ e - ξ₀ e)).im := by
    by_cases hF : IsEmpty F
    · exact ⟨1, one_pos, fun _ _ e => hF.elim e⟩
    · rw [not_isEmpty_iff] at hF
      have hne : (Finset.univ : Finset F).Nonempty := Finset.univ_nonempty
      let η : ℝ := Finset.univ.inf' hne (fun e => (ξ₀ e).im)
      have hη_pos : 0 < η := (Finset.lt_inf'_iff hne).mpr (fun e _ => hξ₀_im e)
      let M : ℝ := Finset.univ.sup' hne (fun e => ‖ξ₁ e - ξ₀ e‖)
      have hM_nn : 0 ≤ M := by
        obtain ⟨e₀⟩ := hF
        exact le_trans (norm_nonneg _) (Finset.le_sup' (fun e => ‖ξ₁ e - ξ₀ e‖) (Finset.mem_univ e₀))
      refine ⟨η / (M + 1), by positivity, fun t ht e => ?_⟩
      have hη_le : η ≤ (ξ₀ e).im := Finset.inf'_le (fun e => (ξ₀ e).im) (Finset.mem_univ e)
      have hM_le : ‖ξ₁ e - ξ₀ e‖ ≤ M := Finset.le_sup' (fun e => ‖ξ₁ e - ξ₀ e‖) (Finset.mem_univ e)
      have hterm : |(t * (ξ₁ e - ξ₀ e)).im| ≤ ‖t‖ * M := by
        calc |(t * (ξ₁ e - ξ₀ e)).im| ≤ ‖t * (ξ₁ e - ξ₀ e)‖ := Complex.abs_im_le_norm _
          _ = ‖t‖ * ‖ξ₁ e - ξ₀ e‖ := norm_mul _ _
          _ ≤ ‖t‖ * M := mul_le_mul_of_nonneg_left hM_le (norm_nonneg t)
      have hlt : ‖t‖ * M < η := by
        have hM1 : 0 < M + 1 := by linarith
        have hmul : ‖t‖ * (M + 1) < η := (lt_div_iff₀ hM1).mp ht
        nlinarith [norm_nonneg t]
      have hge := neg_abs_le (t * (ξ₁ e - ξ₀ e)).im
      rw [Complex.add_im]
      linarith
  rcases hδ_ex with ⟨δ, hδ_pos, hδ_uhp⟩
  have hconv : ∀ t : ℂ, Tendsto (fun N => (genPolyLineSlice ξ₀ ξ₁ (μN N)).eval t) atTop
      (𝓝 ((genPolyLineSlice ξ₀ ξ₁ μ).eval t)) := by
    intro t
    simp only [eval_genPolyLineSlice, genPoly, map_sum, map_mul, map_prod, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Complex.coe_algebraMap]
    refine tendsto_sum_finset Finset.univ
      (fun S N => (μN N S : ℂ) * ∏ e ∈ S, (ξ₀ e + t * (ξ₁ e - ξ₀ e)))
      (fun S => (μ S : ℂ) * ∏ e ∈ S, (ξ₀ e + t * (ξ₁ e - ξ₀ e))) fun S _ => ?_
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hlim S)).mul tendsto_const_nhds
  have hp0 : (genPolyLineSlice ξ₀ ξ₁ μ).eval 0 = 0 := by
    rw [eval_genPolyLineSlice]
    simpa using hzero
  have hp_zero : genPolyLineSlice ξ₀ ξ₁ μ = 0 :=
    univariate_hurwitz_bounded_deg hδ_pos
      (fun N => natDegree_genPolyLineSlice_le ξ₀ ξ₁ (μN N))
      hconv
      (fun N t ht => by
        rw [eval_genPolyLineSlice]
        exact (hSR N).2.2 _ (hδ_uhp t ht))
      hp0
  have hp1 := congrArg (Polynomial.eval (1 : ℂ)) hp_zero
  rw [Polynomial.eval_zero, eval_genPolyLineSlice] at hp1
  have hξ1_eq : (fun e => ξ₀ e + (1 : ℂ) * (ξ₁ e - ξ₀ e)) = ξ₁ := by
    ext e; ring
  rw [hξ1_eq, ← heval_P] at hp1
  exact hP_ξ₁ hp1

end Lyons1406DppMixture
