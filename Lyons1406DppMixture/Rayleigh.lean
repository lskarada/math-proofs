module

public import Lyons1406DppMixture.Contraction
public import Lyons1406DppMixture.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Step 6: Differentiation, Real Specialization, Brändén's Inequality, and Negative Correlations

From the Contraction Lemma (`Contraction.lean`), proves for every Strongly Rayleigh probability
measure `μ` on `2^E`:
1. `pderiv_genPoly`: `pderiv e (genPoly c) = genPoly (derivCoeff e c)` and stability preservation.
2. `specCoeff`: real specialization `z_e = r` preserves stability and commutes with `pderiv i` (`i ≠ e`).
3. `rayleigh_two_var`: elementary Möbius-map proof of `a * d ≤ b * c` for real-stable 2-var polynomials.
4. `branden_rayleigh_of_stronglyRayleigh`: Brändén's Strong Rayleigh inequality for all `i ≠ j`, `x ∈ ℝ^E`.
5. `neg_corr_of_stronglyRayleigh`: `μ(A ∪ B ⊆ S) ≤ μ(A ⊆ S) μ(B ⊆ S)` for all disjoint `A, B ⊆ E`.
-/

@[expose] public section

open MvPolynomial

namespace Lyons1406DppMixture

/-- Coefficient table of `∂_e g_c`: keeps subsets avoiding `e` with weight `c (insert e S)`. -/
def derivCoeff {E : Type*} [DecidableEq E] (e : E) (c : Finset E → ℝ) : Finset E → ℝ :=
  fun S => if e ∈ S then 0 else c (insert e S)

/-- Coefficient table of `g_c` after specializing variable `e` to `r : ℝ`. -/
def specCoeff {E : Type*} [DecidableEq E] (e : E) (r : ℝ) (c : Finset E → ℝ) : Finset E → ℝ :=
  fun S => if e ∈ S then 0 else c S + r * c (insert e S)

/-- Coefficient table of the constant-in-`e` part of `g_c`. -/
def zeroCoeff {E : Type*} [DecidableEq E] (e : E) (c : Finset E → ℝ) : Finset E → ℝ :=
  fun S => if e ∈ S then 0 else c S

private lemma pderiv_prod_X {E : Type*} [DecidableEq E] (e : E) (S : Finset E) :
    pderiv e (∏ x ∈ S, (X x : MvPolynomial E ℝ)) =
      if e ∈ S then ∏ x ∈ S.erase e, (X x : MvPolynomial E ℝ) else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, pderiv_X, ih]
      by_cases hea : e = a
      · subst hea
        simp [ha, Finset.erase_insert ha]
      · have hne : a ≠ e := Ne.symm hea
        by_cases heS : e ∈ S
        · have hmem : e ∈ insert a S := Finset.mem_insert_of_mem heS
          have ha_er : a ∉ S.erase e := fun h => ha (Finset.mem_of_mem_erase h)
          simp only [Pi.single_eq_of_ne hne, heS, hmem, ↓reduceIte,
            Finset.erase_insert_of_ne hne, Finset.prod_insert ha_er, smul_eq_mul, mul_zero, add_zero]
        · have hmem : e ∉ insert a S := by simp [hea, heS]
          simp [Pi.single_eq_of_ne hne, heS, hmem]

/-- Formal partial derivative of `genPoly c` equals `genPoly (derivCoeff e c)`. -/
lemma pderiv_genPoly {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) (c : Finset E → ℝ) :
    pderiv e (genPoly c) = genPoly (derivCoeff e c) := by
  simp only [genPoly, map_sum, pderiv_C_mul, pderiv_prod_X]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun S : Finset E => e ∈ S)]
  have hzero : (∑ S ∈ Finset.univ.filter (fun S : Finset E => e ∉ S),
      C (c S) * if e ∈ S then ∏ x ∈ S.erase e, X x else 0) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have he : e ∉ S := (Finset.mem_filter.mp hS).2
    simp [he]
  rw [hzero, add_zero]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun S : Finset E => e ∉ S)]
  have hzeroR : (∑ S ∈ Finset.univ.filter (fun S : Finset E => ¬e ∉ S),
      C (derivCoeff e c S) * ∏ x ∈ S, X x) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have he : e ∈ S := not_not.mp (Finset.mem_filter.mp hS).2
    simp [derivCoeff, he]
  rw [hzeroR, add_zero]
  refine Finset.sum_bij (fun S _ => insert e S)
    (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self e S⟩)
    (fun S₁ hS₁ S₂ hS₂ hEq => by
      have h1 : e ∉ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : e ∉ S₂ := (Finset.mem_filter.mp hS₂).2
      have := congrArg (fun X => X.erase e) hEq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)
    (fun T hT => ⟨T.erase e,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase e T⟩,
      Finset.insert_erase (Finset.mem_filter.mp hT).2⟩)
    (fun S hS => by
      have he : e ∉ S := (Finset.mem_filter.mp hS).2
      simp [derivCoeff, he, Finset.erase_insert he])

/-- Algebraic split `genPoly c = genPoly (zeroCoeff e c) + genPoly (derivCoeff e c) * X e`. -/
lemma genPoly_split_eq {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) (c : Finset E → ℝ) :
    genPoly c = genPoly (zeroCoeff e c) + genPoly (derivCoeff e c) * X e := by
  simp only [genPoly, Finset.sum_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun S : Finset E => e ∉ S)]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun S : Finset E => e ∉ S)]
    have hz : (∑ S ∈ Finset.univ.filter (fun S : Finset E => ¬e ∉ S),
        C (zeroCoeff e c S) * ∏ x ∈ S, X x) = 0 :=
      Finset.sum_eq_zero fun S hS => by simp [zeroCoeff, not_not.mp (Finset.mem_filter.mp hS).2]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun S hS => ?_
    simp [zeroCoeff, (Finset.mem_filter.mp hS).2]
  · symm
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun S : Finset E => e ∉ S)]
    have hz : (∑ S ∈ Finset.univ.filter (fun S : Finset E => ¬e ∉ S),
        C (derivCoeff e c S) * (∏ x ∈ S, X x) * X e) = 0 :=
      Finset.sum_eq_zero fun S hS => by simp [derivCoeff, not_not.mp (Finset.mem_filter.mp hS).2]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun S _ => insert e S)
      (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr (Finset.mem_insert_self e S)⟩)
      (fun S₁ hS₁ S₂ hS₂ hEq => by
        have h1 : e ∉ S₁ := (Finset.mem_filter.mp hS₁).2
        have h2 : e ∉ S₂ := (Finset.mem_filter.mp hS₂).2
        have := congrArg (fun X => X.erase e) hEq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)
      (fun T hT => ⟨T.erase e,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase e T⟩,
        Finset.insert_erase (not_not.mp (Finset.mem_filter.mp hT).2)⟩)
      (fun S hS => by
        have he : e ∉ S := (Finset.mem_filter.mp hS).2
        simp only [derivCoeff, he, ↓reduceIte, Finset.prod_insert he]
        ring)

/-- Splitting `aeval z (genPoly c)` linearly in `z e`. -/
lemma aeval_genPoly_split {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) (c : Finset E → ℝ) (z : E → ℂ) :
    aeval z (genPoly c) =
      aeval z (genPoly (zeroCoeff e c)) + aeval z (genPoly (derivCoeff e c)) * z e := by
  rw [genPoly_split_eq e c, map_add, map_mul, aeval_X]

/-- Restricting a `genPoly` whose coefficients vanish when `e ∈ S` to variables `{x // x ≠ e}`. -/
private noncomputable def restrictPoly {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) (c : Finset E → ℝ) : MvPolynomial {x : E // x ≠ e} ℂ :=
  ∑ S : Finset {x : E // x ≠ e},
    C (c (S.map ⟨Subtype.val, Subtype.val_injective⟩) : ℂ) * ∏ x ∈ S, X x

private lemma eval_restrictPoly {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) (c : Finset E → ℝ) (hc : ∀ S, e ∈ S → c S = 0) (z : E → ℂ) :
    eval (fun x : {x : E // x ≠ e} => z x.1) (restrictPoly e c) = aeval z (genPoly c) := by
  simp only [restrictPoly, genPoly, map_sum, map_mul, eval_C, aeval_C, map_prod, eval_X, aeval_X,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun S : Finset E => e ∉ S)]
  have hz : (∑ S ∈ Finset.univ.filter (fun S : Finset E => ¬e ∉ S),
      (c S : ℂ) * ∏ x ∈ S, z x) = 0 :=
    Finset.sum_eq_zero fun S hS => by simp [hc S (not_not.mp (Finset.mem_filter.mp hS).2)]
  rw [hz, add_zero]
  symm
  refine Finset.sum_bij (fun S _ => S.map ⟨Subtype.val, Subtype.val_injective⟩)
    (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun S₁ _ S₂ _ hEq => Finset.map_injective _ hEq)
    (fun T hT => by
      have heT : e ∉ T := (Finset.mem_filter.mp hT).2
      refine ⟨T.subtype (fun x => x ≠ e), Finset.mem_univ _, ?_⟩
      ext x
      simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, fun h => heT (h ▸ hx)⟩, hx, rfl⟩)
    (fun S _ => by simp)

private lemma restrictPoly_eq_zero_iff {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) (c : Finset E → ℝ) (hc : ∀ S, e ∈ S → c S = 0) :
    restrictPoly e c = 0 → genPoly c = 0 := by
  intro h0
  have heval : ∀ z : E → ℂ, aeval z (genPoly c) = 0 := by
    intro z
    rw [← eval_restrictPoly e c hc z, h0, map_zero]
  by_contra hne
  have hmap_ne : (genPoly c).map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h
    apply hne
    exact MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using h)
  rcases mvPoly_exists_uhp_ne_zero hmap_ne with ⟨z, _, hz⟩
  have h1 : eval z ((genPoly c).map (algebraMap ℝ ℂ)) = aeval z (genPoly c) := by
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  exact hz (h1.trans (heval z))

/-- Real-stability predicate (allowing the zero polynomial) for `genPoly c`. -/
def GenPolyStable {E : Type*} [Fintype E] (c : Finset E → ℝ) : Prop :=
  genPoly c = 0 ∨ ∀ z : E → ℂ, (∀ e, 0 < (z e).im) → aeval z (genPoly c) ≠ 0

/-- **Step 6a (Differentiation):** `derivCoeff e` preserves `GenPolyStable`. -/
lemma genPolyStable_derivCoeff {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) {c : Finset E → ℝ} (h : GenPolyStable c) :
    GenPolyStable (derivCoeff e c) := by
  rcases h with h0 | hst
  · left
    rw [← pderiv_genPoly, h0, map_zero]
  · let A := restrictPoly e (zeroCoeff e c)
    let B := restrictPoly e (derivCoeff e c)
    have hAB : ∀ (w y : ℂ) (ξ : {x : E // x ≠ e} → ℂ),
        0 < w.im → 0 < y.im → (∀ j, 0 < (ξ j).im) →
        eval ξ A + eval ξ B * w + eval ξ 0 * y + eval ξ 0 * (w * y) ≠ 0 := by
      intro w _ ξ hw _ hξ
      let z : E → ℂ := fun x => if hx : x = e then w else ξ ⟨x, hx⟩
      have hz_im : ∀ x, 0 < (z x).im := fun x => by
        dsimp only [z]; split_ifs with hx
        · exact hw
        · exact hξ ⟨x, hx⟩
      have hA : eval ξ A = aeval z (genPoly (zeroCoeff e c)) := by
        have hξz : ξ = fun x : {x : E // x ≠ e} => z x.1 := by
          funext ⟨x, hx⟩; simp [z, hx]
        rw [hξz]
        exact eval_restrictPoly e (zeroCoeff e c) (fun S hS => by simp [zeroCoeff, hS]) z
      have hB : eval ξ B = aeval z (genPoly (derivCoeff e c)) := by
        have hξz : ξ = fun x : {x : E // x ≠ e} => z x.1 := by
          funext ⟨x, hx⟩; simp [z, hx]
        rw [hξz]
        exact eval_restrictPoly e (derivCoeff e c) (fun S hS => by simp [derivCoeff, hS]) z
      have hze : z e = w := by simp [z]
      simp only [map_zero, zero_mul, add_zero]
      rw [hA, hB, ← hze, ← aeval_genPoly_split e c z]
      exact hst z hz_im
    rcases contraction_lemma A B 0 0 hAB with hB0 | hBst
    · left
      rw [add_zero] at hB0
      exact restrictPoly_eq_zero_iff e (derivCoeff e c) (fun S hS => by simp [derivCoeff, hS]) hB0
    · right
      intro z hz
      rw [← eval_restrictPoly e (derivCoeff e c) (fun S hS => by simp [derivCoeff, hS]) z]
      have h := hBst (fun x => z x.1) (fun x => hz x.1)
      simpa using h

/-- **Step 6a (Real specialization):** `specCoeff e r` preserves `GenPolyStable`. -/
lemma genPolyStable_specCoeff {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) (r : ℝ) {c : Finset E → ℝ} (h : GenPolyStable c) :
    GenPolyStable (specCoeff e r c) := by
  have hspec_eq : genPoly (specCoeff e r c) =
      genPoly (zeroCoeff e c) + C r * genPoly (derivCoeff e c) := by
    simp only [genPoly, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases he : e ∈ S
    · simp [specCoeff, zeroCoeff, derivCoeff, he]
    · simp only [specCoeff, zeroCoeff, derivCoeff, he, ↓reduceIte, map_add, map_mul]
      ring
  rcases h with h0 | hst
  · left
    have hd0 : genPoly (derivCoeff e c) = 0 := by rw [← pderiv_genPoly, h0, map_zero]
    have hz0 : genPoly (zeroCoeff e c) = 0 := by
      have hsplit := genPoly_split_eq e c
      rw [h0, hd0, zero_mul, add_zero] at hsplit
      exact hsplit.symm
    rw [hspec_eq, hz0, hd0, mul_zero, add_zero]
  · let A := restrictPoly e (zeroCoeff e c)
    let B := restrictPoly e (derivCoeff e c)
    let Rpoly := restrictPoly e (specCoeff e r c)
    have hRpoly : Rpoly = A + C (r : ℂ) * B := by
      simp only [Rpoly, A, B, restrictPoly, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      have he : e ∉ S.map ⟨Subtype.val, Subtype.val_injective⟩ := by simp
      simp only [specCoeff, zeroCoeff, derivCoeff, he, ↓reduceIte]
      push_cast
      rw [map_add, map_mul]
      ring
    have hAB : ∀ (w y : ℂ) (ξ : {x : E // x ≠ e} → ℂ),
        0 < w.im → 0 < y.im → (∀ j, 0 < (ξ j).im) →
        eval ξ (-B) + eval ξ Rpoly * w + eval ξ 0 * y + eval ξ 0 * (w * y) ≠ 0 := by
      intro w y ξ hw _ hξ
      have hw_ne : w ≠ 0 := by intro h; simp [h] at hw
      have hw_inv_im : 0 < ((r : ℂ) - w⁻¹).im := by
        simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.inv_im, neg_div, neg_neg]
        exact div_pos hw (Complex.normSq_pos.mpr hw_ne)
      let z : E → ℂ := fun x => if hx : x = e then (r : ℂ) - w⁻¹ else ξ ⟨x, hx⟩
      have hz_im : ∀ x, 0 < (z x).im := fun x => by
        dsimp only [z]; split_ifs with hx
        · exact hw_inv_im
        · exact hξ ⟨x, hx⟩
      have hA : eval ξ A = aeval z (genPoly (zeroCoeff e c)) := by
        have hξz : ξ = fun x : {x : E // x ≠ e} => z x.1 := by funext ⟨x, hx⟩; simp [z, hx]
        rw [hξz]
        exact eval_restrictPoly e (zeroCoeff e c) (fun S hS => by simp [zeroCoeff, hS]) z
      have hB : eval ξ B = aeval z (genPoly (derivCoeff e c)) := by
        have hξz : ξ = fun x : {x : E // x ≠ e} => z x.1 := by funext ⟨x, hx⟩; simp [z, hx]
        rw [hξz]
        exact eval_restrictPoly e (derivCoeff e c) (fun S hS => by simp [derivCoeff, hS]) z
      have hze : z e = (r : ℂ) - w⁻¹ := by simp [z]
      have hval : eval ξ (-B) + eval ξ Rpoly * w + eval ξ 0 * y + eval ξ 0 * (w * y) =
          w * aeval z (genPoly c) := by
        rw [aeval_genPoly_split e c z, hze, ← hA, ← hB, hRpoly]
        simp only [map_neg, map_add, map_mul, eval_C, map_zero, zero_mul, add_zero]
        field_simp [hw_ne]
        ring
      rw [hval]
      exact mul_ne_zero hw_ne (hst z hz_im)
    rcases contraction_lemma (-B) Rpoly 0 0 hAB with hR0 | hRst
    · left
      rw [add_zero] at hR0
      exact restrictPoly_eq_zero_iff e (specCoeff e r c) (fun S hS => by simp [specCoeff, hS]) hR0
    · right
      intro z hz
      rw [← eval_restrictPoly e (specCoeff e r c) (fun S hS => by simp [specCoeff, hS]) z]
      have h := hRst (fun x => z x.1) (fun x => hz x.1)
      simpa using h

/-- **Step 6b (2-variable Rayleigh inequality):**
If `a + b u + c v + d u v ≠ 0` for all `u, v ∈ ℍ_+` (`a, b, c, d ∈ ℝ`), then `a * d ≤ b * c`. -/
lemma rayleigh_two_var {a b c d : ℝ}
    (h : ∀ u v : ℂ, 0 < u.im → 0 < v.im →
      (a : ℂ) + (b : ℂ) * u + (c : ℂ) * v + (d : ℂ) * (u * v) ≠ 0) :
    a * d ≤ b * c := by
  by_contra hlt
  push Not at hlt
  have hcd_pos : 0 < c ^ 2 + d ^ 2 := by
    by_contra hle
    push Not at hle
    have hc0 : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hd0 : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    rw [hc0, hd0] at hlt
    linarith
  have hden_ne : (c : ℂ) + (d : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    nlinarith
  let v : ℂ := -((a : ℂ) + (b : ℂ) * Complex.I) / ((c : ℂ) + (d : ℂ) * Complex.I)
  have hv_im : 0 < v.im := by
    have hv_eq : v =
        ((-(a * c + b * d) / (c ^ 2 + d ^ 2) : ℝ) : ℂ) +
        (((a * d - b * c) / (c ^ 2 + d ^ 2) : ℝ) : ℂ) * Complex.I := by
      dsimp only [v]
      rw [div_eq_iff hden_ne]
      have hcdC : ((c ^ 2 + d ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hcd_pos
      have hprod : ((c : ℂ) - (d : ℂ) * Complex.I) * ((c : ℂ) + (d : ℂ) * Complex.I) =
          ((c ^ 2 + d ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination -((d : ℂ) ^ 2) * Complex.I_sq
      have hnum : -((a : ℂ) + (b : ℂ) * Complex.I) * ((c : ℂ) - (d : ℂ) * Complex.I) =
          ((-(a * c + b * d) : ℝ) : ℂ) + (((a * d - b * c) : ℝ) : ℂ) * Complex.I := by
        push_cast
        linear_combination ((b : ℂ) * (d : ℂ)) * Complex.I_sq
      calc -((a : ℂ) + (b : ℂ) * Complex.I)
          = -((a : ℂ) + (b : ℂ) * Complex.I) *
              (((c : ℂ) - (d : ℂ) * Complex.I) * ((c : ℂ) + (d : ℂ) * Complex.I) /
                ((c ^ 2 + d ^ 2 : ℝ) : ℂ)) := by rw [hprod, div_self hcdC, mul_one]
        _ = ((-(a * c + b * d) : ℝ) + ((a * d - b * c : ℝ) : ℂ) * Complex.I) /
              ((c ^ 2 + d ^ 2 : ℝ) : ℂ) * ((c : ℂ) + (d : ℂ) * Complex.I) := by
            rw [← mul_div_assoc, ← mul_assoc, hnum, mul_div_right_comm]
        _ = (((-(a * c + b * d) / (c ^ 2 + d ^ 2) : ℝ) : ℂ) +
              (((a * d - b * c) / (c ^ 2 + d ^ 2) : ℝ) : ℂ) * Complex.I) *
              ((c : ℂ) + (d : ℂ) * Complex.I) := by
            push_cast
            rw [add_div, mul_div_right_comm]
    rw [hv_eq]
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
    exact div_pos (by linarith) hcd_pos
  have hzero : (a : ℂ) + (b : ℂ) * Complex.I + (c : ℂ) * v + (d : ℂ) * (Complex.I * v) = 0 := by
    have hfactor : (a : ℂ) + (b : ℂ) * Complex.I + (c : ℂ) * v + (d : ℂ) * (Complex.I * v) =
        ((a : ℂ) + (b : ℂ) * Complex.I) + ((c : ℂ) + (d : ℂ) * Complex.I) * v := by ring
    rw [hfactor]
    dsimp only [v]
    rw [mul_div_cancel₀ _ hden_ne, add_neg_cancel]
  exact h Complex.I v (by simp) hv_im hzero

private lemma derivCoeff_specCoeff_comm {E : Type*} [DecidableEq E]
    {e i : E} (hne : e ≠ i) (r : ℝ) (c : Finset E → ℝ) :
    derivCoeff i (specCoeff e r c) = specCoeff e r (derivCoeff i c) := by
  funext S
  by_cases hi : i ∈ S <;> by_cases he : e ∈ S
  · simp [derivCoeff, specCoeff, hi, he]
  · simp [derivCoeff, specCoeff, hi, he, Finset.mem_insert, Ne.symm hne]
  · simp [derivCoeff, specCoeff, hi, he, Finset.mem_insert, hne]
  · simp [derivCoeff, specCoeff, hi, he, Finset.mem_insert, hne, Ne.symm hne, Finset.insert_comm]

private lemma eval_specCoeff {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) (x : E → ℝ) (c : Finset E → ℝ) :
    eval x (genPoly (specCoeff e (x e) c)) = eval x (genPoly c) := by
  have hC : aeval (fun k => (x k : ℂ)) (genPoly (specCoeff e (x e) c)) =
      aeval (fun k => (x k : ℂ)) (genPoly c) := by
    rw [aeval_genPoly_split e c (fun k => (x k : ℂ))]
    have hspec : genPoly (specCoeff e (x e) c) =
        genPoly (zeroCoeff e c) + C (x e) * genPoly (derivCoeff e c) := by
      simp only [genPoly, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases he : e ∈ S
      · simp [specCoeff, zeroCoeff, derivCoeff, he]
      · simp only [specCoeff, zeroCoeff, derivCoeff, he, ↓reduceIte, map_add, map_mul]; ring
    rw [hspec, map_add, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul,
      mul_one, mul_comm]
  have hmap : ∀ p : MvPolynomial E ℝ, aeval (fun k => (x k : ℂ)) p = ((eval x p : ℝ) : ℂ) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p k hp => simp [hp]
  rw [hmap, hmap] at hC
  exact Complex.ofReal_injective hC

/-- Specialize all variables in `T : Finset E` to `x k`. -/
private lemma exists_spec_finset {E : Type*} [Fintype E] [DecidableEq E]
    (x : E → ℝ) (i j : E) (T : Finset E) (hi : i ∉ T) (hj : j ∉ T)
    (c : Finset E → ℝ) (hst : GenPolyStable c) :
    ∃ c' : Finset E → ℝ,
      GenPolyStable c' ∧
      (∀ S, (∃ k ∈ T, k ∈ S) → c' S = 0) ∧
      eval x (genPoly c') = eval x (genPoly c) ∧
      eval x (genPoly (derivCoeff i c')) = eval x (genPoly (derivCoeff i c)) ∧
      eval x (genPoly (derivCoeff j c')) = eval x (genPoly (derivCoeff j c)) ∧
      eval x (genPoly (derivCoeff i (derivCoeff j c'))) =
        eval x (genPoly (derivCoeff i (derivCoeff j c))) := by
  induction T using Finset.induction_on generalizing c with
  | empty =>
      exact ⟨c, hst, fun _ ⟨_, hk, _⟩ => (Finset.notMem_empty _ hk).elim, rfl, rfl, rfl, rfl⟩
  | @insert a T ha ih =>
      have hia : a ≠ i := fun h => hi (h ▸ Finset.mem_insert_self a T)
      have hja : a ≠ j := fun h => hj (h ▸ Finset.mem_insert_self a T)
      have hiT : i ∉ T := fun h => hi (Finset.mem_insert_of_mem h)
      have hjT : j ∉ T := fun h => hj (Finset.mem_insert_of_mem h)
      rcases ih hiT hjT c hst with ⟨c0, hst0, hsupp0, h0, hi0, hj0, hij0⟩
      let c2 := specCoeff a (x a) c0
      refine ⟨c2, genPolyStable_specCoeff a (x a) hst0, ?_, ?_, ?_, ?_, ?_⟩
      · intro S ⟨k, hk, hkS⟩
        rcases Finset.mem_insert.mp hk with rfl | hkT
        · simp [c2, specCoeff, hkS]
        · by_cases haS : a ∈ S
          · simp [c2, specCoeff, haS]
          · simp only [c2, specCoeff, haS, ↓reduceIte]
            rw [hsupp0 S ⟨k, hkT, hkS⟩, hsupp0 (insert a S) ⟨k, hkT, Finset.mem_insert_of_mem hkS⟩,
              mul_zero, add_zero]
      · rw [← h0]; exact eval_specCoeff a x c0
      · rw [← hi0, derivCoeff_specCoeff_comm hia]; exact eval_specCoeff a x (derivCoeff i c0)
      · rw [← hj0, derivCoeff_specCoeff_comm hja]; exact eval_specCoeff a x (derivCoeff j c0)
      · rw [← hij0, derivCoeff_specCoeff_comm hja, derivCoeff_specCoeff_comm hia]
        exact eval_specCoeff a x (derivCoeff i (derivCoeff j c0))

/-- **Step 6b (Brändén's Strong Rayleigh inequality):**
Every real-stable multiaffine generating polynomial satisfies
`g(x) * (∂_i ∂_j g)(x) ≤ (∂_i g)(x) * (∂_j g)(x)` for all `i ≠ j` and `x ∈ ℝ^E`. -/
theorem branden_rayleigh_of_genPolyStable {E : Type*} [Fintype E] [DecidableEq E]
    {c : Finset E → ℝ} (hst : GenPolyStable c)
    (i j : E) (hij : i ≠ j) (x : E → ℝ) :
    eval x (genPoly c) * eval x (pderiv i (pderiv j (genPoly c))) ≤
      eval x (pderiv i (genPoly c)) * eval x (pderiv j (genPoly c)) := by
  rw [pderiv_genPoly, pderiv_genPoly, pderiv_genPoly]
  let T : Finset E := (Finset.univ.erase i).erase j
  have hiT : i ∉ T := fun h => Finset.notMem_erase i _ (Finset.mem_of_mem_erase h)
  have hjT : j ∉ T := Finset.notMem_erase j _
  rcases exists_spec_finset x i j T hiT hjT c hst with ⟨c', hst', hsupp', he0, hei, hej, heij⟩
  rw [← he0, ← hei, ← hej, ← heij]
  have hsupp_ij : ∀ S : Finset E, ¬ S ⊆ {i, j} → c' S = 0 := by
    intro S hnot
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨k, hkS, hkij⟩
    have hki : k ≠ i := fun h => hkij (by simp [h])
    have hkj : k ≠ j := fun h => hkij (by simp [h])
    have hkT : k ∈ T := Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
    exact hsupp' S ⟨k, hkT, hkS⟩
  -- Explicit 4-term decomposition of `genPoly c'` on `{i, j}`.
  have hpoly4 : genPoly c' =
      C (c' ∅) + C (c' {i}) * X i + C (c' {j}) * X j + C (c' {i, j}) * (X i * X j) := by
    have hsub : ({∅, {i}, {j}, {i, j}} : Finset (Finset E)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum : genPoly c' = ∑ S ∈ ({∅, {i}, {j}, {i, j}} : Finset (Finset E)),
        C (c' S) * ∏ e ∈ S, X e := by
      dsimp only [genPoly]
      symm
      refine Finset.sum_subset hsub fun S _ hS => ?_
      have hnot : ¬ S ⊆ {i, j} := by
        intro hSR
        apply hS
        by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
        · have : S = {i, j} := by
            ext k; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hk => by simpa using hSR hk, fun hk => by rcases hk with rfl | rfl <;> assumption⟩
          simp [this]
        · have : S = {i} := by
            ext k; simp only [Finset.mem_singleton]
            exact ⟨fun hk => by
              have := hSR hk; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl; rfl; exact (hjS hk).elim,
              fun hk => hk ▸ hiS⟩
          simp [this]
        · have : S = {j} := by
            ext k; simp only [Finset.mem_singleton]
            exact ⟨fun hk => by
              have := hSR hk; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl; exact (hiS hk).elim; rfl,
              fun hk => hk ▸ hjS⟩
          simp [this]
        · have : S = ∅ := by
            ext k; simp only [Finset.notMem_empty, iff_false]
            intro hk
            have := hSR hk; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> contradiction
          simp [this]
      rw [hsupp_ij S hnot, map_zero, zero_mul]
    rw [hsum]
    have hne1 : (∅ : Finset E) ∉ ({({i} : Finset E), {j}, {i, j}} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Finset.empty_ne_singleton i, Finset.empty_ne_singleton j,
        (Finset.ne_empty_of_mem (Finset.mem_insert_self i {j})).symm⟩
    have hne2 : ({i} : Finset E) ∉ ({({j} : Finset E), {i, j}} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hij (Finset.singleton_injective h), fun h => ?_⟩
      have : j ∈ ({i} : Finset E) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      exact hij.symm (Finset.mem_singleton.mp this)
    have hne3 : ({j} : Finset E) ∉ ({({i, j} : Finset E)} : Finset _) := by
      simp only [Finset.mem_singleton]
      intro h
      have : i ∈ ({j} : Finset E) := h ▸ Finset.mem_insert_self i {j}
      exact hij (Finset.mem_singleton.mp this)
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
      Finset.sum_singleton, Finset.prod_empty, Finset.prod_singleton, Finset.prod_singleton,
      Finset.prod_pair hij]
    ring
  -- Express shifted Taylor coefficients `(a, b, cc, d)` directly.
  let a0 := c' ∅
  let b0 := c' {i}
  let c0 := c' {j}
  let d0 := c' {i, j}
  have heval_c' : eval x (genPoly c') = a0 + b0 * x i + c0 * x j + d0 * (x i * x j) := by
    rw [hpoly4]; simp [a0, b0, c0, d0]
  have heval_i : eval x (genPoly (derivCoeff i c')) = b0 + d0 * x j := by
    rw [← pderiv_genPoly, hpoly4]
    simp [pderiv_X_of_ne hij.symm, b0, d0]
  have heval_j : eval x (genPoly (derivCoeff j c')) = c0 + d0 * x i := by
    rw [← pderiv_genPoly, hpoly4]
    simp [pderiv_X_of_ne hij, c0, d0]
  have heval_ij : eval x (genPoly (derivCoeff i (derivCoeff j c'))) = d0 := by
    rw [← pderiv_genPoly, ← pderiv_genPoly, hpoly4]
    simp [pderiv_X_of_ne hij, d0]
  rw [heval_c', heval_i, heval_j, heval_ij]
  rcases hst' with h0 | hst_ne
  · -- Zero polynomial: all four evaluations vanish!
    have h1 : eval x (genPoly c') = 0 := by rw [h0, map_zero]
    have h2 : eval x (genPoly (derivCoeff i c')) = 0 := by rw [← pderiv_genPoly, h0, map_zero, map_zero]
    have h3 : eval x (genPoly (derivCoeff j c')) = 0 := by rw [← pderiv_genPoly, h0, map_zero, map_zero]
    have h4 : eval x (genPoly (derivCoeff i (derivCoeff j c'))) = 0 := by
      rw [← pderiv_genPoly, ← pderiv_genPoly, h0, map_zero, map_zero, map_zero]
    rw [heval_c'] at h1; rw [heval_i] at h2; rw [heval_j] at h3; rw [heval_ij] at h4
    rw [h1, h2, h3, h4]
  · apply rayleigh_two_var
    intro u v hu hv
    let z : E → ℂ := fun k =>
      if k = i then (x i : ℂ) + u else if k = j then (x j : ℂ) + v else Complex.I
    have hz_im : ∀ k, 0 < (z k).im := fun k => by
      dsimp only [z]
      split_ifs
      · simpa using hu
      · simpa using hv
      · simp
    have hval : aeval z (genPoly c') =
        ((a0 + b0 * x i + c0 * x j + d0 * (x i * x j) : ℝ) : ℂ) +
        ((b0 + d0 * x j : ℝ) : ℂ) * u +
        ((c0 + d0 * x i : ℝ) : ℂ) * v +
        (d0 : ℂ) * (u * v) := by
      rw [hpoly4]
      have hzi : z i = (x i : ℂ) + u := by simp [z]
      have hzj : z j = (x j : ℂ) + v := by simp [z, hij.symm]
      simp only [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
        Complex.real_smul, mul_one, hzi, hzj, a0, b0, c0, d0]
      push_cast
      ring
    rw [← hval]
    exact hst_ne z hz_im

/-- Apply `derivCoeff` across every element of a `Finset E`. -/
private lemma exists_deriv_finset {E : Type*} [Fintype E] [DecidableEq E]
    (C : Finset E) {μ : Finset E → ℝ} (hst : GenPolyStable μ) :
    ∃ cC : Finset E → ℝ,
      GenPolyStable cC ∧
      ∀ S : Finset E, cC S = if Disjoint C S then μ (S ∪ C) else 0 := by
  induction C using Finset.induction_on with
  | empty =>
      exact ⟨μ, hst, fun S => by simp⟩
  | @insert a C ha ih =>
      rcases ih with ⟨cC, hstC, hvalC⟩
      refine ⟨derivCoeff a cC, genPolyStable_derivCoeff a hstC, fun S => ?_⟩
      by_cases haS : a ∈ S
      · have hnd : ¬ Disjoint (insert a C) S := by
          rw [Finset.disjoint_insert_left]; intro h; exact h.1 haS
        simp [derivCoeff, haS, hnd]
      · simp only [derivCoeff, haS, ↓reduceIte, hvalC (insert a S), Finset.disjoint_insert_left,
          Finset.disjoint_insert_right, ha, not_false_eq_true, true_and]
        by_cases hCS : Disjoint C S
        · simp [hCS, Finset.insert_union, Finset.union_insert]
        · simp [hCS]

/-- Evaluate `genPoly cC` at `1` to get `∑ S with C ⊆ S, μ S`. -/
private lemma eval_one_deriv_finset {E : Type*} [Fintype E] [DecidableEq E]
    (C : Finset E) (μ cC : Finset E → ℝ)
    (hval : ∀ S : Finset E, cC S = if Disjoint C S then μ (S ∪ C) else 0) :
    eval (fun _ : E => (1 : ℝ)) (genPoly cC) = ∑ S : Finset E with C ⊆ S, μ S := by
  simp only [genPoly, map_sum, map_mul, eval_C, map_prod, eval_X, Finset.prod_const_one, mul_one,
    hval]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun S : Finset E => Disjoint C S)]
  have hzero : (∑ S ∈ Finset.univ.filter (fun S : Finset E => ¬Disjoint C S),
      if Disjoint C S then μ (S ∪ C) else 0) = 0 :=
    Finset.sum_eq_zero fun S hS => by simp [(Finset.mem_filter.mp hS).2]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun S _ => S ∪ C)
    (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩)
    (fun S₁ hS₁ S₂ hS₂ hEq => by
      have hd1 : Disjoint C S₁ := (Finset.mem_filter.mp hS₁).2
      have hd2 : Disjoint C S₂ := (Finset.mem_filter.mp hS₂).2
      have h1 : (S₁ ∪ C) \ C = S₁ := Finset.union_sdiff_cancel_right hd1.symm
      have h2 : (S₂ ∪ C) \ C = S₂ := Finset.union_sdiff_cancel_right hd2.symm
      rw [← h1, ← h2, hEq])
    (fun T hT => ⟨T \ C,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_sdiff⟩,
      Finset.sdiff_union_of_subset (Finset.mem_filter.mp hT).2⟩)
    (fun S hS => by simp [(Finset.mem_filter.mp hS).2])

/-- **Step 6c (Negative correlations):**
Every Strongly Rayleigh probability measure satisfies
`μ(A ∪ B ⊆ S) ≤ μ(A ⊆ S) * μ(B ⊆ S)` for all disjoint `A, B ⊆ E`. -/
theorem neg_corr_of_stronglyRayleigh {E : Type*} [Fintype E] [DecidableEq E]
    {μ : Finset E → ℝ} (hμ : IsStronglyRayleigh μ) :
    ∀ A B : Finset E, Disjoint A B →
      (∑ S : Finset E with A ∪ B ⊆ S, μ S) ≤
        (∑ S : Finset E with A ⊆ S, μ S) * (∑ S : Finset E with B ⊆ S, μ S) := by
  let M : Finset E → ℝ := fun C => ∑ S : Finset E with C ⊆ S, μ S
  have hM_nn : ∀ C, 0 ≤ M C := fun C => Finset.sum_nonneg fun S _ => hμ.1 S
  have hM_anti : ∀ {C₁ C₂ : Finset E}, C₁ ⊆ C₂ → M C₂ ≤ M C₁ := fun hsub =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub.trans (Finset.mem_filter.mp hS).2⟩)
      (fun S _ _ => hμ.1 S)
  have hM_empty : M ∅ = 1 := by
    simp [M, hμ.2.1]
  have hst : GenPolyStable μ := Or.inr hμ.2.2
  -- Key 2-element conditioned inequality `(+)` for all `C` and distinct `i, j ∉ C`:
  have hpair : ∀ (C : Finset E) (i j : E), i ≠ j → i ∉ C → j ∉ C →
      M (insert i (insert j C)) * M C ≤ M (insert i C) * M (insert j C) := by
    intro C i j hij hiC hjC
    rcases exists_deriv_finset C hst with ⟨cC, hstC, hvalC⟩
    have hbr := branden_rayleigh_of_genPolyStable hstC i j hij (fun _ => 1)
    rw [pderiv_genPoly, pderiv_genPoly, pderiv_genPoly] at hbr
    have h0 : eval (fun _ => (1 : ℝ)) (genPoly cC) = M C := eval_one_deriv_finset C μ cC hvalC
    have hi_val : ∀ S, derivCoeff i cC S = if Disjoint (insert i C) S then μ (S ∪ insert i C) else 0 := by
      intro S
      by_cases hiS : i ∈ S
      · have hnd : ¬ Disjoint (insert i C) S := by
          rw [Finset.disjoint_insert_left]; intro h; exact h.1 hiS
        simp [derivCoeff, hiS, hnd]
      · simp only [derivCoeff, hiS, ↓reduceIte, hvalC (insert i S), Finset.disjoint_insert_left,
          Finset.disjoint_insert_right, hiC, not_false_eq_true, true_and]
        by_cases hCS : Disjoint C S
        · simp [hCS, Finset.insert_union, Finset.union_insert]
        · simp [hCS]
    have hj_val : ∀ S, derivCoeff j cC S = if Disjoint (insert j C) S then μ (S ∪ insert j C) else 0 := by
      intro S
      by_cases hjS : j ∈ S
      · have hnd : ¬ Disjoint (insert j C) S := by
          rw [Finset.disjoint_insert_left]; intro h; exact h.1 hjS
        simp [derivCoeff, hjS, hnd]
      · simp only [derivCoeff, hjS, ↓reduceIte, hvalC (insert j S), Finset.disjoint_insert_left,
          Finset.disjoint_insert_right, hjC, not_false_eq_true, true_and]
        by_cases hCS : Disjoint C S
        · simp [hCS, Finset.insert_union, Finset.union_insert]
        · simp [hCS]
    have hij_val : ∀ S, derivCoeff i (derivCoeff j cC) S =
        if Disjoint (insert i (insert j C)) S then μ (S ∪ insert i (insert j C)) else 0 := by
      intro S
      have hi_jC : i ∉ insert j C := by simp [hij, hiC]
      by_cases hiS : i ∈ S
      · have hnd : ¬ Disjoint (insert i (insert j C)) S := by
          rw [Finset.disjoint_insert_left]; intro h; exact h.1 hiS
        simp [derivCoeff, hiS, hnd]
      · simp only [derivCoeff, hiS, ↓reduceIte]
        have hstep := hj_val (insert i S)
        dsimp only [derivCoeff] at hstep
        rw [hstep]
        simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right, hiS, hi_jC,
          not_false_eq_true, true_and]
        by_cases hJ : Disjoint (insert j C) S
        · have hJ' : j ∉ S ∧ Disjoint C S := Finset.disjoint_insert_left.mp hJ
          simp [hJ', Finset.insert_union, Finset.union_insert, Finset.insert_comm]
        · have hJ' : ¬ (j ∉ S ∧ Disjoint C S) := fun h => hJ (Finset.disjoint_insert_left.mpr h)
          simp [hJ']
    rw [h0, eval_one_deriv_finset (insert i C) μ _ hi_val,
      eval_one_deriv_finset (insert j C) μ _ hj_val,
      eval_one_deriv_finset (insert i (insert j C)) μ _ hij_val] at hbr
    linarith
  -- Step 1 (division-free induction on `B`): for `a ∉ C`, `Disjoint (insert a C) B`:
  -- `M (insert a (C ∪ B)) * M C ≤ M (insert a C) * M (C ∪ B)`.
  have hstep1 : ∀ (B C : Finset E) (a : E), a ∉ C → a ∉ B → Disjoint C B →
      M (insert a (C ∪ B)) * M C ≤ M (insert a C) * M (C ∪ B) := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
        intro C a _ _ _
        simp [mul_comm]
    | @insert b B hb ih =>
        intro C a haC haB hCB
        have hab : a ≠ b := fun h => haB (h ▸ Finset.mem_insert_self b B)
        have haB' : a ∉ B := fun h => haB (Finset.mem_insert_of_mem h)
        have hbC : b ∉ C := Finset.disjoint_right.mp hCB (Finset.mem_insert_self b B)
        have hCB' : Disjoint C B := Finset.disjoint_of_subset_right (Finset.subset_insert b B) hCB
        have hIH := ih C a haC haB' hCB'
        have haCB : a ∉ C ∪ B := by simp [haC, haB']
        have hbCB : b ∉ C ∪ B := by simp [hbC, hb]
        have h2 := hpair (C ∪ B) a b hab haCB hbCB
        have hEq2 : C ∪ insert b B = insert b (C ∪ B) := by simp only [Finset.union_insert]
        have hEq1 : insert a (C ∪ insert b B) = insert a (insert b (C ∪ B)) := by rw [hEq2]
        rw [hEq1, hEq2]
        by_cases h0 : M (C ∪ B) = 0
        · have hzero_lhs : M (insert a (insert b (C ∪ B))) = 0 :=
            le_antisymm
              ((hM_anti (Finset.subset_insert b _ |>.trans (Finset.subset_insert a _))).trans (le_of_eq h0))
              (hM_nn _)
          rw [hzero_lhs, zero_mul]
          exact mul_nonneg (hM_nn _) (hM_nn _)
        · have hpos : 0 < M (C ∪ B) := lt_of_le_of_ne (hM_nn _) (Ne.symm h0)
          have hmul : M (insert a (insert b (C ∪ B))) * M C * M (C ∪ B) ≤
              M (insert a C) * M (insert b (C ∪ B)) * M (C ∪ B) := by
            calc M (insert a (insert b (C ∪ B))) * M C * M (C ∪ B)
                = (M (insert a (insert b (C ∪ B))) * M (C ∪ B)) * M C := by ring
              _ ≤ (M (insert a (C ∪ B)) * M (insert b (C ∪ B))) * M C :=
                  mul_le_mul_of_nonneg_right h2 (hM_nn C)
              _ = (M (insert a (C ∪ B)) * M C) * M (insert b (C ∪ B)) := by ring
              _ ≤ (M (insert a C) * M (C ∪ B)) * M (insert b (C ∪ B)) :=
                  mul_le_mul_of_nonneg_right hIH (hM_nn _)
              _ = M (insert a C) * M (insert b (C ∪ B)) * M (C ∪ B) := by ring
          exact le_of_mul_le_mul_right hmul hpos
  -- Step 2 (division-free induction on `A`): `M (A ∪ B) ≤ M A * M B`.
  intro A B hAB
  change M (A ∪ B) ≤ M A * M B
  induction A using Finset.induction_on with
  | empty =>
      rw [Finset.empty_union, hM_empty, one_mul]
  | @insert a A ha ih =>
      have haB : a ∉ B := Finset.disjoint_left.mp hAB (Finset.mem_insert_self a A)
      have hAB' : Disjoint A B := Finset.disjoint_of_subset_left (Finset.subset_insert a A) hAB
      have hIH := ih hAB'
      have h1 := hstep1 B A a ha haB hAB'
      rw [Finset.insert_union]
      by_cases h0 : M A = 0
      · have hzero_lhs : M (insert a (A ∪ B)) = 0 :=
          le_antisymm
            ((hM_anti (Finset.subset_union_left.trans (Finset.subset_insert a _))).trans (le_of_eq h0))
            (hM_nn _)
        rw [hzero_lhs]
        exact mul_nonneg (hM_nn _) (hM_nn _)
      · have hpos : 0 < M A := lt_of_le_of_ne (hM_nn A) (Ne.symm h0)
        have hmul : M (insert a (A ∪ B)) * M A ≤ M (insert a A) * M B * M A := by
          calc M (insert a (A ∪ B)) * M A
              ≤ M (insert a A) * M (A ∪ B) := h1
            _ ≤ M (insert a A) * (M A * M B) := mul_le_mul_of_nonneg_left hIH (hM_nn _)
            _ = M (insert a A) * M B * M A := by ring
        exact le_of_mul_le_mul_right hmul hpos

end Lyons1406DppMixture
