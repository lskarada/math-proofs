module

public import Lyons1406DppMixture.Contraction
public import Lyons1406DppMixture.Defs
public import Lyons1406DppMixture.Determinant
public import Lyons1406DppMixture.Rayleigh
public import Mathlib.Tactic.Ring

/-!
# Step 5: Inductive Pairwise Contraction and Assembly of Main Theorems

Assembles the full proof of Russell Lyons's ICM 2014 §2.5 open question:
- `pairPoly` / `diagPoly` and `diagPoly_stable`: `m`-step inductive application of
  `contraction_lemma` eliminating all `(w_k, y_k)` pairs to yield the diagonal contraction.
- `isStronglyRayleigh_of_isDetProb`: every Hermitian PSD determinantal probability measure is
  Strongly Rayleigh (Claims 1a & 1b).
- `lyons_1406_sr_mixture_strongly_rayleigh_impl`: general Strongly Rayleigh mixing law theorem.
- `lyons_1406_dpp_mixture_strongly_rayleigh_impl`: main theorem for determinantal mixing laws.
-/

@[expose] public section

open Matrix MvPolynomial
open scoped ComplexOrder

namespace Lyons1406DppMixture

/-- Pairwise multiaffine generating polynomial in `(w, y, z) ∈ ℂ^m × ℂ^m × ℂ^E`. -/
noncomputable def pairPoly {E : Type*} (m : ℕ)
    (c : Finset (Fin m) → Finset (Fin m) → MvPolynomial E ℂ) :
    MvPolynomial (Fin m ⊕ Fin m ⊕ E) ℂ :=
  ∑ K : Finset (Fin m), ∑ J : Finset (Fin m),
    rename (fun e => Sum.inr (Sum.inr e)) (c K J) *
      (∏ k ∈ K, X (Sum.inl k)) * (∏ k ∈ Jᶜ, X (Sum.inr (Sum.inl k)))

/-- Diagonal contraction `∑_K c K K ∈ ℂ[z_e]` obtained from `pairPoly m c`. -/
noncomputable def diagPoly {E : Type*} (m : ℕ)
    (c : Finset (Fin m) → Finset (Fin m) → MvPolynomial E ℂ) :
    MvPolynomial E ℂ :=
  ∑ K : Finset (Fin m), c K K

lemma eval_pairPoly {E : Type*} (m : ℕ)
    (c : Finset (Fin m) → Finset (Fin m) → MvPolynomial E ℂ)
    (w y : Fin m → ℂ) (z : E → ℂ) :
    eval (Sum.elim w (Sum.elim y z)) (pairPoly m c) =
      ∑ K : Finset (Fin m), ∑ J : Finset (Fin m),
        eval z (c K J) * (∏ k ∈ K, w k) * (∏ k ∈ Jᶜ, y k) := by
  simp only [pairPoly, map_sum, map_mul, map_prod, eval_rename, eval_X, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]

private lemma pairPoly_eq_zero_imp_diagPoly {E : Type*} [Fintype E]
    (m : ℕ) (c : Finset (Fin m) → Finset (Fin m) → MvPolynomial E ℂ)
    (h0 : pairPoly m c = 0) :
    diagPoly m c = 0 := by
  have heval_zero : ∀ z : E → ℂ, eval z (diagPoly m c) = 0 := by
    intro z
    have hwy : ∀ w y : Fin m → ℂ,
        (∑ K : Finset (Fin m), (∑ J : Finset (Fin m), eval z (c K J) * ∏ k ∈ Jᶜ, y k) *
          ∏ k ∈ K, w k) = 0 := by
      intro w y
      have h := congrArg (eval (Sum.elim w (Sum.elim y z))) h0
      rw [eval_pairPoly, map_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => ?_
      ring
    have hK_zero : ∀ K : Finset (Fin m), ∀ y : Fin m → ℂ,
        (∑ J : Finset (Fin m), eval z (c K J) * ∏ k ∈ Jᶜ, y k) = 0 := by
      intro K y
      have h := multiaffine_coeff_unique
        (fun K' => ∑ J : Finset (Fin m), eval z (c K' J) * ∏ k ∈ Jᶜ, y k)
        (fun _ => 0)
        (fun w => by simpa using hwy w y) K
      exact h
    have hKJ_zero : ∀ K J : Finset (Fin m), eval z (c K J) = 0 := by
      intro K J
      let eCompl : Finset (Fin m) ≃ Finset (Fin m) :=
        { toFun := compl, invFun := compl, left_inv := compl_compl, right_inv := compl_compl }
      have h := multiaffine_coeff_unique
        (fun R => eval z (c K Rᶜ))
        (fun _ => 0)
        (fun y => by
          have hsum : (∑ R : Finset (Fin m), eval z (c K Rᶜ) * ∏ k ∈ R, y k) =
              ∑ J' : Finset (Fin m), eval z (c K J') * ∏ k ∈ J'ᶜ, y k := by
            refine Fintype.sum_equiv eCompl _ _ fun R => ?_
            simp [eCompl]
          rw [hsum, hK_zero K y]
          simp) Jᶜ
      simpa using h
    simp only [diagPoly, map_sum]
    exact Finset.sum_eq_zero fun K _ => hKJ_zero K K
  by_contra hne
  rcases mvPoly_exists_uhp_ne_zero hne with ⟨z, _, hz⟩
  exact hz (heval_zero z)

/-- Helper: splitting a `Finset (Fin (m + 1))` sum into `0 ∉ S` and `0 ∈ S` via `Fin.succEmb m`. -/
private lemma sum_finset_fin_succ {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : Finset (Fin (m + 1)) → α) :
    (∑ S : Finset (Fin (m + 1)), f S) =
      (∑ S : Finset (Fin m), f (S.map (Fin.succEmb m))) +
      (∑ S : Finset (Fin m), f (insert 0 (S.map (Fin.succEmb m)))) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun S : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ S)]
  congr 1
  · symm
    refine Finset.sum_bij (fun S _ => S.map (Fin.succEmb m))
      (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun S₁ _ S₂ _ hEq => Finset.map_injective (Fin.succEmb m) hEq)
      (fun T hT => by
        have h0 : (0 : Fin (m + 1)) ∉ T := (Finset.mem_filter.mp hT).2
        refine ⟨Finset.univ.filter (fun k : Fin m => k.succ ∈ T), Finset.mem_univ _, ?_⟩
        ext x
        refine Fin.cases ?_ ?_ x
        · simp [h0]
        · intro k; simp)
      (fun _ _ => rfl)
  · symm
    refine Finset.sum_bij (fun S _ => insert 0 (S.map (Fin.succEmb m)))
      (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr (Finset.mem_insert_self 0 _)⟩)
      (fun S₁ _ S₂ _ hEq => by
        have h1 : (0 : Fin (m + 1)) ∉ S₁.map (Fin.succEmb m) := by simp
        have h2 : (0 : Fin (m + 1)) ∉ S₂.map (Fin.succEmb m) := by simp
        have he := congrArg (fun X => X.erase 0) hEq
        rw [Finset.erase_insert h1, Finset.erase_insert h2] at he
        exact Finset.map_injective (Fin.succEmb m) he)
      (fun T hT => by
        have h0 : (0 : Fin (m + 1)) ∈ T := not_not.mp (Finset.mem_filter.mp hT).2
        refine ⟨Finset.univ.filter (fun k : Fin m => k.succ ∈ T), Finset.mem_univ _, ?_⟩
        ext x
        refine Fin.cases ?_ ?_ x
        · simp [h0]
        · intro k; simp)
      (fun _ _ => rfl)

private lemma prod_compl_map_succ {m : ℕ} (J : Finset (Fin m)) (y0 : ℂ) (y : Fin m → ℂ) :
    (∏ k ∈ (J.map (Fin.succEmb m))ᶜ, Fin.cons y0 y k) = y0 * ∏ k ∈ Jᶜ, y k := by
  have hcompl : (J.map (Fin.succEmb m))ᶜ = insert 0 ((Jᶜ).map (Fin.succEmb m)) := by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp
    · intro k; simp
  have h0not : (0 : Fin (m + 1)) ∉ (Jᶜ).map (Fin.succEmb m) := by simp
  rw [hcompl, Finset.prod_insert h0not, Fin.cons_zero, Finset.prod_map]
  simp

private lemma prod_compl_insert_zero_map_succ {m : ℕ} (J : Finset (Fin m)) (y0 : ℂ) (y : Fin m → ℂ) :
    (∏ k ∈ (insert 0 (J.map (Fin.succEmb m)))ᶜ, Fin.cons y0 y k) = ∏ k ∈ Jᶜ, y k := by
  have hcompl : (insert 0 (J.map (Fin.succEmb m)))ᶜ = (Jᶜ).map (Fin.succEmb m) := by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp
    · intro k; simp
  rw [hcompl, Finset.prod_map]
  simp

/-- **Step 5 (Inductive Contraction):** If `pairPoly m c` has no zeros on `ℍ_+^{2m + |E|}`,
then its diagonal contraction `diagPoly m c` is either `0` or has no zeros on `ℍ_+^E`. -/
theorem diagPoly_stable {E : Type*} [Fintype E] :
    ∀ (m : ℕ) (c : Finset (Fin m) → Finset (Fin m) → MvPolynomial E ℂ),
      (∀ (w y : Fin m → ℂ) (z : E → ℂ),
        (∀ k, 0 < (w k).im) → (∀ k, 0 < (y k).im) → (∀ e, 0 < (z e).im) →
        eval (Sum.elim w (Sum.elim y z)) (pairPoly m c) ≠ 0) →
      diagPoly m c = 0 ∨ ∀ z : E → ℂ, (∀ e, 0 < (z e).im) → eval z (diagPoly m c) ≠ 0
  | 0, c, hst => by
      right
      intro z hz
      have h := hst Fin.elim0 Fin.elim0 z (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) hz
      rw [eval_pairPoly] at h
      have huniq : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext S
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Finset.eq_empty_of_isEmpty S
      have hce : (∅ᶜ : Finset (Fin 0)) = ∅ := Finset.eq_empty_of_isEmpty _
      simp only [diagPoly, huniq, Finset.sum_singleton, hce, Finset.prod_empty,
        mul_one] at h ⊢
      exact h
  | m + 1, c, hst => by
      let A := pairPoly m (fun K J => c (K.map (Fin.succEmb m)) (insert 0 (J.map (Fin.succEmb m))))
      let B := pairPoly m (fun K J => c (insert 0 (K.map (Fin.succEmb m))) (insert 0 (J.map (Fin.succEmb m))))
      let Cpoly := pairPoly m (fun K J => c (K.map (Fin.succEmb m)) (J.map (Fin.succEmb m)))
      let D := pairPoly m (fun K J => c (insert 0 (K.map (Fin.succEmb m))) (J.map (Fin.succEmb m)))
      have hAB : ∀ (w0 y0 : ℂ) (ξ : Fin m ⊕ Fin m ⊕ E → ℂ),
          0 < w0.im → 0 < y0.im → (∀ j, 0 < (ξ j).im) →
          eval ξ A + eval ξ B * w0 + eval ξ Cpoly * y0 + eval ξ D * (w0 * y0) ≠ 0 := by
        intro w0 y0 ξ hw0 hy0 hξ
        let w : Fin m → ℂ := fun k => ξ (Sum.inl k)
        let y : Fin m → ℂ := fun k => ξ (Sum.inr (Sum.inl k))
        let z : E → ℂ := fun e => ξ (Sum.inr (Sum.inr e))
        have hξ_eq : ξ = Sum.elim w (Sum.elim y z) := by
          funext x
          rcases x with k | (k | e) <;> rfl
        have hfull := hst (Fin.cons w0 w) (Fin.cons y0 y) z
          (Fin.cases hw0 (fun k => hξ (Sum.inl k)))
          (Fin.cases hy0 (fun k => hξ (Sum.inr (Sum.inl k))))
          (fun e => hξ (Sum.inr (Sum.inr e)))
        have hsplit : eval (Sum.elim (Fin.cons w0 w) (Sum.elim (Fin.cons y0 y) z)) (pairPoly (m + 1) c) =
            eval ξ A + eval ξ B * w0 + eval ξ Cpoly * y0 + eval ξ D * (w0 * y0) := by
          rw [hξ_eq, eval_pairPoly, eval_pairPoly, eval_pairPoly, eval_pairPoly, eval_pairPoly]
          rw [sum_finset_fin_succ]
          simp_rw [sum_finset_fin_succ]
          have h0not : ∀ K : Finset (Fin m), (0 : Fin (m + 1)) ∉ K.map (Fin.succEmb m) := fun _ => by simp
          simp only [Finset.prod_map, Fin.coe_succEmb, Fin.cons_succ,
            Finset.prod_insert (h0not _), Fin.cons_zero,
            prod_compl_map_succ, prod_compl_insert_zero_map_succ]
          simp only [Finset.sum_add_distrib, Finset.sum_mul]
          have hterm1 : (∑ K : Finset (Fin m), ∑ J : Finset (Fin m),
              eval z (c (K.map (Fin.succEmb m)) (J.map (Fin.succEmb m))) *
                (∏ x ∈ K, w x) * (y0 * ∏ x ∈ Jᶜ, y x)) =
              (∑ K : Finset (Fin m), ∑ J : Finset (Fin m),
              eval z (c (K.map (Fin.succEmb m)) (J.map (Fin.succEmb m))) *
                (∏ x ∈ K, w x) * (∏ x ∈ Jᶜ, y x) * y0) := by
            refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun J _ => by ring
          have hterm2 : (∑ K : Finset (Fin m), ∑ J : Finset (Fin m),
              eval z (c (insert 0 (K.map (Fin.succEmb m))) (J.map (Fin.succEmb m))) *
                (w0 * ∏ x ∈ K, w x) * (y0 * ∏ x ∈ Jᶜ, y x)) =
              (∑ K : Finset (Fin m), ∑ J : Finset (Fin m),
              eval z (c (insert 0 (K.map (Fin.succEmb m))) (J.map (Fin.succEmb m))) *
                (∏ x ∈ K, w x) * (∏ x ∈ Jᶜ, y x) * (w0 * y0)) := by
            refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun J _ => by ring
          have hterm3 : (∑ K : Finset (Fin m), ∑ J : Finset (Fin m),
              eval z (c (insert 0 (K.map (Fin.succEmb m))) (insert 0 (J.map (Fin.succEmb m)))) *
                (w0 * ∏ x ∈ K, w x) * (∏ x ∈ Jᶜ, y x)) =
              (∑ K : Finset (Fin m), ∑ J : Finset (Fin m),
              eval z (c (insert 0 (K.map (Fin.succEmb m))) (insert 0 (J.map (Fin.succEmb m)))) *
                (∏ x ∈ K, w x) * (∏ x ∈ Jᶜ, y x) * w0) := by
            refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun J _ => by ring
          rw [hterm1, hterm2, hterm3]
          abel
        rw [← hsplit]
        exact hfull
      let c' : Finset (Fin m) → Finset (Fin m) → MvPolynomial E ℂ := fun K J =>
        c (insert 0 (K.map (Fin.succEmb m))) (insert 0 (J.map (Fin.succEmb m))) +
        c (K.map (Fin.succEmb m)) (J.map (Fin.succEmb m))
      have hBC : B + Cpoly = pairPoly m c' := by
        simp only [B, Cpoly, pairPoly, c', map_add, add_mul, Finset.sum_add_distrib]
      have hdiag : diagPoly (m + 1) c = diagPoly m c' := by
        simp only [diagPoly, c', sum_finset_fin_succ, Finset.sum_add_distrib, add_comm]
      rw [hdiag]
      rcases contraction_lemma A B Cpoly D hAB with hzero | hst'
      · left
        rw [hBC] at hzero
        exact pairPoly_eq_zero_imp_diagPoly m c' hzero
      · apply diagPoly_stable m c'
        intro w y z hw hy hz
        rw [← hBC]
        exact hst' (Sum.elim w (Sum.elim y z)) (fun x => by rcases x with k | (k | e) <;> simp [*])

/-- Helper: every `IsDetProb K p` sums to `1` (from `R = ∅`). -/
lemma sum_isDetProb_eq_one {E : Type*} [Fintype E] [DecidableEq E]
    {K : Matrix E E ℂ} {p : Finset E → ℝ} (hp : IsDetProb K p) :
    (∑ S : Finset E, p S) = 1 := by
  have h0 := hp.2 ∅
  simp only [Finset.empty_subset, Finset.filter_true] at h0
  rw [Matrix.det_isEmpty] at h0
  have hcast : ((∑ S : Finset E, p S : ℝ) : ℂ) = (1 : ℂ) := by
    simpa using h0
  exact Complex.ofReal_injective hcast

/-- Every Hermitian PSD determinantal probability measure is Strongly Rayleigh (Claim 1). -/
theorem isStronglyRayleigh_of_isDetProb {E : Type*} [Fintype E] [DecidableEq E]
    {D : Matrix E E ℂ} (hD : D.PosSemidef) {p : Finset E → ℝ} (hp : IsDetProb D p) :
    IsStronglyRayleigh p := by
  refine ⟨hp.1, sum_isDetProb_eq_one hp, fun w hw => ?_⟩
  rw [genPoly_isDetProb_eq_det hp w]
  exact det_one_sub_add_mul_diagonal_ne_zero hD hw

/-- **Generalization:** Strong Rayleighness, Brändén's inequality, and negative correlations hold
whenever the mixing law `pI` on `2^ι` is any Strongly Rayleigh measure. -/
theorem lyons_1406_sr_mixture_strongly_rayleigh_impl
    {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (U : Matrix E ι ℂ) (hU : Uᴴ * U = 1)
    (pI : Finset ι → ℝ) (hpI : IsStronglyRayleigh pI) (pH : Finset ι → Finset E → ℝ)
    (hpH : ∀ K, IsDetProb (U * diagonal (fun k => if k ∈ K then (1 : ℂ) else 0) * Uᴴ) (pH K)) :
    let μ : Finset E → ℝ := fun S => ∑ K : Finset ι, pI K * pH K S
    IsStronglyRayleigh μ ∧
    (∀ i j : E, i ≠ j → ∀ x : E → ℝ,
      eval x (genPoly μ) * eval x (pderiv i (pderiv j (genPoly μ))) ≤
        eval x (pderiv i (genPoly μ)) * eval x (pderiv j (genPoly μ))) ∧
    (∀ A B : Finset E, Disjoint A B →
      (∑ S : Finset E with A ∪ B ⊆ S, μ S) ≤
        (∑ S : Finset E with A ⊆ S, μ S) * (∑ S : Finset E with B ⊆ S, μ S)) := by
  intro μ
  have hμ_nn : ∀ S : Finset E, 0 ≤ μ S :=
    fun S => Finset.sum_nonneg fun K _ => mul_nonneg (hpI.1 K) ((hpH K).1 S)
  have hμ_sum : ∑ S : Finset E, μ S = 1 := by
    calc ∑ S : Finset E, μ S
        = ∑ S : Finset E, ∑ K : Finset ι, pI K * pH K S := rfl
      _ = ∑ K : Finset ι, ∑ S : Finset E, pI K * pH K S := Finset.sum_comm
      _ = ∑ K : Finset ι, pI K * ∑ S : Finset E, pH K S := by
          refine Finset.sum_congr rfl fun K _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ K : Finset ι, pI K * 1 := by
          refine Finset.sum_congr rfl fun K _ => by rw [sum_isDetProb_eq_one (hpH K)]
      _ = 1 := by simpa using hpI.2.1
  -- Reduce `ι` to `Fin m` via `e : Fin m ≃ ι` and apply `diagPoly_stable`.
  let m : ℕ := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let c : Finset (Fin m) → Finset (Fin m) → MvPolynomial E ℂ := fun K J =>
    C (pI (K.map e.toEmbedding) : ℂ) *
      (genPoly (pH (J.map e.toEmbedding))).map (algebraMap ℝ ℂ)
  let hfinset_equiv : Finset (Fin m) ≃ Finset ι :=
    { toFun := fun K => K.map e.toEmbedding
      invFun := fun K => K.map e.symm.toEmbedding
      left_inv := fun K => by ext k; simp
      right_inv := fun K => by ext k; simp }
  have hdiag_eval : ∀ z : E → ℂ, eval z (diagPoly m c) = aeval z (genPoly μ) := by
    intro z
    have h1 : eval z (diagPoly m c) =
        ∑ K : Finset ι, (pI K : ℂ) * aeval z (genPoly (pH K)) := by
      simp only [diagPoly, map_sum, c, map_mul, eval_C, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact Fintype.sum_equiv hfinset_equiv _ _ fun K => rfl
    rw [h1]
    simp only [genPoly, μ, map_sum, map_mul, aeval_C, map_prod, aeval_X,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun K _ => by ring
  have hpair_ne : ∀ (w y : Fin m → ℂ) (z : E → ℂ),
      (∀ k, 0 < (w k).im) → (∀ k, 0 < (y k).im) → (∀ x, 0 < (z x).im) →
      eval (Sum.elim w (Sum.elim y z)) (pairPoly m c) ≠ 0 := by
    intro w y z hw hy hz
    rw [eval_pairPoly]
    have hfac : (∑ K : Finset (Fin m), ∑ J : Finset (Fin m),
          eval z (c K J) * (∏ k ∈ K, w k) * (∏ k ∈ Jᶜ, y k)) =
        aeval (w ∘ e.symm) (genPoly pI) *
          (diagonal (y ∘ e.symm) + Uᴴ * diagonal z * U).det := by
      have hL : (∑ K : Finset (Fin m), ∑ J : Finset (Fin m),
            eval z (c K J) * (∏ k ∈ K, w k) * (∏ k ∈ Jᶜ, y k)) =
          (∑ K : Finset (Fin m), (pI (K.map e.toEmbedding) : ℂ) * ∏ k ∈ K, w k) *
          (∑ J : Finset (Fin m), (∏ k ∈ Jᶜ, y k) * aeval z (genPoly (pH (J.map e.toEmbedding)))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        simp only [c, map_mul, eval_C, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
        ring
      rw [hL]
      congr 1
      · simp only [genPoly, map_sum, map_mul, aeval_C, map_prod, aeval_X,
          Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
        refine Fintype.sum_equiv hfinset_equiv _ _ fun K => ?_
        simp [hfinset_equiv]
      · rw [det_diagonal_add]
        refine Fintype.sum_equiv hfinset_equiv _ _ fun J => ?_
        have hcompl_eq : (J.map e.toEmbedding)ᶜ = (Jᶜ).map e.toEmbedding := by
          ext k
          simp only [Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · intro h
            exact ⟨e.symm k, fun hmem => h ⟨e.symm k, hmem, e.apply_symm_apply k⟩, e.apply_symm_apply k⟩
          · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
            exact ha (e.injective hEq ▸ hb)
        rw [genPoly_proj_dpp_eq_det U hU (J.map e.toEmbedding) (hpH (J.map e.toEmbedding)) z]
        change (∏ k ∈ Jᶜ, y k) * _ = (∏ x ∈ (J.map e.toEmbedding)ᶜ, y (e.symm x)) * _
        congr 1
        rw [hcompl_eq, Finset.prod_map]
        simp
    rw [hfac]
    exact mul_ne_zero (hpI.2.2 (w ∘ e.symm) (fun k => hw (e.symm k)))
      (det_diagonal_add_conjTranspose_mul_ne_zero U (fun k => hy (e.symm k)) hz)
  have hsr : IsStronglyRayleigh μ := by
    refine ⟨hμ_nn, hμ_sum, ?_⟩
    rcases diagPoly_stable m c hpair_ne with h0 | hst
    · exfalso
      have h1 : eval (fun _ : E => (1 : ℂ)) (diagPoly m c) = 0 := by rw [h0, map_zero]
      rw [hdiag_eval] at h1
      have hval1 : aeval (fun _ : E => (1 : ℂ)) (genPoly μ) = 1 := by
        simp only [genPoly, map_sum, map_mul, aeval_C, map_prod, aeval_X,
          Finset.prod_const_one, mul_one, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
        rw [← Complex.ofReal_sum, hμ_sum, Complex.ofReal_one]
      rw [hval1] at h1
      exact one_ne_zero h1
    · intro z hz
      rw [← hdiag_eval z]
      exact hst z hz
  refine ⟨hsr, ?_, neg_corr_of_stronglyRayleigh hsr⟩
  intro i j hij x
  exact branden_rayleigh_of_genPolyStable (Or.inr hsr.2.2) i j hij x

/-- **Main Theorem (Lyons, ICM 2014, §2.5, `arXiv:1406.2707`):**
Determinantal mixtures of projection DPPs are Strongly Rayleigh, satisfy Brändén's Strong
Rayleigh inequality for all `x ∈ ℝ^E`, and have negative correlations for all disjoint `A, B ⊆ E`. -/
theorem lyons_1406_dpp_mixture_strongly_rayleigh_impl
    {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (U : Matrix E ι ℂ) (hU : Uᴴ * U = 1)
    (D : Matrix ι ι ℂ) (hD0 : D.PosSemidef) (_hD1 : (1 - D).PosSemidef)
    (pD : Finset ι → ℝ) (hpD : IsDetProb D pD) (pH : Finset ι → Finset E → ℝ)
    (hpH : ∀ K, IsDetProb (U * diagonal (fun k => if k ∈ K then (1 : ℂ) else 0) * Uᴴ) (pH K)) :
    let μ : Finset E → ℝ := fun S => ∑ K : Finset ι, pD K * pH K S
    IsStronglyRayleigh μ ∧
    (∀ i j : E, i ≠ j → ∀ x : E → ℝ,
      eval x (genPoly μ) * eval x (pderiv i (pderiv j (genPoly μ))) ≤
        eval x (pderiv i (genPoly μ)) * eval x (pderiv j (genPoly μ))) ∧
    (∀ A B : Finset E, Disjoint A B →
      (∑ S : Finset E with A ∪ B ⊆ S, μ S) ≤
        (∑ S : Finset E with A ⊆ S, μ S) * (∑ S : Finset E with B ⊆ S, μ S)) :=
  lyons_1406_sr_mixture_strongly_rayleigh_impl U hU pD
    (isStronglyRayleigh_of_isDetProb hD0 hpD) pH hpH

end Lyons1406DppMixture
