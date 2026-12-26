module

public import Alishahi2006SrMajorization.Defs
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Nth
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic

@[expose] public section

open scoped Matrix

namespace Alishahi2006SrMajorization

/-! ### Elementary Properties of Majorization -/

lemma Majorizes.refl {α : Type*} [Fintype α] (x : α → ℝ) : Majorizes x x :=
  ⟨rfl, fun S => ⟨S, rfl, le_rfl⟩⟩

lemma Majorizes.trans {α : Type*} [Fintype α] {z y x : α → ℝ}
    (hzy : Majorizes z y) (hyx : Majorizes y x) : Majorizes z x := by
  refine ⟨hyx.1.trans hzy.1, fun S => ?_⟩
  obtain ⟨T, hTS, hST⟩ := hyx.2 S
  obtain ⟨U, hUT, hTU⟩ := hzy.2 T
  exact ⟨U, hUT.trans hTS, hST.trans hTU⟩

lemma Majorizes.congr {α : Type*} [Fintype α] {y y' x x' : α → ℝ}
    (hy : ∀ a, y a = y' a) (hx : ∀ a, x a = x' a) (h : Majorizes y x) : Majorizes y' x' := by
  have hyeq : y = y' := funext hy
  have hxeq : x = x' := funext hx
  rwa [← hyeq, ← hxeq]

lemma Majorizes.smul_nonneg {α : Type*} [Fintype α] {y x : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : Majorizes y x) :
    Majorizes (fun a => c * y a) (fun a => c * x a) := by
  refine ⟨?_, fun S => ?_⟩
  · simp only [← Finset.mul_sum, h.1]
  · obtain ⟨T, hcard, hle⟩ := h.2 S
    refine ⟨T, hcard, ?_⟩
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hle hc

lemma Majorizes.congr_equiv {α β : Type*} [Fintype α] [Fintype β]
    {y x : α → ℝ} (e₁ e₂ : β ≃ α) (h : Majorizes y x) :
    Majorizes (y ∘ e₁) (x ∘ e₂) := by
  refine ⟨?_, fun S => ?_⟩
  · calc
      ∑ b : β, x (e₂ b) = ∑ a : α, x a := Fintype.sum_equiv e₂ _ _ (fun _ => rfl)
      _ = ∑ a : α, y a := h.1
      _ = ∑ b : β, y (e₁ b) := (Fintype.sum_equiv e₁ _ _ (fun _ => rfl)).symm
  · obtain ⟨T', hcard, hle⟩ := h.2 (S.map e₂.toEmbedding)
    refine ⟨T'.map e₁.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.card_map, hcard, Finset.card_map]
    · calc
        ∑ b ∈ S, x (e₂ b) = ∑ a ∈ S.map e₂.toEmbedding, x a := by rw [Finset.sum_map]; rfl
        _ ≤ ∑ a ∈ T', y a := hle
        _ = ∑ b ∈ T'.map e₁.symm.toEmbedding, y (e₁ b) := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp

lemma Majorizes.sum_elim {α β : Type*} [Fintype α] [Fintype β]
    {y₁ x₁ : α → ℝ} {y₂ x₂ : β → ℝ}
    (h₁ : Majorizes y₁ x₁) (h₂ : Majorizes y₂ x₂) :
    Majorizes (Sum.elim y₁ y₂) (Sum.elim x₁ x₂) := by
  refine ⟨?_, fun S => ?_⟩
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h₁.1, h₂.1]
  · obtain ⟨T₁, hT₁, hle₁⟩ := h₁.2 S.toLeft
    obtain ⟨T₂, hT₂, hle₂⟩ := h₂.2 S.toRight
    refine ⟨T₁.disjSum T₂, ?_, ?_⟩
    · rw [Finset.card_disjSum, hT₁, hT₂, Finset.card_toLeft_add_card_toRight]
    · have hS : S = S.toLeft.disjSum S.toRight := S.toLeft_disjSum_toRight.symm
      conv_lhs => rw [hS]
      rw [Finset.sum_disjSum, Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      exact add_le_add hle₁ hle₂

lemma Majorizes.sigma {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {y x : (i : ι) → α i → ℝ} (h : ∀ i, Majorizes (y i) (x i)) :
    Majorizes (fun p : (i : ι) × α i => y p.1 p.2) (fun p => x p.1 p.2) := by
  classical
  refine ⟨?_, fun S => ?_⟩
  · simp only [Fintype.sum_sigma, fun i => (h i).1]
  · let S_part : (i : ι) → Finset (α i) :=
      fun i => Finset.univ.filter (fun a => (⟨i, a⟩ : (i : ι) × α i) ∈ S)
    have hT : ∀ i, ∃ T : Finset (α i), T.card = (S_part i).card ∧
        ∑ a ∈ S_part i, x i a ≤ ∑ a ∈ T, y i a :=
      fun i => (h i).2 (S_part i)
    choose T hTcard hTle using hT
    let U : Finset ((i : ι) × α i) := Finset.univ.sigma T
    have hS_eq : S = Finset.univ.sigma S_part := by
      ext ⟨i, a⟩
      simp [S_part]
    refine ⟨U, ?_, ?_⟩
    · rw [hS_eq, Finset.card_sigma, Finset.card_sigma]
      exact Finset.sum_congr rfl fun i _ => hTcard i
    · rw [hS_eq, Finset.sum_sigma, Finset.sum_sigma]
      exact Finset.sum_le_sum fun i _ => hTle i

lemma Majorizes.of_tendsto {α : Type*} [Fintype α]
    {y_seq x_seq : ℕ → α → ℝ} {y x : α → ℝ}
    (hy : ∀ a, Filter.Tendsto (fun m => y_seq m a) Filter.atTop (nhds (y a)))
    (hx : ∀ a, Filter.Tendsto (fun m => x_seq m a) Filter.atTop (nhds (x a)))
    (hmaj : ∀ m, Majorizes (y_seq m) (x_seq m)) :
    Majorizes y x := by
  classical
  refine ⟨?_, fun S => ?_⟩
  · have htx : Filter.Tendsto (fun m => ∑ a : α, x_seq m a) Filter.atTop (nhds (∑ a : α, x a)) :=
      tendsto_finsetSum _ fun a _ => hx a
    have hty : Filter.Tendsto (fun m => ∑ a : α, y_seq m a) Filter.atTop (nhds (∑ a : α, y a)) :=
      tendsto_finsetSum _ fun a _ => hy a
    have heq : (fun m => ∑ a : α, x_seq m a) = (fun m => ∑ a : α, y_seq m a) :=
      funext fun m => (hmaj m).1
    rw [heq] at htx
    exact tendsto_nhds_unique htx hty
  · choose T hTcard hTle using fun m => (hmaj m).2 S
    obtain ⟨T₀, hT₀inf_coe⟩ := Finite.exists_infinite_fiber T
    have hT₀inf : {m : ℕ | T m = T₀}.Infinite := Set.infinite_coe_iff.mp hT₀inf_coe
    obtain ⟨m₀, hm₀⟩ := hT₀inf.nonempty
    refine ⟨T₀, hm₀ ▸ hTcard m₀, ?_⟩
    have hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, T (φ k) = T₀ := by
      refine ⟨Nat.nth (fun m => T m = T₀), Nat.nth_strictMono hT₀inf, fun k => ?_⟩
      exact Nat.nth_mem_of_infinite hT₀inf k
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := hsub
    have hφ_top : Filter.Tendsto φ Filter.atTop Filter.atTop := hφ_mono.tendsto_atTop
    have htx : Filter.Tendsto (fun k => ∑ a ∈ S, x_seq (φ k) a) Filter.atTop
        (nhds (∑ a ∈ S, x a)) :=
      (tendsto_finsetSum S fun a _ => hx a).comp hφ_top
    have hty : Filter.Tendsto (fun k => ∑ a ∈ T₀, y_seq (φ k) a) Filter.atTop
        (nhds (∑ a ∈ T₀, y a)) :=
      (tendsto_finsetSum T₀ fun a _ => hy a).comp hφ_top
    refine le_of_tendsto_of_tendsto htx hty (Filter.Eventually.of_forall fun k => ?_)
    rw [← hφ_eq k]
    exact hTle (φ k)

/-! ### Multiset / Root-Tuple Permutation Helpers -/

lemma exists_equiv_of_multiset_map_eq {α β γ : Type*} [Fintype α] [Fintype β]
    {f : α → γ} {g : β → γ}
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  classical
  have hcard : ∀ c : γ, Fintype.card {a : α // f a = c} = Fintype.card {b : β // g b = c} := by
    intro c
    have hc := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at hc
    have hf : (Multiset.filter (fun a => c = f a) Finset.univ.val).card =
        Fintype.card {a : α // f a = c} := by
      rw [Fintype.card_subtype]
      have hfil : (Finset.univ.filter fun a : α => f a = c).val =
          Multiset.filter (fun a => c = f a) Finset.univ.val := by
        simp [eq_comm]
      rw [← hfil]
      rfl
    have hg : (Multiset.filter (fun b => c = g b) Finset.univ.val).card =
        Fintype.card {b : β // g b = c} := by
      rw [Fintype.card_subtype]
      have hfil : (Finset.univ.filter fun b : β => g b = c).val =
          Multiset.filter (fun b => c = g b) Finset.univ.val := by
        simp [eq_comm]
      rw [← hfil]
      rfl
    linarith
  let e : α ≃ β :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight fun c => Fintype.equivOfCardEq (hcard c)).trans
        (Equiv.sigmaFiberEquiv g))
  refine ⟨e, fun a => ?_⟩
  exact ((Fintype.equivOfCardEq (hcard (f a))) ((Equiv.sigmaFiberEquiv f).symm a).snd).2

lemma exists_perm_of_prod_X_sub_C_eq {n : ℕ} {lam₁ lam₂ : Fin n → ℝ}
    (h : ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam₁ i)) =
         ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam₂ i))) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, lam₂ (σ i) = lam₁ i := by
  have hroots : Multiset.map lam₁ Finset.univ.val = Multiset.map lam₂ Finset.univ.val := by
    have hr := congrArg Polynomial.roots h
    have hne : ∀ (lam : Fin n → ℝ),
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) ≠ 0 := fun lam =>
      Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (lam i)
    rw [Polynomial.roots_prod _ _ (hne lam₁), Polynomial.roots_prod _ _ (hne lam₂)] at hr
    simpa [Polynomial.roots_X_sub_C] using hr
  exact exists_equiv_of_multiset_map_eq hroots

/-- Product-Bernoulli weights `∏ i ∈ A, lam i * ∏ i ∈ Aᶜ, (1 - lam i)`. -/
def prodBern {n : ℕ} (lam : Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  (∏ i ∈ A, lam i) * (∏ i ∈ Aᶜ, (1 - lam i))

lemma prodBern_map_perm {n : ℕ} {lam₁ lam₂ : Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, lam₂ (σ i) = lam₁ i) (A : Finset (Fin n)) :
    prodBern lam₂ (A.map σ.toEmbedding) = prodBern lam₁ A := by
  unfold prodBern
  have hcompl : (A.map σ.toEmbedding)ᶜ = Aᶜ.map σ.toEmbedding := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hx
      refine ⟨σ.symm x, ?_, σ.apply_symm_apply x⟩
      intro hmem
      exact hx ⟨σ.symm x, hmem, σ.apply_symm_apply x⟩
    · rintro ⟨a, ha, rfl⟩ ⟨a', ha', heq⟩
      exact ha ((σ.injective heq) ▸ ha')
  rw [hcompl, Finset.prod_map, Finset.prod_map]
  simp only [Equiv.coe_toEmbedding, hσ]

/-- Permutation equivalence on `Finset (Fin n)` induced by `σ : Equiv.Perm (Fin n)`. -/
def finsetPermEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n) ≃ Finset (Fin n) where
  toFun A := A.map σ.toEmbedding
  invFun A := A.map σ.symm.toEmbedding
  left_inv A := by ext x; simp
  right_inv A := by ext x; simp

/-- Level-`k` permutation equivalence induced by `σ : Equiv.Perm (Fin n)`. -/
def levelPermEquiv {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    {A : Finset (Fin n) // A.card = k} ≃ {A : Finset (Fin n) // A.card = k} where
  toFun A := ⟨A.1.map σ.toEmbedding, by rw [Finset.card_map, A.2]⟩
  invFun A := ⟨A.1.map σ.symm.toEmbedding, by rw [Finset.card_map, A.2]⟩
  left_inv A := by apply Subtype.ext; ext x; simp
  right_inv A := by apply Subtype.ext; ext x; simp

lemma Majorizes.congr_prodBern_roots {n : ℕ} {lam₁ lam₂ : Fin n → ℝ}
    {x : Finset (Fin n) → ℝ}
    (h : ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam₁ i)) =
         ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam₂ i)))
    (hmaj : Majorizes (prodBern lam₁) x) :
    Majorizes (prodBern lam₂) x := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_prod_X_sub_C_eq h
  have h1 := hmaj.congr_equiv (finsetPermEquiv σ).symm (Equiv.refl _)
  refine h1.congr (fun A => ?_) (fun _ => rfl)
  change prodBern lam₁ (A.map σ.symm.toEmbedding) = prodBern lam₂ A
  have := prodBern_map_perm σ hσ (A.map σ.symm.toEmbedding)
  have hmap : (A.map σ.symm.toEmbedding).map σ.toEmbedding = A := by ext i; simp
  rw [hmap] at this
  exact this.symm

lemma Majorizes.congr_prodBern_level_roots {n : ℕ} {k : ℕ} {lam₁ lam₂ : Fin n → ℝ}
    {x : {A : Finset (Fin n) // A.card = k} → ℝ}
    (h : ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam₁ i)) =
         ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam₂ i)))
    (hmaj : Majorizes (fun A : {A : Finset (Fin n) // A.card = k} => prodBern lam₁ A.1) x) :
    Majorizes (fun A : {A : Finset (Fin n) // A.card = k} => prodBern lam₂ A.1) x := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_prod_X_sub_C_eq h
  have h1 := hmaj.congr_equiv (levelPermEquiv k σ).symm (Equiv.refl _)
  refine h1.congr (fun A => ?_) (fun _ => rfl)
  change prodBern lam₁ (A.1.map σ.symm.toEmbedding) = prodBern lam₂ A.1
  have := prodBern_map_perm σ hσ (A.1.map σ.symm.toEmbedding)
  have hmap : (A.1.map σ.symm.toEmbedding).map σ.toEmbedding = A.1 := by ext i; simp
  rw [hmap] at this
  exact this.symm

/-! ### Schur's Eigenvalue-Diagonal Majorization and Block-Diagonal Pinching -/

/-- Schur's theorem: for any real symmetric (`IsHermitian`) matrix `A`,
its eigenvalues majorize its diagonal entries. -/
theorem schur_majorizes_diag {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) :
    Majorizes hA.eigenvalues A.diag := by
  let U : Matrix α α ℝ := (hA.eigenvectorUnitary : Matrix α α ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU_mul' : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let P : α → α → ℝ := fun i j => (U i j) ^ 2
  have hP_nonneg : ∀ i j, 0 ≤ P i j := fun i j => sq_nonneg _
  have hP_row : ∀ i, ∑ j : α, P i j = 1 := by
    intro i
    have h := congrFun (congrFun hU_mul i) i
    simpa [P, Matrix.mul_apply, sq] using h
  have hP_col : ∀ j, ∑ i : α, P i j = 1 := by
    intro j
    have h := congrFun (congrFun hU_mul' j) j
    simpa [P, Matrix.mul_apply, sq] using h
  have hdiag : ∀ i, A.diag i = ∑ j : α, P i j * hA.eigenvalues j := by
    intro i
    change A i i = _
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, P, sq]
    refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨?_, fun S => ?_⟩
  · calc
      ∑ i : α, A.diag i = ∑ i : α, ∑ j : α, P i j * hA.eigenvalues j :=
        Finset.sum_congr rfl fun i _ => hdiag i
      _ = ∑ j : α, ∑ i : α, P i j * hA.eigenvalues j := Finset.sum_comm
      _ = ∑ j : α, (∑ i : α, P i j) * hA.eigenvalues j :=
        Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j : α, hA.eigenvalues j := by simp [hP_col]
  · rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨∅, rfl, by simp⟩
    · let e : Fin (Fintype.card α) ≃ α := Fintype.equivOfCardEq (Fintype.card_fin _)
      let m : ℕ := S.card
      have hm_pos : 0 < m := Finset.card_pos.mpr hSne
      have hm_le : m ≤ Fintype.card α := S.card_le_univ
      let T_fin : Finset (Fin (Fintype.card α)) :=
        Finset.univ.filter fun r : Fin (Fintype.card α) => r.1 < m
      have hT_fin_card : T_fin.card = m := by
        have himg : T_fin = Finset.univ.map ⟨fun i : Fin m => ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩,
            fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)⟩ := by
          ext r
          simp only [T_fin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hr; exact ⟨⟨r.1, hr⟩, rfl⟩
          · rintro ⟨i, rfl⟩; exact i.2
        rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      let T : Finset α := T_fin.map e.toEmbedding
      have hT_card : T.card = S.card := by
        rw [Finset.card_map, hT_fin_card]
      let r₀ : Fin (Fintype.card α) := ⟨m - 1, by omega⟩
      let c : ℝ := hA.eigenvalues₀ r₀
      have hT_ge : ∀ j ∈ T, c ≤ hA.eigenvalues j := by
        intro j hj
        rw [Finset.mem_map] at hj
        rcases hj with ⟨r, hr, rfl⟩
        have hlt : r.1 < m := (Finset.mem_filter.mp hr).2
        have hle : r ≤ r₀ := Fin.le_def.mpr (by dsimp [r₀]; omega)
        change hA.eigenvalues₀ r₀ ≤ hA.eigenvalues₀ (e.symm (e r))
        rw [Equiv.symm_apply_apply]
        exact hA.eigenvalues₀_antitone hle
      have hTc_le : ∀ j ∉ T, hA.eigenvalues j ≤ c := by
        intro j hj
        have hnot : e.symm j ∉ T_fin := by
          intro hmem
          exact hj (Finset.mem_map.mpr ⟨e.symm j, hmem, e.apply_symm_apply j⟩)
        have hge : m ≤ (e.symm j).1 := by
          by_contra hlt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩)
        have hle : r₀ ≤ e.symm j := Fin.le_def.mpr (by dsimp [r₀]; omega)
        exact hA.eigenvalues₀_antitone hle
      let w : α → ℝ := fun j => ∑ i ∈ S, P i j
      have hw_nonneg : ∀ j, 0 ≤ w j := fun j => Finset.sum_nonneg fun i _ => hP_nonneg i j
      have hw_le_one : ∀ j, w j ≤ 1 := fun j =>
        (Finset.sum_le_univ_sum_of_nonneg (fun i => hP_nonneg i j)).trans_eq (hP_col j)
      have hw_sum : ∑ j : α, w j = (S.card : ℝ) := by
        calc
          ∑ j : α, ∑ i ∈ S, P i j = ∑ i ∈ S, ∑ j : α, P i j := Finset.sum_comm
          _ = ∑ _i ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun i _ => hP_row i
          _ = (S.card : ℝ) := by simp
      refine ⟨T, hT_card, ?_⟩
      have hdiff : ∑ i ∈ S, A.diag i - ∑ j ∈ T, hA.eigenvalues j ≤ 0 := by
        have hrewrite : ∑ i ∈ S, A.diag i = ∑ j : α, w j * hA.eigenvalues j := by
          calc
            ∑ i ∈ S, A.diag i = ∑ i ∈ S, ∑ j : α, P i j * hA.eigenvalues j :=
              Finset.sum_congr rfl fun i _ => hdiag i
            _ = ∑ j : α, ∑ i ∈ S, P i j * hA.eigenvalues j := Finset.sum_comm
            _ = ∑ j : α, w j * hA.eigenvalues j :=
              Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        have hsplit : ∑ j : α, w j * hA.eigenvalues j =
            ∑ j ∈ T, w j * hA.eigenvalues j + ∑ j ∈ Tᶜ, w j * hA.eigenvalues j := by
          rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
        have hsplit_c : ∑ j : α, w j = ∑ j ∈ T, w j + ∑ j ∈ Tᶜ, w j := by
          rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
        have h1 : ∑ j ∈ T, (w j - 1) * hA.eigenvalues j ≤ ∑ j ∈ T, (w j - 1) * c := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hwn : w j - 1 ≤ 0 := sub_nonpos.mpr (hw_le_one j)
          exact mul_le_mul_of_nonpos_left (hT_ge j hj) hwn
        have h2 : ∑ j ∈ Tᶜ, w j * hA.eigenvalues j ≤ ∑ j ∈ Tᶜ, w j * c := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact mul_le_mul_of_nonneg_left (hTc_le j (Finset.mem_compl.mp hj)) (hw_nonneg j)
        have hcombine : ∑ i ∈ S, A.diag i - ∑ j ∈ T, hA.eigenvalues j =
            ∑ j ∈ T, (w j - 1) * hA.eigenvalues j + ∑ j ∈ Tᶜ, w j * hA.eigenvalues j := by
          rw [hrewrite, hsplit]
          have : ∑ j ∈ T, (w j - 1) * hA.eigenvalues j =
              ∑ j ∈ T, w j * hA.eigenvalues j - ∑ j ∈ T, hA.eigenvalues j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          linarith
        have hrhs : ∑ j ∈ T, (w j - 1) * c + ∑ j ∈ Tᶜ, w j * c = 0 := by
          have ha : ∑ j ∈ T, (w j - 1) * c = (∑ j ∈ T, w j - (T.card : ℝ)) * c := by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hb : ∑ j ∈ Tᶜ, w j * c = (∑ j ∈ Tᶜ, w j) * c := (Finset.sum_mul _ _ _).symm
          rw [ha, hb, ← add_mul]
          have hz : ∑ j ∈ T, w j - (T.card : ℝ) + ∑ j ∈ Tᶜ, w j = 0 := by
            rw [hT_card]
            linarith [hsplit_c, hw_sum]
          rw [hz, zero_mul]
        linarith
      linarith

/-- Block-diagonal pinching: the eigenvalues of a real symmetric block matrix
majorize the direct sum of the eigenvalues of its two diagonal blocks. -/
theorem block_pinching_majorizes {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {M : Matrix (α ⊕ β) (α ⊕ β) ℝ} (hM : M.IsHermitian) :
    have hM₀ : M.toBlocks₁₁.IsHermitian := by
      ext i j; simpa [Matrix.toBlocks₁₁] using congrFun (congrFun hM (Sum.inl i)) (Sum.inl j)
    have hM₁ : M.toBlocks₂₂.IsHermitian := by
      ext i j; simpa [Matrix.toBlocks₂₂] using congrFun (congrFun hM (Sum.inr i)) (Sum.inr j)
    Majorizes hM.eigenvalues (Sum.elim hM₀.eigenvalues hM₁.eigenvalues) := by
  have hM₀ : M.toBlocks₁₁.IsHermitian := by
    ext i j; simpa [Matrix.toBlocks₁₁] using congrFun (congrFun hM (Sum.inl i)) (Sum.inl j)
  have hM₁ : M.toBlocks₂₂.IsHermitian := by
    ext i j; simpa [Matrix.toBlocks₂₂] using congrFun (congrFun hM (Sum.inr i)) (Sum.inr j)
  let W₀ : Matrix α α ℝ := (hM₀.eigenvectorUnitary : Matrix α α ℝ)
  let W₁ : Matrix β β ℝ := (hM₁.eigenvectorUnitary : Matrix β β ℝ)
  have hW₀_mul : W₀ * W₀ᵀ = 1 := by
    simpa [W₀, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM₀.eigenvectorUnitary
  have hW₀_mul' : W₀ᵀ * W₀ = 1 := by
    simpa [W₀, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM₀.eigenvectorUnitary
  have hW₁_mul : W₁ * W₁ᵀ = 1 := by
    simpa [W₁, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM₁.eigenvectorUnitary
  have hW₁_mul' : W₁ᵀ * W₁ = 1 := by
    simpa [W₁, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM₁.eigenvectorUnitary
  have hdiag₀ : W₀ᵀ * M.toBlocks₁₁ * W₀ = Matrix.diagonal hM₀.eigenvalues := by
    simpa [W₀, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hM₀.conjStarAlgAut_star_eigenvectorUnitary
  have hdiag₁ : W₁ᵀ * M.toBlocks₂₂ * W₁ = Matrix.diagonal hM₁.eigenvalues := by
    simpa [W₁, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hM₁.conjStarAlgAut_star_eigenvectorUnitary
  let W : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks W₀ 0 0 W₁
  have hW_mul : W * Wᵀ = 1 := by
    simp only [W, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hW₀_mul, hW₁_mul,
      Matrix.fromBlocks_one]
  let M' : Matrix (α ⊕ β) (α ⊕ β) ℝ := Wᵀ * M * W
  have hM' : M'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hMt : Mᵀ = M := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM
    simp [M', Matrix.transpose_mul, Matrix.mul_assoc, hMt]
  have hchar : M'.charpoly = M.charpoly := by
    calc
      M'.charpoly = (Wᵀ * (M * W)).charpoly := by simp [M', Matrix.mul_assoc]
      _ = ((M * W) * Wᵀ).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (M * (W * Wᵀ)).charpoly := by rw [Matrix.mul_assoc]
      _ = M.charpoly := by rw [hW_mul, Matrix.mul_one]
  have heigs : hM'.eigenvalues = hM.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hM' hM).mpr hchar
  have hM'diag : M'.diag = Sum.elim hM₀.eigenvalues hM₁.eigenvalues := by
    have hblocks : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks M).symm
    have hM'eq : M' = Matrix.fromBlocks (W₀ᵀ * M.toBlocks₁₁ * W₀) (W₀ᵀ * M.toBlocks₁₂ * W₁)
        (W₁ᵀ * M.toBlocks₂₁ * W₀) (W₁ᵀ * M.toBlocks₂₂ * W₁) := by
      conv_lhs =>
        dsimp only [M', W]
        rw [hblocks]
      simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_assoc]
    ext (i | j)
    · change M' (Sum.inl i) (Sum.inl i) = hM₀.eigenvalues i
      rw [hM'eq]
      simp [hdiag₀]
    · change M' (Sum.inr j) (Sum.inr j) = hM₁.eigenvalues j
      rw [hM'eq]
      simp [hdiag₁]
  have hschur := schur_majorizes_diag hM'
  rwa [heigs, hM'diag] at hschur

end Alishahi2006SrMajorization
