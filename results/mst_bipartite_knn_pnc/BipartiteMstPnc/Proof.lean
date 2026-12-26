module

public import BipartiteMstPnc.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Real MeasureTheory Set BipartiteMST
open scoped BigOperators

namespace BipartiteMST.BipState

lemma hk {m n : ℕ} (S : BipState m n) : 1 ≤ S.k :=
  (Subtype.property (Sigma.snd (Sigma.snd S))).1
lemma sum_a {m n : ℕ} (S : BipState m n) : ∑ i : Fin S.k, S.a i = m :=
  (Subtype.property (Sigma.snd (Sigma.snd S))).2.1
lemma sum_b {m n : ℕ} (S : BipState m n) : ∑ i : Fin S.k, S.b i = n :=
  (Subtype.property (Sigma.snd (Sigma.snd S))).2.2.1
lemma pos_size {m n : ℕ} (S : BipState m n) : ∀ i : Fin S.k, 1 ≤ S.a i + S.b i :=
  (Subtype.property (Sigma.snd (Sigma.snd S))).2.2.2.1
lemma bip_valid {m n : ℕ} (S : BipState m n) :
    ∀ i : Fin S.k, 2 ≤ S.a i + S.b i → 1 ≤ S.a i ∧ 1 ≤ S.b i :=
  (Subtype.property (Sigma.snd (Sigma.snd S))).2.2.2.2
@[simp] lemma k_mk {m n : ℕ} (k : ℕ) (a b : Fin k → ℕ) (hb) :
    BipState.k (⟨k, a, ⟨b, hb⟩⟩ : BipState m n) = k := rfl
@[simp] lemma a_mk {m n : ℕ} (k : ℕ) (a b : Fin k → ℕ) (hb) :
    BipState.a (⟨k, a, ⟨b, hb⟩⟩ : BipState m n) = a := rfl
@[simp] lemma b_mk {m n : ℕ} (k : ℕ) (a b : Fin k → ℕ) (hb) :
    BipState.b (⟨k, a, ⟨b, hb⟩⟩ : BipState m n) = b := rfl

end BipartiteMST.BipState

namespace BipartiteMSTProof

/-! ## Section 1: Bipartite-Valid Partitions and Cross-Multiplicative Coalescent -/

lemma mem_pairs {k : ℕ} {p : Fin k × Fin k} : p ∈ pairs k ↔ p.1 < p.2 := by
  simp [pairs]

/-- General symmetric pair-sum identity: `2 ∑_{i < j} f(i, j) = ∑_i ∑_j f(i, j) - ∑_i f(i, i)`. -/
lemma two_mul_sum_pairs {k : ℕ} (f : Fin k → Fin k → ℝ) (hsym : ∀ i j, f i j = f j i) :
    2 * ∑ p ∈ pairs k, f p.1 p.2 =
      (∑ i : Fin k, ∑ j : Fin k, f i j) - ∑ i : Fin k, f i i := by
  let Slt := Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)
  let Seq := Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)
  let Sgt := Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)
  have hdisj1 : Disjoint Slt Seq := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; exact ne_of_lt h1 h2
  have hdisj2 : Disjoint (Slt ∪ Seq) Sgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Slt, Seq, Sgt] at hp1 hp2
    rcases hp1 with h | h
    · exact lt_asymm h hp2
    · exact ne_of_lt hp2 h.symm
  have huniv : Slt ∪ Seq ∪ Sgt = (Finset.univ : Finset (Fin k × Fin k)) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Slt, Seq, Sgt]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hsum_all :
      (∑ i : Fin k, ∑ j : Fin k, f i j) =
        (∑ p ∈ Slt, f p.1 p.2) + (∑ p ∈ Seq, f p.1 p.2) + (∑ p ∈ Sgt, f p.1 p.2) := by
    rw [← Fintype.sum_prod_type', ← huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hdiag : ∑ p ∈ Seq, f p.1 p.2 = ∑ i : Fin k, f i i := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Seq] at hp₁ hp₂
      exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
    · intro i _
      exact ⟨(i, i), by simp [Seq], rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Seq] at hp
      rw [hp]
  have hswap : ∑ p ∈ Sgt, f p.1 p.2 = ∑ p ∈ Slt, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Slt, Sgt] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      have h1 : p₁.2 = p₂.2 := congrArg Prod.fst h
      have h2 : p₁.1 = p₂.1 := congrArg Prod.snd h
      exact Prod.ext h2 h1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Slt, Sgt] at hp ⊢
      exact ⟨(p.2, p.1), by simp [hp], rfl⟩
    · intro p _; exact hsym p.1 p.2
  have hSlt : Slt = pairs k := rfl
  rw [hsum_all, hdiag, hswap, hSlt]
  ring

lemma sum_a_real {m n : ℕ} (S : BipState m n) : ∑ i : Fin S.k, (S.a i : ℝ) = (m : ℝ) := by
  exact_mod_cast S.sum_a

lemma sum_b_real {m n : ℕ} (S : BipState m n) : ∑ i : Fin S.k, (S.b i : ℝ) = (n : ℝ) := by
  exact_mod_cast S.sum_b

lemma sum_s_nat {m n : ℕ} (S : BipState m n) : ∑ i : Fin S.k, s S i = m + n := by
  simp only [s, Finset.sum_add_distrib, S.sum_a, S.sum_b]

lemma sum_s_real {m n : ℕ} (S : BipState m n) : ∑ i : Fin S.k, (s S i : ℝ) = (m : ℝ) + n := by
  exact_mod_cast sum_s_nat S

lemma sum_d_eq_zero {n : ℕ} (S : BipState n n) : ∑ i : Fin S.k, d S i = 0 := by
  simp only [d, Finset.sum_sub_distrib, sum_a_real, sum_b_real, sub_self]

lemma s_pos {m n : ℕ} (S : BipState m n) (i : Fin S.k) : 1 ≤ s S i := S.pos_size i

lemma s_pos_real {m n : ℕ} (S : BipState m n) (i : Fin S.k) : (0 : ℝ) < (s S i : ℝ) := by
  have h := S.pos_size i
  exact_mod_cast (by unfold s; omega : 0 < s S i)

lemma w_symm {m n : ℕ} (S : BipState m n) (i j : Fin S.k) : w S i j = w S j i := by
  simp only [w, wNat, Nat.cast_add, Nat.cast_mul]; ring

lemma w_nonneg {m n : ℕ} (S : BipState m n) (i j : Fin S.k) : 0 ≤ w S i j := by
  unfold w; positivity

lemma w_eq_real {m n : ℕ} (S : BipState m n) (i j : Fin S.k) :
    w S i j = (S.a i : ℝ) * S.b j + (S.b i : ℝ) * S.a j := by
  simp [w, wNat]

lemma two_mul_w_eq {m n : ℕ} (S : BipState m n) (i j : Fin S.k) :
    2 * w S i j = (s S i : ℝ) * (s S j : ℝ) - d S i * d S j := by
  simp only [w_eq_real, s, d, Nat.cast_add]; ring

/-- Exact cross-edge formula `Z(S) = m * n - ∑ i, a_i * b_i`. -/
theorem Z_eq {m n : ℕ} (S : BipState m n) :
    Z S = (m : ℝ) * n - ∑ i : Fin S.k, (S.a i : ℝ) * S.b i := by
  have h := two_mul_sum_pairs (fun i j => w S i j) (w_symm S)
  have hsum : ∑ i : Fin S.k, ∑ j : Fin S.k, w S i j = 2 * ((m : ℝ) * n) := by
    simp_rw [w_eq_real, Finset.sum_add_distrib, ← Finset.mul_sum, sum_b_real, sum_a_real,
      ← Finset.sum_mul, sum_a_real, sum_b_real]
    ring
  have hdiag : ∑ i : Fin S.k, w S i i = 2 * ∑ i : Fin S.k, (S.a i : ℝ) * S.b i := by
    simp_rw [w_eq_real, show ∀ x y : ℝ, x * y + y * x = 2 * (x * y) by intros; ring,
      ← Finset.mul_sum]
  change 2 * Z S = _ at h
  linarith

/-- Whenever `m, n ≥ 1` and `k ≥ 2`, there is at least one cross-edge, so `Z(S) > 0`. -/
theorem Z_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (S : BipState m n) (hk : 2 ≤ S.k) :
    0 < Z S := by
  have hnonneg : ∀ p ∈ pairs S.k, 0 ≤ w S p.1 p.2 := fun p _ => w_nonneg S p.1 p.2
  suffices ∃ p ∈ pairs S.k, 0 < w S p.1 p.2 by
    rcases this with ⟨p, hp, hpos⟩
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg hp)
  have hex_a : ∃ i₀ : Fin S.k, 1 ≤ S.a i₀ := by
    by_contra h
    push Not at h
    have h0 : ∑ i : Fin S.k, S.a i = 0 :=
      Finset.sum_eq_zero (fun i _ => Nat.lt_one_iff.mp (h i))
    rw [S.sum_a] at h0; omega
  rcases hex_a with ⟨i₀, hi₀⟩
  by_cases hbj : ∃ j : Fin S.k, j ≠ i₀ ∧ 1 ≤ S.b j
  · rcases hbj with ⟨j, hne, hbj⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(j, i₀), mem_pairs.mpr hlt, ?_⟩
      rw [w_eq_real]
      have h1 : (1 : ℝ) ≤ S.a i₀ := by exact_mod_cast hi₀
      have h2 : (1 : ℝ) ≤ S.b j := by exact_mod_cast hbj
      have h3 : (0 : ℝ) ≤ (S.a j : ℝ) * S.b i₀ := by positivity
      nlinarith
    · refine ⟨(i₀, j), mem_pairs.mpr hgt, ?_⟩
      rw [w_eq_real]
      have h1 : (1 : ℝ) ≤ S.a i₀ := by exact_mod_cast hi₀
      have h2 : (1 : ℝ) ≤ S.b j := by exact_mod_cast hbj
      have h3 : (0 : ℝ) ≤ (S.b i₀ : ℝ) * S.a j := by positivity
      nlinarith
  · push Not at hbj
    have hbi₀ : 1 ≤ S.b i₀ := by
      have hsum_b := S.sum_b
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum_b
      have hrest : ∑ j ∈ Finset.univ.erase i₀, S.b j = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        exact Nat.lt_one_iff.mp (hbj j hne)
      omega
    have hex_other : ∃ j : Fin S.k, j ≠ i₀ := by
      by_cases h0 : i₀.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    rcases hex_other with ⟨j, hne⟩
    have hbj0 : S.b j = 0 := Nat.lt_one_iff.mp (hbj j hne)
    have haj : 1 ≤ S.a j := by have := S.pos_size j; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(j, i₀), mem_pairs.mpr hlt, ?_⟩
      rw [w_eq_real]
      have h1 : (1 : ℝ) ≤ S.b i₀ := by exact_mod_cast hbi₀
      have h2 : (1 : ℝ) ≤ S.a j := by exact_mod_cast haj
      have h3 : (0 : ℝ) ≤ (S.b j : ℝ) * S.a i₀ := by positivity
      nlinarith
    · refine ⟨(i₀, j), mem_pairs.mpr hgt, ?_⟩
      rw [w_eq_real]
      have h1 : (1 : ℝ) ≤ S.b i₀ := by exact_mod_cast hbi₀
      have h2 : (1 : ℝ) ≤ S.a j := by exact_mod_cast haj
      have h3 : (0 : ℝ) ≤ (S.a i₀ : ℝ) * S.b j := by positivity
      nlinarith

lemma skipIdx_val {k : ℕ} (j : Fin k) (r : Fin (k - 1)) :
    (skipIdx j r).1 = if r.1 < j.1 then r.1 else r.1 + 1 := by
  unfold skipIdx; split_ifs <;> rfl

lemma skipIdx_injective {k : ℕ} (j : Fin k) : Function.Injective (skipIdx j) := by
  intro r₁ r₂ h
  unfold skipIdx at h
  split_ifs at h with h1 h2 h2
  · exact Fin.ext (by simpa using congrArg Fin.val h)
  · have := congrArg Fin.val h; dsimp at this; omega
  · have := congrArg Fin.val h; dsimp at this; omega
  · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

lemma skipIdx_ne {k : ℕ} (j : Fin k) (r : Fin (k - 1)) : skipIdx j r ≠ j := by
  unfold skipIdx
  split_ifs with h
  · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  · intro heq; have := congrArg Fin.val heq; dsimp at this; omega

lemma sum_skipIdx {k : ℕ} {M : Type*} [AddCommMonoid M] (j : Fin k) (f : Fin k → M) :
    (∑ r : Fin (k - 1), f (skipIdx j r)) + f j = ∑ x : Fin k, f x := by
  have h1 : ∑ r : Fin (k - 1), f (skipIdx j r) =
      ∑ x ∈ Finset.univ.erase j, f x := by
    refine Finset.sum_bij (fun r _ => skipIdx j r) ?_ ?_ ?_ ?_
    · intro r _
      exact Finset.mem_erase.mpr ⟨skipIdx_ne j r, Finset.mem_univ _⟩
    · intro r₁ _ r₂ _ h; exact skipIdx_injective j h
    · intro x hx
      have hne : x ≠ j := Finset.ne_of_mem_erase hx
      by_cases hlt : x.1 < j.1
      · refine ⟨⟨x.1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; simp [skipIdx, hlt]
      · have hgt : j.1 < x.1 := by
          have : x.1 ≠ j.1 := fun heq => hne (Fin.ext heq)
          omega
        refine ⟨⟨x.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        have hnot : ¬ (x.1 - 1 < j.1) := by omega
        simp [skipIdx, hnot]; omega
    · intro _ _; rfl
  rw [h1, add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ j)]

lemma sum_mergeVec_fun {k : ℕ} {M : Type*} [AddCommMonoid M]
    (i j : Fin k) (hij : i < j) (a b : Fin k → ℕ) (φ : ℕ → ℕ → M) :
    (∑ r : Fin (k - 1), φ (mergeVec i j a r) (mergeVec i j b r)) + φ (a i) (b i) + φ (a j) (b j) =
      (∑ x : Fin k, φ (a x) (b x)) + φ (a i + a j) (b i + b j) := by
  let i0 : Fin (k - 1) := ⟨i.1, by have := hij; have := j.2; omega⟩
  have hi0 : skipIdx j i0 = i := by
    ext
    have hlt : i0.1 < j.1 := hij
    simp [skipIdx, hlt, i0]
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun r : Fin (k - 1) => φ (mergeVec i j a r) (mergeVec i j b r)) (Finset.mem_univ i0)).symm
  have hterm : φ (mergeVec i j a i0) (mergeVec i j b i0) = φ (a i + a j) (b i + b j) := by
    simp [mergeVec, hi0]
  have hrest :
      ∑ r ∈ Finset.univ.erase i0, φ (mergeVec i j a r) (mergeVec i j b r) =
      ∑ r ∈ Finset.univ.erase i0, φ (a (skipIdx j r)) (b (skipIdx j r)) := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hne : skipIdx j r ≠ i := by
      intro heq
      have := skipIdx_injective j (heq.trans hi0.symm)
      exact Finset.ne_of_mem_erase hr this
    simp [mergeVec, hne]
  have hall := sum_skipIdx j (fun x => φ (a x) (b x))
  have hall2 := (Finset.add_sum_erase Finset.univ
    (fun r : Fin (k - 1) => φ (a (skipIdx j r)) (b (skipIdx j r))) (Finset.mem_univ i0)).symm
  rw [hi0] at hall2
  rw [hsplit, hterm, hrest]
  rw [← hall, hall2]
  abel

lemma sum_mergeVec {k : ℕ} (i j : Fin k) (hij : i < j) (v : Fin k → ℕ) :
    ∑ r : Fin (k - 1), mergeVec i j v r = ∑ x : Fin k, v x := by
  have h := sum_mergeVec_fun i j hij v v (fun x _ => x)
  omega

lemma sum_mergeState_real {m n : ℕ} (S : BipState m n) (i j : Fin S.k) (hij : i < j)
    (hw : 0 < wNat S i j) (φ : ℕ → ℕ → ℝ) :
    (∑ x : Fin S.k, φ (S.a x) (S.b x)) -
      (∑ r : Fin (mergeState S i j hij hw).k,
        φ ((mergeState S i j hij hw).a r) ((mergeState S i j hij hw).b r)) =
      φ (S.a i) (S.b i) + φ (S.a j) (S.b j) - φ (S.a i + S.a j) (S.b i + S.b j) := by
  have h := sum_mergeVec_fun i j hij S.a S.b φ
  change (∑ x : Fin S.k, φ (S.a x) (S.b x)) -
      (∑ r : Fin (S.k - 1), φ (mergeVec i j S.a r) (mergeVec i j S.b r)) = _
  linarith

/-- One-step expected decrement `E[Δ↓ V | S] = V(S) - E[V(S') | S]`. -/
noncomputable def expectedDecrement {m n : ℕ} (V : BipState m n → ℝ) (S : BipState m n) : ℝ :=
  V S - stepExpect V S

lemma coalescentExpect_of_k_eq_one {m n : ℕ} (r : BipState m n → ℝ) (S : BipState m n)
    (hk : S.k = 1) : coalescentExpect r S = 0 := by
  simp [coalescentExpect, hk, coalescentExpectAux]

lemma coalescentExpect_step {m n : ℕ} (r : BipState m n → ℝ) (S : BipState m n)
    (hk : 2 ≤ S.k) :
    coalescentExpect r S = r S + stepExpect (coalescentExpect r) S := by
  have hsub : S.k - 1 = (S.k - 2) + 1 := by omega
  unfold coalescentExpect
  conv_lhs => rw [hsub]
  simp only [coalescentExpectAux, hk, ↓reduceDIte]
  apply congrArg (r S + ·)
  unfold stepExpect
  apply congrArg ((1 / Z S) * ·)
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split_ifs with hw
  · rfl
  · rfl

lemma stepExpect_const {m n : ℕ} (c : ℝ) (S : BipState m n) (hZ : 0 < Z S) :
    stepExpect (fun _ => c) S = c := by
  unfold stepExpect
  have hsum : (∑ p ∈ (pairs S.k).attach,
      if hw : 0 < wNat S p.1.1 p.1.2 then w S p.1.1 p.1.2 * c else 0) =
      (∑ p ∈ pairs S.k, w S p.1 p.2) * c := by
    rw [Finset.sum_mul, ← Finset.sum_attach (pairs S.k)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs with hw
    · rfl
    · have h0 : wNat S p.1.1 p.1.2 = 0 := by omega
      simp [w, h0]
  rw [hsum]
  change (1 / Z S) * (Z S * c) = c
  field_simp [hZ.ne']

lemma stepExpect_add {m n : ℕ} (V₁ V₂ : BipState m n → ℝ) (S : BipState m n) :
    stepExpect (fun T => V₁ T + V₂ T) S = stepExpect V₁ S + stepExpect V₂ S := by
  unfold stepExpect
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split_ifs <;> ring

lemma stepExpect_sub {m n : ℕ} (V₁ V₂ : BipState m n → ℝ) (S : BipState m n) :
    stepExpect (fun T => V₁ T - V₂ T) S = stepExpect V₁ S - stepExpect V₂ S := by
  unfold stepExpect
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split_ifs <;> ring

lemma stepExpect_const_mul {m n : ℕ} (c : ℝ) (V : BipState m n → ℝ) (S : BipState m n) :
    stepExpect (fun T => c * V T) S = c * stepExpect V S := by
  unfold stepExpect
  have h : (∑ p ∈ (pairs S.k).attach,
      if hw : 0 < wNat S p.1.1 p.1.2 then
        w S p.1.1 p.1.2 * (c * V (mergeState S p.1.1 p.1.2 (mem_pairs.mp p.2) hw))
      else 0) =
      c * ∑ p ∈ (pairs S.k).attach,
      if hw : 0 < wNat S p.1.1 p.1.2 then
        w S p.1.1 p.1.2 * V (mergeState S p.1.1 p.1.2 (mem_pairs.mp p.2) hw)
      else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs <;> ring
  rw [h]; ring

lemma stepExpect_mono {m n : ℕ} {V₁ V₂ : BipState m n → ℝ} {S : BipState m n}
    (hZ : 0 < Z S) (hle : ∀ T : BipState m n, T.k = S.k - 1 → V₁ T ≤ V₂ T) :
    stepExpect V₁ S ≤ stepExpect V₂ S := by
  unfold stepExpect
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum (fun p _ => ?_)
  split_ifs with hw
  · exact mul_le_mul_of_nonneg_left (hle _ rfl) (w_nonneg S p.1.1 p.1.2)
  · exact le_rfl

lemma stepExpect_congr {m n : ℕ} {V₁ V₂ : BipState m n → ℝ} {S : BipState m n}
    (heq : ∀ T : BipState m n, T.k = S.k - 1 → V₁ T = V₂ T) :
    stepExpect V₁ S = stepExpect V₂ S := by
  unfold stepExpect
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split_ifs with hw
  · rw [heq _ rfl]
  · rfl

/-- Linearity of `coalescentExpect` under addition. -/
theorem coalescentExpect_add {m n : ℕ} (r₁ r₂ : BipState m n → ℝ) (S : BipState m n) :
    coalescentExpect (fun T => r₁ T + r₂ T) S =
      coalescentExpect r₁ S + coalescentExpect r₂ S := by
  suffices ∀ t : ℕ, ∀ S : BipState m n, S.k - 1 = t →
      coalescentExpect (fun T => r₁ T + r₂ T) S =
        coalescentExpect r₁ S + coalescentExpect r₂ S from this (S.k - 1) S rfl
  intro t
  induction t with
  | zero =>
    intro S ht
    have hk1 : S.k = 1 := by have := S.hk; omega
    simp [coalescentExpect_of_k_eq_one _ S hk1]
  | succ t ih =>
    intro S ht
    have hk2 : 2 ≤ S.k := by omega
    rw [coalescentExpect_step _ S hk2, coalescentExpect_step _ S hk2, coalescentExpect_step _ S hk2]
    have hstep : stepExpect (coalescentExpect (fun T => r₁ T + r₂ T)) S =
        stepExpect (fun T => coalescentExpect r₁ T + coalescentExpect r₂ T) S :=
      stepExpect_congr (fun T hT => ih T (by omega))
    rw [hstep, stepExpect_add]
    ring

/-- Linearity of `coalescentExpect` under subtraction. -/
theorem coalescentExpect_sub {m n : ℕ} (r₁ r₂ : BipState m n → ℝ) (S : BipState m n) :
    coalescentExpect (fun T => r₁ T - r₂ T) S =
      coalescentExpect r₁ S - coalescentExpect r₂ S := by
  suffices ∀ t : ℕ, ∀ S : BipState m n, S.k - 1 = t →
      coalescentExpect (fun T => r₁ T - r₂ T) S =
        coalescentExpect r₁ S - coalescentExpect r₂ S from this (S.k - 1) S rfl
  intro t
  induction t with
  | zero =>
    intro S ht
    have hk1 : S.k = 1 := by have := S.hk; omega
    simp [coalescentExpect_of_k_eq_one _ S hk1]
  | succ t ih =>
    intro S ht
    have hk2 : 2 ≤ S.k := by omega
    rw [coalescentExpect_step _ S hk2, coalescentExpect_step _ S hk2, coalescentExpect_step _ S hk2]
    have hstep : stepExpect (coalescentExpect (fun T => r₁ T - r₂ T)) S =
        stepExpect (fun T => coalescentExpect r₁ T - coalescentExpect r₂ T) S :=
      stepExpect_congr (fun T hT => ih T (by omega))
    rw [hstep, stepExpect_sub]
    ring

/-- Linearity of `coalescentExpect` under scalar multiplication. -/
theorem coalescentExpect_const_mul {m n : ℕ} (c : ℝ) (r : BipState m n → ℝ) (S : BipState m n) :
    coalescentExpect (fun T => c * r T) S = c * coalescentExpect r S := by
  suffices ∀ t : ℕ, ∀ S : BipState m n, S.k - 1 = t →
      coalescentExpect (fun T => c * r T) S = c * coalescentExpect r S from this (S.k - 1) S rfl
  intro t
  induction t with
  | zero =>
    intro S ht
    have hk1 : S.k = 1 := by have := S.hk; omega
    simp [coalescentExpect_of_k_eq_one _ S hk1]
  | succ t ih =>
    intro S ht
    have hk2 : 2 ≤ S.k := by omega
    rw [coalescentExpect_step _ S hk2, coalescentExpect_step _ S hk2]
    have hstep : stepExpect (coalescentExpect (fun T => c * r T)) S =
        stepExpect (fun T => c * coalescentExpect r T) S :=
      stepExpect_congr (fun T hT => ih T (by omega))
    rw [hstep, stepExpect_const_mul]
    ring

/-- Statewise congruence for `coalescentExpect`. -/
theorem coalescentExpect_congr {m n : ℕ} {r₁ r₂ : BipState m n → ℝ}
    (heq : ∀ T : BipState m n, 2 ≤ T.k → r₁ T = r₂ T) (S : BipState m n) :
    coalescentExpect r₁ S = coalescentExpect r₂ S := by
  suffices ∀ t : ℕ, ∀ S : BipState m n, S.k - 1 = t →
      coalescentExpect r₁ S = coalescentExpect r₂ S from this (S.k - 1) S rfl
  intro t
  induction t with
  | zero =>
    intro S ht
    have hk1 : S.k = 1 := by have := S.hk; omega
    simp [coalescentExpect_of_k_eq_one _ S hk1]
  | succ t ih =>
    intro S ht
    have hk2 : 2 ≤ S.k := by omega
    rw [coalescentExpect_step _ S hk2, coalescentExpect_step _ S hk2, heq S hk2]
    congr 1
    exact stepExpect_congr (fun T hT => ih T (by omega))

/-- Statewise monotonicity of `coalescentExpect`. -/
theorem coalescentExpect_mono {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {r₁ r₂ : BipState m n → ℝ} (hle : ∀ T : BipState m n, 2 ≤ T.k → r₁ T ≤ r₂ T)
    (S : BipState m n) :
    coalescentExpect r₁ S ≤ coalescentExpect r₂ S := by
  suffices ∀ t : ℕ, ∀ S : BipState m n, S.k - 1 = t →
      coalescentExpect r₁ S ≤ coalescentExpect r₂ S from this (S.k - 1) S rfl
  intro t
  induction t with
  | zero =>
    intro S ht
    have hk1 : S.k = 1 := by have := S.hk; omega
    simp [coalescentExpect_of_k_eq_one _ S hk1]
  | succ t ih =>
    intro S ht
    have hk2 : 2 ≤ S.k := by omega
    rw [coalescentExpect_step _ S hk2, coalescentExpect_step _ S hk2]
    exact add_le_add (hle S hk2) (stepExpect_mono (Z_pos hm hn S hk2) (fun T hT => ih T (by omega)))

/-- Exact telescoping of one-step decrements across the coalescent chain. -/
theorem coalescentExpect_telescope {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (V : BipState m n → ℝ) (c : ℝ) (hfinal : ∀ T : BipState m n, T.k = 1 → V T = c)
    (S : BipState m n) :
    coalescentExpect (expectedDecrement V) S = V S - c := by
  suffices ∀ t : ℕ, ∀ S : BipState m n, S.k - 1 = t →
      coalescentExpect (expectedDecrement V) S = V S - c from this (S.k - 1) S rfl
  intro t
  induction t with
  | zero =>
    intro S ht
    have hk1 : S.k = 1 := by have := S.hk; omega
    rw [coalescentExpect_of_k_eq_one _ S hk1, hfinal S hk1, sub_self]
  | succ t ih =>
    intro S ht
    have hk2 : 2 ≤ S.k := by omega
    rw [coalescentExpect_step _ S hk2]
    have hstep : stepExpect (coalescentExpect (expectedDecrement V)) S =
        stepExpect (fun T => V T - c) S :=
      stepExpect_congr (fun T hT => ih T (by omega))
    rw [hstep, stepExpect_sub, stepExpect_const c S (Z_pos hm hn S hk2)]
    unfold expectedDecrement
    ring

/-- Deterministic expectation of any reward depending only on the component count `k`. -/
theorem coalescentExpect_of_k {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : ℕ → ℝ) (S : BipState m n) :
    coalescentExpect (fun T => h T.k) S = ∑ j ∈ Finset.Icc 2 S.k, h j := by
  suffices ∀ t : ℕ, ∀ S : BipState m n, S.k - 1 = t →
      coalescentExpect (fun T => h T.k) S = ∑ j ∈ Finset.Icc 2 S.k, h j from
    this (S.k - 1) S rfl
  intro t
  induction t with
  | zero =>
    intro S ht
    have hk1 : S.k = 1 := by have := S.hk; omega
    rw [coalescentExpect_of_k_eq_one _ S hk1, hk1]
    simp
  | succ t ih =>
    intro S ht
    have hk2 : 2 ≤ S.k := by omega
    rw [coalescentExpect_step _ S hk2]
    have hstep : stepExpect (coalescentExpect (fun T => h T.k)) S =
        stepExpect (fun _ => ∑ j ∈ Finset.Icc 2 (S.k - 1), h j) S :=
      stepExpect_congr (fun T hT => by rw [ih T (by omega), hT])
    rw [hstep, stepExpect_const _ S (Z_pos hm hn S hk2)]
    have hsplit : Finset.Icc 2 S.k = insert S.k (Finset.Icc 2 (S.k - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : S.k ∉ Finset.Icc 2 (S.k - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem]

/-- Expectation of a constant reward over the `S.k - 1` mergers. -/
theorem coalescentExpect_const {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (c : ℝ) (S : BipState m n) :
    coalescentExpect (fun _ => c) S = ((S.k : ℝ) - 1) * c := by
  rw [coalescentExpect_of_k hm hn (fun _ => c) S, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hk := S.hk
  have hcast : ((S.k + 1 - 2 : ℕ) : ℝ) = (S.k : ℝ) - 1 := by
    have : S.k + 1 - 2 = S.k - 1 := by omega
    rw [this, Nat.cast_sub hk]; simp
  rw [hcast]

/-- Exact single-step decrement identity for any additive state functional `∑ i, φ(a_i, b_i)`. -/
theorem Z_mul_expectedDecrement_sum {m n : ℕ} (S : BipState m n) (φ : ℕ → ℕ → ℝ) (hZ : 0 < Z S) :
    Z S * expectedDecrement (fun T => ∑ i : Fin T.k, φ (T.a i) (T.b i)) S =
      ∑ p ∈ pairs S.k, w S p.1 p.2 *
        (φ (S.a p.1) (S.b p.1) + φ (S.a p.2) (S.b p.2) -
          φ (S.a p.1 + S.a p.2) (S.b p.1 + S.b p.2)) := by
  unfold expectedDecrement stepExpect
  have h1 : Z S * ((∑ i : Fin S.k, φ (S.a i) (S.b i)) -
      (1 / Z S) * ∑ p ∈ (pairs S.k).attach,
        if hw : 0 < wNat S p.1.1 p.1.2 then
          w S p.1.1 p.1.2 * ∑ r : Fin (mergeState S p.1.1 p.1.2 (mem_pairs.mp p.2) hw).k,
            φ ((mergeState S p.1.1 p.1.2 (mem_pairs.mp p.2) hw).a r)
              ((mergeState S p.1.1 p.1.2 (mem_pairs.mp p.2) hw).b r)
        else 0) =
      Z S * (∑ i : Fin S.k, φ (S.a i) (S.b i)) -
      ∑ p ∈ (pairs S.k).attach,
        if hw : 0 < wNat S p.1.1 p.1.2 then
          w S p.1.1 p.1.2 * ∑ r : Fin (mergeState S p.1.1 p.1.2 (mem_pairs.mp p.2) hw).k,
            φ ((mergeState S p.1.1 p.1.2 (mem_pairs.mp p.2) hw).a r)
              ((mergeState S p.1.1 p.1.2 (mem_pairs.mp p.2) hw).b r)
        else 0 := by
    field_simp [hZ.ne']
  rw [h1]
  have hZmul : Z S * (∑ i : Fin S.k, φ (S.a i) (S.b i)) =
      ∑ p ∈ (pairs S.k).attach,
        if _hw : 0 < wNat S p.1.1 p.1.2 then
          w S p.1.1 p.1.2 * (∑ i : Fin S.k, φ (S.a i) (S.b i))
        else 0 := by
    unfold Z
    rw [Finset.sum_mul, ← Finset.sum_attach (pairs S.k)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs with hw
    · rfl
    · have h0 : wNat S p.1.1 p.1.2 = 0 := by omega
      simp [w, h0]
  rw [hZmul, ← Finset.sum_sub_distrib, ← Finset.sum_attach (pairs S.k)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split_ifs with hw
  · rw [← mul_sub, sum_mergeState_real S p.1.1 p.1.2 (mem_pairs.mp p.2) hw φ]
  · have h0 : wNat S p.1.1 p.1.2 = 0 := by omega
    simp [w, h0]

/-- Every state with `k = 1` consists of the single component `(m, n)`. -/
lemma eq_mn_of_k_eq_one {m n : ℕ} (S : BipState m n) (hk : S.k = 1) (i : Fin S.k) :
    S.a i = m ∧ S.b i = n := by
  have huniv : (Finset.univ : Finset (Fin S.k)) = {i} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by omega)
  have ha := S.sum_a
  have hb := S.sum_b
  rw [huniv, Finset.sum_singleton] at ha hb
  exact ⟨ha, hb⟩

/-! ### Coalescent Expectation Definitions and Edge-Pair Probabilities -/

lemma expectedPhi_eq_add {m n : ℕ} (S : BipState m n) :
    expectedPhi S = expectedPhiL S + expectedPhiR S :=
  coalescentExpect_add expectedDeltaPhiL expectedDeltaPhiR S

/-- Size-normalized squared imbalance sum `S_{ds}(S) = ∑ d_i^2 / s_i`. -/
noncomputable def Sds {n : ℕ} (S : BipState n n) : ℝ :=
  ∑ i : Fin S.k, (d S i) ^ 2 / (s S i : ℝ)

/-- `Q_J(S) = (4 / Z) ∑_{i < j} w_{ij} / (s_i + s_j)`. -/
noncomputable def QJ {n : ℕ} (S : BipState n n) : ℝ :=
  (4 / Z S) * ∑ p ∈ pairs S.k, w S p.1 p.2 / ((s S p.1 : ℝ) + (s S p.2 : ℝ))

/-- `Q_{imb}(S) = (2 / Z) (W(S) - S_{ds}(S))`. -/
noncomputable def Qimb {n : ℕ} (S : BipState n n) : ℝ :=
  (2 / Z S) * (W S - Sds S)

/-- Total excess functional `Q(S) = Q_J(S) + Q_{imb}(S)`. -/
noncomputable def Q {n : ℕ} (S : BipState n n) : ℝ := QJ S + Qimb S

/-- Coalescent expectation `E[Q_tot]`. -/
noncomputable def expectedQ {n : ℕ} (S : BipState n n) : ℝ := coalescentExpect Q S

/-- Edge-pair probabilities `p_L`, `p_R`, `p_{disj}` from Equation (1). -/
noncomputable def pL (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : ℝ :=
  expectedPhiL (initState m n hm hn) / ((m : ℝ) * n * ((n : ℝ) - 1))

noncomputable def pR (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : ℝ :=
  expectedPhiR (initState m n hm hn) / ((m : ℝ) * n * ((m : ℝ) - 1))

noncomputable def pDisjMN (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : ℝ :=
  (((m : ℝ) + n - 1) * ((m : ℝ) + n - 2) - expectedPhiL (initState m n hm hn) -
    expectedPhiR (initState m n hm hn)) / ((m : ℝ) * n * ((m : ℝ) - 1) * ((n : ℝ) - 1))

/-! ### Part-Swap Symmetry on Balanced `K_{n,n}` (`pL = pR = pAdj`) -/

/-- Swap the two bipartite parts `(a_i, b_i) ↦ (b_i, a_i)`. -/
def swapState {m n : ℕ} (S : BipState m n) : BipState n m :=
  ⟨S.k, S.b, ⟨S.a,
   S.hk,
   S.sum_b,
   S.sum_a,
   fun i => by have := S.pos_size i; omega,
   fun i h => by
     have := S.bip_valid i (by omega)
     exact ⟨this.2, this.1⟩⟩⟩

/-- Permutation equivalence of two `BipState m n` states. -/
def StateEquiv {m n : ℕ} (S₁ S₂ : BipState m n) : Prop :=
  ∃ e : Fin S₁.k ≃ Fin S₂.k,
    (∀ i, S₂.a (e i) = S₁.a i) ∧ (∀ i, S₂.b (e i) = S₁.b i)

lemma stateEquiv_k_eq {m n : ℕ} {S₁ S₂ : BipState m n} (h : StateEquiv S₁ S₂) : S₁.k = S₂.k := by
  rcases h with ⟨e, _, _⟩
  simpa using Fintype.card_congr e

lemma stateEquiv_Z_eq {m n : ℕ} {S₁ S₂ : BipState m n} (h : StateEquiv S₁ S₂) : Z S₁ = Z S₂ := by
  rcases h with ⟨e, ha, hb⟩
  rw [Z_eq, Z_eq]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun i => by rw [ha i, hb i])

lemma stateEquiv_merge {m n : ℕ} {S₁ S₂ : BipState m n}
    (e : Fin S₁.k ≃ Fin S₂.k) (ha : ∀ x, S₂.a (e x) = S₁.a x) (hb : ∀ x, S₂.b (e x) = S₁.b x)
    (i₁ j₁ : Fin S₁.k) (hij₁ : i₁ < j₁) (hw₁ : 0 < wNat S₁ i₁ j₁)
    (i₂ j₂ : Fin S₂.k) (hij₂ : i₂ < j₂) (hw₂ : 0 < wNat S₂ i₂ j₂)
    (hpair : (e i₁ = i₂ ∧ e j₁ = j₂) ∨ (e i₁ = j₂ ∧ e j₁ = i₂)) :
    StateEquiv (mergeState S₁ i₁ j₁ hij₁ hw₁) (mergeState S₂ i₂ j₂ hij₂ hw₂) := by
  have hk : S₁.k = S₂.k := by simpa using Fintype.card_congr e
  have hne₂ : i₂ ≠ j₂ := ne_of_lt hij₂
  have hex_r : ∀ r : Fin (S₁.k - 1),
      ∃ r' : Fin (S₂.k - 1),
        (skipIdx j₁ r = i₁ ∧ skipIdx j₂ r' = i₂) ∨
        (skipIdx j₁ r ≠ i₁ ∧ skipIdx j₂ r' = e (skipIdx j₁ r)) := by
    intro r
    by_cases hri : skipIdx j₁ r = i₁
    · refine ⟨⟨i₂.1, by have := hij₂; have := j₂.2; omega⟩, Or.inl ⟨hri, ?_⟩⟩
      ext; simp [skipIdx, hij₂]
    · have hne_j₂ : e (skipIdx j₁ r) ≠ j₂ := by
        intro heq
        rcases hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · exact skipIdx_ne j₁ r (e.injective (heq.trans hj.symm))
        · exact hri (e.injective (heq.trans hi.symm))
      by_cases hlt : (e (skipIdx j₁ r)).1 < j₂.1
      · refine ⟨⟨(e (skipIdx j₁ r)).1, by have := j₂.2; omega⟩, Or.inr ⟨hri, ?_⟩⟩
        ext
        rw [skipIdx_val]
        simp only [hlt, ↓reduceIte]
      · have hgt : j₂.1 < (e (skipIdx j₁ r)).1 := by
          have : (e (skipIdx j₁ r)).1 ≠ j₂.1 := fun h => hne_j₂ (Fin.ext h)
          omega
        refine ⟨⟨(e (skipIdx j₁ r)).1 - 1, by have := (e (skipIdx j₁ r)).2; omega⟩, Or.inr ⟨hri, ?_⟩⟩
        ext
        have hnot : ¬ ((e (skipIdx j₁ r)).1 - 1 < j₂.1) := by omega
        rw [skipIdx_val]
        simp only [hnot, ↓reduceIte]; omega
  choose f hf using hex_r
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    have h1 := hf r₁
    have h2 := hf r₂
    rw [heq] at h1
    rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact skipIdx_injective j₁ (h1a.trans h2a.symm)
    · exfalso
      have he : e (skipIdx j₁ r₂) = i₂ := h2b.symm.trans h1b
      rcases hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact h2a (e.injective (he.trans hi.symm))
      · exact skipIdx_ne j₁ r₂ (e.injective (he.trans hj.symm))
    · exfalso
      have he : e (skipIdx j₁ r₁) = i₂ := h1b.symm.trans h2b
      rcases hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact h1a (e.injective (he.trans hi.symm))
      · exact skipIdx_ne j₁ r₁ (e.injective (he.trans hj.symm))
    · exact skipIdx_injective j₁ (e.injective (h1b.symm.trans h2b))
  have hcard : Fintype.card (Fin (S₁.k - 1)) = Fintype.card (Fin (S₂.k - 1)) := by
    simp [hk]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  refine ⟨Equiv.ofBijective f hf_bij, ?_, ?_⟩
  · intro r
    change mergeVec i₂ j₂ S₂.a (f r) = mergeVec i₁ j₁ S₁.a r
    unfold mergeVec
    rcases hf r with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h2, h1, ↓reduceIte]
      rcases hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [← hi, ← hj, ha, ha]
      · rw [← hi, ← hj, ha, ha, add_comm]
    · have hne_i₂ : skipIdx j₂ (f r) ≠ i₂ := by
        rw [h2]; intro heq
        rcases hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · exact h1 (e.injective (heq.trans hi.symm))
        · exact skipIdx_ne j₁ r (e.injective (heq.trans hj.symm))
      simp only [hne_i₂, h1, ↓reduceIte]
      rw [h2, ha]
  · intro r
    change mergeVec i₂ j₂ S₂.b (f r) = mergeVec i₁ j₁ S₁.b r
    unfold mergeVec
    rcases hf r with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h2, h1, ↓reduceIte]
      rcases hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [← hi, ← hj, hb, hb]
      · rw [← hi, ← hj, hb, hb, add_comm]
    · have hne_i₂ : skipIdx j₂ (f r) ≠ i₂ := by
        rw [h2]; intro heq
        rcases hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · exact h1 (e.injective (heq.trans hi.symm))
        · exact skipIdx_ne j₁ r (e.injective (heq.trans hj.symm))
      simp only [hne_i₂, h1, ↓reduceIte]
      rw [h2, hb]

/-- Permutation invariance of `coalescentExpect` for any permutation-invariant reward `r`. -/
theorem coalescentExpect_stateEquiv {m n : ℕ} (r : BipState m n → ℝ)
    (hr : ∀ T₁ T₂ : BipState m n, StateEquiv T₁ T₂ → r T₁ = r T₂)
    {S₁ S₂ : BipState m n} (heq : StateEquiv S₁ S₂) :
    coalescentExpect r S₁ = coalescentExpect r S₂ := by
  suffices ∀ t : ℕ, ∀ S₁ S₂ : BipState m n, S₁.k - 1 = t → StateEquiv S₁ S₂ →
      coalescentExpect r S₁ = coalescentExpect r S₂ from this (S₁.k - 1) S₁ S₂ rfl heq
  intro t
  induction t with
  | zero =>
    intro S₁ S₂ ht hEq
    have hk1 : S₁.k = 1 := by have := S₁.hk; omega
    have hk2 : S₂.k = 1 := (stateEquiv_k_eq hEq).symm.trans hk1
    rw [coalescentExpect_of_k_eq_one _ S₁ hk1, coalescentExpect_of_k_eq_one _ S₂ hk2]
  | succ t ih =>
    intro S₁ S₂ ht hEq
    have hk_eq : S₁.k = S₂.k := stateEquiv_k_eq hEq
    have hk1 : 2 ≤ S₁.k := by omega
    have hk2 : 2 ≤ S₂.k := by omega
    rw [coalescentExpect_step _ S₁ hk1, coalescentExpect_step _ S₂ hk2, hr S₁ S₂ hEq]
    congr 1
    unfold stepExpect
    rw [stateEquiv_Z_eq hEq]
    congr 1
    rcases hEq with ⟨e, ha, hb⟩
    let mapPair : {p // p ∈ pairs S₁.k} → {q // q ∈ pairs S₂.k} := fun p =>
      if hlt : e p.1.1 < e p.1.2 then ⟨(e p.1.1, e p.1.2), mem_pairs.mpr hlt⟩
      else ⟨(e p.1.2, e p.1.1), mem_pairs.mpr (by
        have hne : e p.1.1 ≠ e p.1.2 := fun h => ne_of_lt (mem_pairs.mp p.2) (e.injective h)
        exact lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)⟩
    refine Finset.sum_bij (fun p _ => mapPair p) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_attach _ _
    · intro p₁ _ p₂ _ h
      have hval : (mapPair p₁).1 = (mapPair p₂).1 := congrArg Subtype.val h
      simp only [mapPair] at hval
      split_ifs at hval with h1 h2 h2
      · apply Subtype.ext; apply Prod.ext
        · exact e.injective (congrArg Prod.fst hval)
        · exact e.injective (congrArg Prod.snd hval)
      · exfalso
        have h1' := e.injective (congrArg Prod.fst hval)
        have h2' := e.injective (congrArg Prod.snd hval)
        exact lt_asymm (mem_pairs.mp p₁.2) (by rw [h1', h2']; exact mem_pairs.mp p₂.2)
      · exfalso
        have h1' := e.injective (congrArg Prod.fst hval)
        have h2' := e.injective (congrArg Prod.snd hval)
        have hlt2 := mem_pairs.mp p₂.2
        rw [← h1', ← h2'] at hlt2
        exact lt_asymm (mem_pairs.mp p₁.2) hlt2
      · apply Subtype.ext; apply Prod.ext
        · exact e.injective (congrArg Prod.snd hval)
        · exact e.injective (congrArg Prod.fst hval)
    · intro q _
      by_cases hlt : e.symm q.1.1 < e.symm q.1.2
      · refine ⟨⟨(e.symm q.1.1, e.symm q.1.2), mem_pairs.mpr hlt⟩, Finset.mem_attach _ _, ?_⟩
        apply Subtype.ext; simp only [mapPair, Equiv.apply_symm_apply, mem_pairs.mp q.2, ↓reduceDIte]
      · have hgt : e.symm q.1.2 < e.symm q.1.1 := by
          have hne : e.symm q.1.1 ≠ e.symm q.1.2 := fun h =>
            ne_of_lt (mem_pairs.mp q.2) (e.symm.injective h)
          exact lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        refine ⟨⟨(e.symm q.1.2, e.symm q.1.1), mem_pairs.mpr hgt⟩, Finset.mem_attach _ _, ?_⟩
        apply Subtype.ext
        have hnot : ¬ (q.1.2 < q.1.1) := not_lt_of_gt (mem_pairs.mp q.2)
        simp only [mapPair, Equiv.apply_symm_apply, hnot, ↓reduceDIte]
    · intro p _
      have hw_eq : wNat S₁ p.1.1 p.1.2 = wNat S₂ (mapPair p).1.1 (mapPair p).1.2 := by
        simp only [mapPair, wNat]
        split_ifs
        · rw [ha, ha, hb, hb]
        · rw [ha, ha, hb, hb]; ring
      have hpair : (e p.1.1 = (mapPair p).1.1 ∧ e p.1.2 = (mapPair p).1.2) ∨
          (e p.1.1 = (mapPair p).1.2 ∧ e p.1.2 = (mapPair p).1.1) := by
        simp only [mapPair]
        split_ifs
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      split_ifs with hw1 hw2 hw2
      · have hmeq := stateEquiv_merge e ha hb p.1.1 p.1.2 (mem_pairs.mp p.2) hw1
          (mapPair p).1.1 (mapPair p).1.2 (mem_pairs.mp (mapPair p).2) hw2 hpair
        have hih := ih _ _ (by simp [mergeState]; omega) hmeq
        simp only [w, hw_eq, hih]
      · omega
      · omega
      · rfl

lemma expectedPhiL_swapState {m n : ℕ} (S : BipState m n) :
    expectedPhiL (swapState S) = expectedPhiR S := by
  suffices ∀ t : ℕ, ∀ S : BipState m n, S.k - 1 = t →
      expectedPhiL (swapState S) = expectedPhiR S from this (S.k - 1) S rfl
  intro t
  induction t with
  | zero =>
    intro S ht
    have hk1 : S.k = 1 := by have := S.hk; omega
    rw [expectedPhiL, expectedPhiR, coalescentExpect_of_k_eq_one _ (swapState S) hk1, coalescentExpect_of_k_eq_one _ S hk1]
  | succ t ih =>
    intro S ht
    have hk2 : 2 ≤ S.k := by omega
    unfold expectedPhiL expectedPhiR
    rw [coalescentExpect_step _ (swapState S) hk2, coalescentExpect_step _ S hk2]
    have hZ : Z (swapState S) = Z S := by
      rw [Z_eq, Z_eq, mul_comm]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [swapState, mul_comm]
    have hdelta : expectedDeltaPhiL (swapState S) = expectedDeltaPhiR S := by
      unfold expectedDeltaPhiL expectedDeltaPhiR
      rw [hZ]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [swapState, BipState.a_mk, BipState.b_mk]; ring
    rw [hdelta]
    congr 1
    unfold stepExpect
    rw [hZ]
    congr 1
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hw_eq : wNat (swapState S) p.1.1 p.1.2 = wNat S p.1.1 p.1.2 := by
      simp [swapState, wNat]; ring
    split_ifs with hw1 hw2 hw2
    · have hms : mergeState (swapState S) p.1.1 p.1.2 (mem_pairs.mp p.2) hw1 =
          swapState (mergeState S p.1.1 p.1.2 (mem_pairs.mp p.2) hw2) := rfl
      rw [hms]
      have hih := ih (mergeState S p.1.1 p.1.2 (mem_pairs.mp p.2) hw2) (by simp [mergeState]; omega)
      simp only [w, hw_eq]
      exact congrArg _ hih
    · omega
    · omega
    · rfl

/-- On balanced `K_{n,n}`, part symmetry implies `E[Φ_L] = E[Φ_R]` and hence `p_L = p_R = p_adj`. -/
theorem expectedPhiL_eq_expectedPhiR_balanced (n : ℕ) (hn : 1 ≤ n) :
    expectedPhiL (initState n n hn hn) = expectedPhiR (initState n n hn hn) := by
  have heq : StateEquiv (initState n n hn hn) (swapState (initState n n hn hn)) := by
    let e : Fin (n + n) ≃ Fin (n + n) :=
      { toFun := fun i => if h : i.1 < n then ⟨i.1 + n, by omega⟩ else ⟨i.1 - n, by omega⟩
        invFun := fun i => if h : i.1 < n then ⟨i.1 + n, by omega⟩ else ⟨i.1 - n, by omega⟩
        left_inv := fun i => by
          ext; have := i.2
          by_cases h1 : i.1 < n
          · simp only [h1, ↓reduceDIte, show ¬(i.1 + n < n) by omega]; omega
          · simp only [h1, ↓reduceDIte, show i.1 - n < n by omega]; omega
        right_inv := fun i => by
          ext; have := i.2
          by_cases h1 : i.1 < n
          · simp only [h1, ↓reduceDIte, show ¬(i.1 + n < n) by omega]; omega
          · simp only [h1, ↓reduceDIte, show i.1 - n < n by omega]; omega }
    refine ⟨e, ?_, ?_⟩
    · intro i
      have hi : i.1 < n + n := i.2
      change (if (e i).1 < n then 0 else 1) = (if i.1 < n then 1 else 0)
      by_cases h : i.1 < n
      · have he : (e i).1 = i.1 + n := by simp [e, h]
        simp only [he, h, show ¬(i.1 + n < n) by omega, ↓reduceIte]
      · have he : (e i).1 = i.1 - n := by simp [e, h]
        simp only [he, h, show i.1 - n < n by omega, ↓reduceIte]
    · intro i
      have hi : i.1 < n + n := i.2
      change (if (e i).1 < n then 1 else 0) = (if i.1 < n then 0 else 1)
      by_cases h : i.1 < n
      · have he : (e i).1 = i.1 + n := by simp [e, h]
        simp only [he, h, show ¬(i.1 + n < n) by omega, ↓reduceIte]
      · have he : (e i).1 = i.1 - n := by simp [e, h]
        simp only [he, h, show i.1 - n < n by omega, ↓reduceIte]
  have hinv : ∀ T₁ T₂ : BipState n n, StateEquiv T₁ T₂ →
      expectedDeltaPhiL T₁ = expectedDeltaPhiL T₂ := by
    intro T₁ T₂ hT
    unfold expectedDeltaPhiL
    rw [stateEquiv_Z_eq hT]
    rcases hT with ⟨e, ha, hb⟩
    congr 1
    exact Fintype.sum_equiv e _ _ (fun i => by rw [ha i, hb i])
  calc expectedPhiL (initState n n hn hn)
      = expectedPhiL (swapState (initState n n hn hn)) :=
          coalescentExpect_stateEquiv expectedDeltaPhiL hinv heq
    _ = expectedPhiR (initState n n hn hn) := expectedPhiL_swapState _

theorem pL_eq_pAdj_balanced (n : ℕ) (hn : 1 ≤ n) :
    pL n n hn hn = pAdj n ∧ pR n n hn hn = pAdj n ∧ pDisjMN n n hn hn = pDisj n := by
  have hsym := expectedPhiL_eq_expectedPhiR_balanced n hn
  have hphi := expectedPhi_eq_add (initState n n hn hn)
  simp only [pL, pR, pDisjMN, pAdj, pDisj, hn, ↓reduceDIte, hphi, hsym]
  have h1 : expectedPhiR (initState n n hn hn) / ((n : ℝ) * n * ((n : ℝ) - 1)) =
      (expectedPhiR (initState n n hn hn) + expectedPhiR (initState n n hn hn)) /
        (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
    rw [show expectedPhiR (initState n n hn hn) + expectedPhiR (initState n n hn hn) =
        2 * expectedPhiR (initState n n hn hn) by ring,
      show 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) = 2 * ((n : ℝ) * n * ((n : ℝ) - 1)) by ring,
      mul_div_mul_left _ _ two_ne_zero]
  refine ⟨h1, h1, ?_⟩
  congr 1 <;> ring

/-! ## Section 2: Theorem 1 — Exact Finite-`(m, n)` Skewed-Imbalance Master Identity -/

/-- One-step exact skewed-imbalance identity at every state `S` with `Z(S) > 0`. -/
theorem theorem1_one_step {m n : ℕ} (S : BipState m n) (hZ : 0 < Z S) :
    (m : ℝ) ^ 2 * expectedDeltaPhiL S + (n : ℝ) ^ 2 * expectedDeltaPhiR S =
      2 * ((m : ℝ) + n) ^ 2 -
        2 * (m : ℝ) * n * ((m : ℝ) + n) * (((S.k : ℝ) - 1) / Z S) -
        2 * skewedImbRate S := by
  unfold expectedDeltaPhiL expectedDeltaPhiR skewedImbRate
  have hL : ∑ i : Fin S.k, ((n : ℝ) - S.b i) * ((S.a i : ℝ) + S.b i - 1) =
      (n : ℝ) * ((n : ℝ) - S.k + 1) + Z S - ∑ i : Fin S.k, (S.b i : ℝ) ^ 2 := by
    have hexp : ∑ i : Fin S.k, ((n : ℝ) - S.b i) * ((S.a i : ℝ) + S.b i - 1) =
        (n : ℝ) * (∑ i : Fin S.k, (S.a i : ℝ)) + (n : ℝ) * (∑ i : Fin S.k, (S.b i : ℝ)) -
        (n : ℝ) * (∑ _i : Fin S.k, (1 : ℝ)) - (∑ i : Fin S.k, (S.a i : ℝ) * S.b i) -
        (∑ i : Fin S.k, (S.b i : ℝ) ^ 2) + (∑ i : Fin S.k, (S.b i : ℝ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hexp, sum_a_real, sum_b_real]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith [Z_eq S]
  have hR : ∑ i : Fin S.k, ((m : ℝ) - S.a i) * ((S.a i : ℝ) + S.b i - 1) =
      (m : ℝ) * ((m : ℝ) - S.k + 1) + Z S - ∑ i : Fin S.k, (S.a i : ℝ) ^ 2 := by
    have hexp : ∑ i : Fin S.k, ((m : ℝ) - S.a i) * ((S.a i : ℝ) + S.b i - 1) =
        (m : ℝ) * (∑ i : Fin S.k, (S.a i : ℝ)) + (m : ℝ) * (∑ i : Fin S.k, (S.b i : ℝ)) -
        (m : ℝ) * (∑ _i : Fin S.k, (1 : ℝ)) - (∑ i : Fin S.k, (S.a i : ℝ) * S.b i) -
        (∑ i : Fin S.k, (S.a i : ℝ) ^ 2) + (∑ i : Fin S.k, (S.a i : ℝ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hexp, sum_a_real, sum_b_real]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith [Z_eq S]
  have hD : ∑ i : Fin S.k, ((n : ℝ) * S.a i - (m : ℝ) * S.b i) ^ 2 =
      (n : ℝ) ^ 2 * (∑ i : Fin S.k, (S.a i : ℝ) ^ 2) +
      (m : ℝ) ^ 2 * (∑ i : Fin S.k, (S.b i : ℝ) ^ 2) -
      2 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) * n * Z S := by
    have hexp : ∑ i : Fin S.k, ((n : ℝ) * S.a i - (m : ℝ) * S.b i) ^ 2 =
        (n : ℝ) ^ 2 * (∑ i : Fin S.k, (S.a i : ℝ) ^ 2) +
        (m : ℝ) ^ 2 * (∑ i : Fin S.k, (S.b i : ℝ) ^ 2) -
        2 * (m : ℝ) * n * (∑ i : Fin S.k, (S.a i : ℝ) * S.b i) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hexp, Z_eq S]
    ring
  rw [hL, hR, hD]
  field_simp [hZ.ne']
  ring

/-- **Theorem 1 (Exact Finite-`(m, n)` Skewed-Imbalance Master Identity for `K_{m,n}`)**, Equation (2). -/
theorem theorem1 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let hm1 : 1 ≤ m := by omega
    let hn1 : 1 ≤ n := by omega
    let S0 := initState m n hm1 hn1
    (m : ℝ) ^ 2 * expectedPhiL S0 + (n : ℝ) ^ 2 * expectedPhiR S0 =
      2 * ((m : ℝ) + n) ^ 2 * ((m : ℝ) + n - 1) -
        2 * (m : ℝ) * n * ((m : ℝ) + n) * expectedLength S0 -
        2 * expectedSkewedImb S0 := by
  intro hm1 hn1 S0
  have h1 : coalescentExpect
      (fun T => (m : ℝ) ^ 2 * expectedDeltaPhiL T + (n : ℝ) ^ 2 * expectedDeltaPhiR T) S0 =
      coalescentExpect
      (fun T => 2 * ((m : ℝ) + n) ^ 2 -
        2 * (m : ℝ) * n * ((m : ℝ) + n) * (((T.k : ℝ) - 1) / Z T) -
        2 * skewedImbRate T) S0 :=
    coalescentExpect_congr (fun T hT => theorem1_one_step T (Z_pos hm1 hn1 T hT)) S0
  rw [coalescentExpect_add, coalescentExpect_const_mul, coalescentExpect_const_mul,
    coalescentExpect_sub, coalescentExpect_sub, coalescentExpect_const hm1 hn1,
    coalescentExpect_const_mul, coalescentExpect_const_mul] at h1
  have hk0 : (S0.k : ℝ) = (m : ℝ) + n := by simp [S0, initState]
  rw [hk0] at h1
  unfold expectedPhiL expectedPhiR expectedLength expectedSkewedImb
  linarith

/-- Balanced `m = n` specialization of Theorem 1, Equation (3). -/
theorem theorem1_balanced (n : ℕ) (hn : 2 ≤ n) :
    let hn1 : 1 ≤ n := by omega
    let S0 := initState n n hn1 hn1
    expectedPhi S0 =
      8 * (2 * (n : ℝ) - 1) - 4 * (n : ℝ) * expectedLength S0 - 2 * expectedBalImb S0 ∧
    (expectedPhi S0 + 2 * (2 * (n : ℝ) - 1)) / (2 * (n : ℝ)) =
      10 * (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) - 2 * expectedLength S0 -
        expectedBalImb S0 / (n : ℝ) := by
  intro hn1 S0
  have hT1 := theorem1 n n hn hn
  dsimp only at hT1
  have hskew : expectedSkewedImb S0 = (n : ℝ) ^ 2 * expectedBalImb S0 := by
    unfold expectedSkewedImb expectedBalImb
    rw [← coalescentExpect_const_mul]
    refine coalescentExpect_congr (fun T _ => ?_) S0
    unfold skewedImbRate W d
    have hsum : ∑ i : Fin T.k, ((n : ℝ) * T.a i - (n : ℝ) * T.b i) ^ 2 =
        (n : ℝ) ^ 2 * ∑ i : Fin T.k, ((T.a i : ℝ) - T.b i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsum]; ring
  have hphi : expectedPhi S0 = expectedPhiL S0 + expectedPhiR S0 := expectedPhi_eq_add S0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmain : expectedPhi S0 =
      8 * (2 * (n : ℝ) - 1) - 4 * (n : ℝ) * expectedLength S0 - 2 * expectedBalImb S0 := by
    have hmul : (n : ℝ) ^ 2 * expectedPhi S0 =
        (n : ℝ) ^ 2 * (8 * (2 * (n : ℝ) - 1) - 4 * (n : ℝ) * expectedLength S0 -
          2 * expectedBalImb S0) := by
      calc (n : ℝ) ^ 2 * expectedPhi S0
          = (n : ℝ) ^ 2 * expectedPhiL S0 + (n : ℝ) ^ 2 * expectedPhiR S0 := by rw [hphi]; ring
        _ = 2 * ((n : ℝ) + n) ^ 2 * ((n : ℝ) + n - 1) -
              2 * (n : ℝ) * n * ((n : ℝ) + n) * expectedLength S0 -
              2 * expectedSkewedImb S0 := hT1
        _ = (n : ℝ) ^ 2 * (8 * (2 * (n : ℝ) - 1) - 4 * (n : ℝ) * expectedLength S0 -
              2 * expectedBalImb S0) := by rw [hskew]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hn_pos.ne') hmul
  refine ⟨hmain, ?_⟩
  rw [hmain]
  field_simp [hn_pos.ne']
  ring

/-! ## Section 3: Theorem 2 — Exact Closed-Form Strict p-NC for `K_{2,n}` (all `n ≥ 2`) -/

lemma card_OmegaK2n (n : ℕ) : Fintype.card (OmegaK2n n) = n * 2 ^ n := by
  simp [OmegaK2n, Fintype.card_prod]

lemma two_mul_card_bool_eq {n : ℕ} (j : Fin n) (s : Bool) :
    2 * (Finset.univ.filter (fun X : Fin n → Bool => X j = s)).card = 2 ^ n := by
  let A := Finset.univ.filter (fun X : Fin n → Bool => X j = s)
  let B := Finset.univ.filter (fun X : Fin n → Bool => X j = !s)
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun X _ => Function.update X j (!X j)) ?_ ?_ ?_
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hX ⊢
      simp [Function.update_self, hX]
    · intro X₁ _ X₂ _ h
      funext i
      by_cases hi : i = j
      · subst hi
        have := congrFun h i
        simp only [Function.update_self] at this
        cases h1 : X₁ i <;> cases h2 : X₂ i <;> simp_all
      · have := congrFun h i
        simpa [Function.update_of_ne hi] using this
    · intro Y hY
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hY ⊢
      refine ⟨Function.update Y j (!Y j), by simp [Function.update_self, hY], ?_⟩
      funext i
      by_cases hi : i = j
      · subst hi; simp [Function.update_self]
      · simp [Function.update_of_ne hi]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro X _ h1 h2; rw [h1] at h2; cases s <;> simp at h2
  have hunion : A ∪ B = Finset.univ := by
    ext X
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
    cases s <;> cases X j <;> simp
  have htot : A.card + B.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    simp
  change 2 * A.card = 2 ^ n
  omega

lemma four_mul_card_bool_pair {n : ℕ} {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (s₁ s₂ : Bool) :
    4 * (Finset.univ.filter (fun X : Fin n → Bool => X j₁ = s₁ ∧ X j₂ = s₂)).card = 2 ^ n := by
  let A := Finset.univ.filter (fun X : Fin n → Bool => X j₁ = s₁ ∧ X j₂ = s₂)
  let B := Finset.univ.filter (fun X : Fin n → Bool => X j₁ = !s₁ ∧ X j₂ = s₂)
  let C := Finset.univ.filter (fun X : Fin n → Bool => X j₂ = s₂)
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun X _ => Function.update X j₁ (!X j₁)) ?_ ?_ ?_
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hX ⊢
      exact ⟨by simp [Function.update_self, hX.1], by simp [Function.update_of_ne hne.symm, hX.2]⟩
    · intro X₁ _ X₂ _ h
      funext i
      by_cases hi : i = j₁
      · subst hi
        have := congrFun h i
        simp only [Function.update_self] at this
        cases h1 : X₁ i <;> cases h2 : X₂ i <;> simp_all
      · have := congrFun h i
        simpa [Function.update_of_ne hi] using this
    · intro Y hY
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hY ⊢
      refine ⟨Function.update Y j₁ (!Y j₁),
        ⟨by simp [Function.update_self, hY.1], by simp [Function.update_of_ne hne.symm, hY.2]⟩, ?_⟩
      funext i
      by_cases hi : i = j₁
      · subst hi; simp [Function.update_self]
      · simp [Function.update_of_ne hi]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro X _ h1 h2; rw [h1.1] at h2; cases s₁ <;> simp at h2
  have hunion : A ∪ B = C := by
    ext X
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h; cases s₁ <;> cases h1 : X j₁ <;> simp [h]
  have hsum : A.card + B.card = C.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hC : 2 * C.card = 2 ^ n := two_mul_card_bool_eq j₂ s₂
  change 4 * A.card = 2 ^ n
  omega

/-- Exact single-edge inclusion probability `p_0 = (n + 1) / (2 n)` in `K_{2,n}`. -/
theorem theorem2_p0 {n : ℕ} (hn : 2 ≤ n) (side : Bool) (j : Fin n) :
    probK2n (fun ω : OmegaK2n n => inK2nMST ω side j) = ((n : ℝ) + 1) / (2 * n) := by
  unfold probK2n
  rw [card_OmegaK2n]
  let E1 := (Finset.univ : Finset (OmegaK2n n)).filter (fun ω => ω.1 = j)
  let E2 := (Finset.univ : Finset (OmegaK2n n)).filter (fun ω => ω.1 ≠ j ∧ ω.2 j = side)
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_filter]; intro ω _ h1 h2; exact h2.1 h1
  have hunion : Finset.univ.filter (fun ω : OmegaK2n n => inK2nMST ω side j) = E1 ∪ E2 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, E1, E2]
    unfold inK2nMST; dsimp only
    tauto
  have hc1 : E1.card = 2 ^ n := by
    have hE1 : E1 = ({j} : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n → Bool)) := by
      ext ⟨a, b⟩; simp [E1, eq_comm]
    rw [hE1, Finset.card_product]; simp
  have hc2 : 2 * E2.card = (n - 1) * 2 ^ n := by
    have hE2 : E2 = (Finset.univ.erase j) ×ˢ
        (Finset.univ.filter (fun X : Fin n → Bool => X j = side)) := by
      ext ⟨a, b⟩; simp [E2]
    rw [hE2, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
    have hb := two_mul_card_bool_eq j side
    calc 2 * ((n - 1) * (Finset.univ.filter (fun X : Fin n → Bool => X j = side)).card)
        = (n - 1) * (2 * (Finset.univ.filter (fun X : Fin n → Bool => X j = side)).card) := by ring
      _ = (n - 1) * 2 ^ n := by rw [hb]
  have htot : 2 * (Finset.univ.filter (fun ω : OmegaK2n n => inK2nMST ω side j)).card =
      (n + 1) * 2 ^ n := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hsub : 2 + (n - 1) = n + 1 := by omega
    calc 2 * (E1.card + E2.card) = 2 * E1.card + 2 * E2.card := by ring
      _ = 2 * 2 ^ n + (n - 1) * 2 ^ n := by rw [hc1, hc2]
      _ = (2 + (n - 1)) * 2 ^ n := by ring
      _ = (n + 1) * 2 ^ n := by rw [hsub]
  have htotR : (2 : ℝ) * ((Finset.univ.filter (fun ω : OmegaK2n n => inK2nMST ω side j)).card : ℝ) =
      ((n : ℝ) + 1) * (2 : ℝ) ^ n := by exact_mod_cast htot
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [hn_pos.ne', h2n_pos.ne']
  linarith

/-- Exact `R`-adjacent pair probability `p_R = 1/n = p_0^2 - (n - 1)^2 / (4 n^2) < p_0^2` in `K_{2,n}`. -/
theorem theorem2_pR {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    let p0v := ((n : ℝ) + 1) / (2 * n)
    probK2n (fun ω : OmegaK2n n => inK2nMST ω true j ∧ inK2nMST ω false j) = 1 / (n : ℝ) ∧
    (1 / (n : ℝ)) = p0v ^ 2 - ((n : ℝ) - 1) ^ 2 / (4 * (n : ℝ) ^ 2) ∧
    probK2n (fun ω : OmegaK2n n => inK2nMST ω true j ∧ inK2nMST ω false j) < p0v ^ 2 := by
  intro p0v
  have hiff : ∀ ω : OmegaK2n n, (inK2nMST ω true j ∧ inK2nMST ω false j) ↔ ω.1 = j := by
    intro ω
    unfold inK2nMST
    cases h : ω.2 j <;> simp
  have hprob : probK2n (fun ω : OmegaK2n n => inK2nMST ω true j ∧ inK2nMST ω false j) = 1 / (n : ℝ) := by
    unfold probK2n
    rw [card_OmegaK2n]
    have hfilt : (Finset.univ.filter (fun ω : OmegaK2n n => inK2nMST ω true j ∧ inK2nMST ω false j)) =
        ({j} : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n → Bool)) := by
      ext ⟨a, b⟩; simp [hiff, eq_comm]
    rw [hfilt, Finset.card_product]
    simp only [Finset.card_singleton, one_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    field_simp [hn_pos.ne', h2n_pos.ne']
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have halg : (1 / (n : ℝ)) = p0v ^ 2 - ((n : ℝ) - 1) ^ 2 / (4 * (n : ℝ) ^ 2) := by
    simp only [p0v]; field_simp [hn_pos.ne']; ring
  refine ⟨hprob, halg, ?_⟩
  rw [hprob, halg]
  have hgap : 0 < ((n : ℝ) - 1) ^ 2 / (4 * (n : ℝ) ^ 2) := by positivity
  linarith

/-- Unified exact pair probability for two edges at distinct `R`-vertices `j₁ ≠ j₂` (covers both `p_L` and `p_disj`). -/
theorem theorem2_pair_distinct_R {n : ℕ} (hn : 2 ≤ n) (s₁ s₂ : Bool)
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    let p0v := ((n : ℝ) + 1) / (2 * n)
    probK2n (fun ω : OmegaK2n n => inK2nMST ω s₁ j₁ ∧ inK2nMST ω s₂ j₂) = ((n : ℝ) + 2) / (4 * n) ∧
    (((n : ℝ) + 2) / (4 * n)) = p0v ^ 2 - 1 / (4 * (n : ℝ) ^ 2) ∧
    probK2n (fun ω : OmegaK2n n => inK2nMST ω s₁ j₁ ∧ inK2nMST ω s₂ j₂) < p0v ^ 2 := by
  intro p0v
  let E := Finset.univ.filter (fun ω : OmegaK2n n => inK2nMST ω s₁ j₁ ∧ inK2nMST ω s₂ j₂)
  let E1 := (Finset.univ : Finset (OmegaK2n n)).filter (fun ω => ω.1 = j₁ ∧ ω.2 j₂ = s₂)
  let E2 := (Finset.univ : Finset (OmegaK2n n)).filter (fun ω => ω.1 = j₂ ∧ ω.2 j₁ = s₁)
  let E3 := (Finset.univ : Finset (OmegaK2n n)).filter
    (fun ω => ω.1 ≠ j₁ ∧ ω.1 ≠ j₂ ∧ ω.2 j₁ = s₁ ∧ ω.2 j₂ = s₂)
  have hd12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_filter]; intro ω _ h1 h2; exact hne (h1.1.symm.trans h2.1)
  have hd12_3 : Disjoint (E1 ∪ E2) E3 := by
    rw [Finset.disjoint_left]
    intro ω h12 h3
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E1, E2, E3] at h12 h3
    rcases h12 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h3.1 h
    · exact h3.2.1 h
  have hunion : E = E1 ∪ E2 ∪ E3 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E, E1, E2, E3]
    unfold inK2nMST; dsimp only
    by_cases h1 : a = j₁
    · subst h1; simp [hne]
    · by_cases h2 : a = j₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hc1 : 4 * E1.card = 2 * 2 ^ n := by
    have hE1 : E1 = ({j₁} : Finset (Fin n)) ×ˢ
        (Finset.univ.filter (fun X : Fin n → Bool => X j₂ = s₂)) := by
      ext ⟨a, b⟩
      simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
    rw [hE1, Finset.card_product, Finset.card_singleton, one_mul]
    have hb := two_mul_card_bool_eq j₂ s₂
    omega
  have hc2 : 4 * E2.card = 2 * 2 ^ n := by
    have hE2 : E2 = ({j₂} : Finset (Fin n)) ×ˢ
        (Finset.univ.filter (fun X : Fin n → Bool => X j₁ = s₁)) := by
      ext ⟨a, b⟩
      simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
    rw [hE2, Finset.card_product, Finset.card_singleton, one_mul]
    have hb := two_mul_card_bool_eq j₁ s₁
    omega
  have hc3 : 4 * E3.card = (n - 2) * 2 ^ n := by
    have hE3 : E3 = ((Finset.univ.erase j₁).erase j₂) ×ˢ
        (Finset.univ.filter (fun X : Fin n → Bool => X j₁ = s₁ ∧ X j₂ = s₂)) := by
      ext ⟨a, b⟩
      simp only [E3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_erase]
      tauto
    rw [hE3, Finset.card_product]
    have hmem : j₂ ∈ (Finset.univ : Finset (Fin n)).erase j₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ j₁),
      Finset.card_univ, Fintype.card_fin]
    have hb := four_mul_card_bool_pair hne s₁ s₂
    calc 4 * ((n - 1 - 1) * (Finset.univ.filter (fun X : Fin n → Bool => X j₁ = s₁ ∧ X j₂ = s₂)).card)
        = (n - 2) * (4 * (Finset.univ.filter (fun X : Fin n → Bool => X j₁ = s₁ ∧ X j₂ = s₂)).card) := by
            have : n - 1 - 1 = n - 2 := by omega
            rw [this]; ring
      _ = (n - 2) * 2 ^ n := by rw [hb]
  have htot : 4 * E.card = (n + 2) * 2 ^ n := by
    rw [hunion, Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
    have hsub : 2 + 2 + (n - 2) = n + 2 := by omega
    calc 4 * (E1.card + E2.card + E3.card)
        = 4 * E1.card + 4 * E2.card + 4 * E3.card := by ring
      _ = 2 * 2 ^ n + 2 * 2 ^ n + (n - 2) * 2 ^ n := by rw [hc1, hc2, hc3]
      _ = (2 + 2 + (n - 2)) * 2 ^ n := by ring
      _ = (n + 2) * 2 ^ n := by rw [hsub]
  have hprob : probK2n (fun ω : OmegaK2n n => inK2nMST ω s₁ j₁ ∧ inK2nMST ω s₂ j₂) =
      ((n : ℝ) + 2) / (4 * n) := by
    unfold probK2n
    rw [card_OmegaK2n]
    have htotR : (4 : ℝ) * (E.card : ℝ) = ((n : ℝ) + 2) * (2 : ℝ) ^ n := by exact_mod_cast htot
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    change (E.card : ℝ) / ((n : ℝ) * (2 : ℝ) ^ n) = _
    field_simp [hn_pos.ne', h2n_pos.ne']
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have halg : (((n : ℝ) + 2) / (4 * n)) = p0v ^ 2 - 1 / (4 * (n : ℝ) ^ 2) := by
    simp only [p0v]; field_simp [hn_pos.ne']; ring
  refine ⟨hprob, halg, ?_⟩
  rw [hprob, halg]
  have hgap : 0 < 1 / (4 * (n : ℝ) ^ 2) := by positivity
  linarith

/-- **Theorem 2 (Exact Closed-Form Strict p-NC for `K_{2,n}`, all `n ≥ 2`)**:
exact closed forms and strict p-NC for `p_0`, `p_L`, `p_R`, and `p_disj`. -/
theorem theorem2 (n : ℕ) (hn : 2 ≤ n) :
    let j0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨1, by omega⟩
    let p0K := probK2n (fun ω : OmegaK2n n => inK2nMST ω true j0)
    let pRK := probK2n (fun ω : OmegaK2n n => inK2nMST ω true j0 ∧ inK2nMST ω false j0)
    let pLK := probK2n (fun ω : OmegaK2n n => inK2nMST ω true j0 ∧ inK2nMST ω true j1)
    let pDK := probK2n (fun ω : OmegaK2n n => inK2nMST ω true j0 ∧ inK2nMST ω false j1)
    p0K = ((n : ℝ) + 1) / (2 * n) ∧
    pRK = 1 / (n : ℝ) ∧ pRK = p0K ^ 2 - ((n : ℝ) - 1) ^ 2 / (4 * (n : ℝ) ^ 2) ∧ pRK < p0K ^ 2 ∧
    pLK = ((n : ℝ) + 2) / (4 * n) ∧ pLK = p0K ^ 2 - 1 / (4 * (n : ℝ) ^ 2) ∧ pLK < p0K ^ 2 ∧
    pDK = ((n : ℝ) + 2) / (4 * n) ∧ pDK = p0K ^ 2 - 1 / (4 * (n : ℝ) ^ 2) ∧ pDK < p0K ^ 2 := by
  intro j0 j1 p0K pRK pLK pDK
  have hne : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
  have hp0 : p0K = ((n : ℝ) + 1) / (2 * n) := theorem2_p0 hn true j0
  have hpR := theorem2_pR hn j0
  have hpL := theorem2_pair_distinct_R hn true true hne
  have hpD := theorem2_pair_distinct_R hn true false hne
  dsimp only at hpR hpL hpD
  rw [← hp0] at hpR hpL hpD
  exact ⟨hp0, hpR.1, hpR.1.trans hpR.2.1, hpR.2.2, hpL.1, hpL.1.trans hpL.2.1, hpL.2.2,
    hpD.1, hpD.1.trans hpD.2.1, hpD.2.2⟩

/-! ## Section 4: Theorem 3 — Percolation Positivity & Imbalance Bound Core -/

lemma pi_ge_pow_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℕ) :
    q ^ a ≤ pi q a b := by
  unfold BipartiteMST.pi
  rw [pow_add]
  have h1 : 0 ≤ q ^ b := pow_nonneg hq0.le b
  have h2 : q ^ a ≤ 1 := pow_le_one₀ hq0.le hq1.le
  nlinarith

lemma pi_ge_pow_right {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℕ) :
    q ^ b ≤ pi q a b := by
  unfold BipartiteMST.pi
  rw [pow_add]
  have h1 : 0 ≤ q ^ a := pow_nonneg hq0.le a
  have h2 : q ^ b ≤ 1 := pow_le_one₀ hq0.le hq1.le
  nlinarith

lemma pi_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℕ) :
    0 < pi q a b :=
  lt_of_lt_of_le (pow_pos hq0 a) (pi_ge_pow_left hq0 hq1 a b)

lemma imbalance_pow_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℕ) :
    0 ≤ ((a : ℝ) - b) * (q ^ b - q ^ a) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have h1 : (a : ℝ) - b < 0 := by
      have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hlt
      linarith
    have h2 : q ^ b < q ^ a := pow_lt_pow_right_of_lt_one₀ hq0 hq1 hlt
    nlinarith
  · simp
  · have h1 : (0 : ℝ) < (a : ℝ) - b := by
      have : (b : ℝ) < (a : ℝ) := by exact_mod_cast hgt
      linarith
    have h2 : q ^ a < q ^ b := pow_lt_pow_right_of_lt_one₀ hq0 hq1 hgt
    nlinarith

lemma imbalance_pow_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℕ} (hne : a ≠ b) :
    0 < ((a : ℝ) - b) * (q ^ b - q ^ a) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (a : ℝ) - b < 0 := by
      have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hlt
      linarith
    have h2 : q ^ b < q ^ a := pow_lt_pow_right_of_lt_one₀ hq0 hq1 hlt
    nlinarith
  · have h1 : (0 : ℝ) < (a : ℝ) - b := by
      have : (b : ℝ) < (a : ℝ) := by exact_mod_cast hgt
      linarith
    have h2 : q ^ a < q ^ b := pow_lt_pow_right_of_lt_one₀ hq0 hq1 hgt
    nlinarith

/-- Deterministic component-sum nonnegativity, strict positivity on unbalanced partitions,
and isolated-vertex lower bound in Theorem 3. -/
theorem theorem3_percSum_bounds {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (S : BipState m m) :
    (∀ i : Fin S.k,
      0 ≤ ((S.a i : ℝ) - S.b i) * (q ^ S.b i - q ^ S.a i) *
        ∏ j ∈ Finset.univ.erase i, pi q (S.a j) (S.b j)) ∧
    ((∃ i : Fin S.k, S.a i ≠ S.b i) → 0 < percSum q S) ∧
    (N1 S : ℝ) * (1 - q) * q ^ (m - 1) ≤ percSum q S := by
  have hterm : ∀ i : Fin S.k,
      0 ≤ ((S.a i : ℝ) - S.b i) * (q ^ S.b i - q ^ S.a i) *
        ∏ j ∈ Finset.univ.erase i, pi q (S.a j) (S.b j) := by
    intro i
    exact mul_nonneg (imbalance_pow_nonneg hq0 hq1 (S.a i) (S.b i))
      (Finset.prod_nonneg (fun j _ => (pi_pos hq0 hq1 (S.a j) (S.b j)).le))
  refine ⟨hterm, ?_, ?_⟩
  · rintro ⟨i, hne⟩
    have hpos : 0 < ((S.a i : ℝ) - S.b i) * (q ^ S.b i - q ^ S.a i) *
        ∏ j ∈ Finset.univ.erase i, pi q (S.a j) (S.b j) :=
      mul_pos (imbalance_pow_pos hq0 hq1 hne)
        (Finset.prod_pos (fun j _ => pi_pos hq0 hq1 (S.a j) (S.b j)))
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i))
  · let S1set := Finset.univ.filter (fun i : Fin S.k => s S i = 1)
    have hsub : ∑ i ∈ S1set,
        ((S.a i : ℝ) - S.b i) * (q ^ S.b i - q ^ S.a i) *
          ∏ j ∈ Finset.univ.erase i, pi q (S.a j) (S.b j) ≤ percSum q S :=
      Finset.sum_le_univ_sum_of_nonneg hterm
    refine le_trans ?_ hsub
    have hconst : (N1 S : ℝ) * (1 - q) * q ^ (m - 1) =
        ∑ _i ∈ S1set, (1 - q) * q ^ (m - 1) := by
      simp [N1, S1set, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hconst]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hs1 : S.a i + S.b i = 1 := (Finset.mem_filter.mp hi).2
    have h1q : 0 ≤ 1 - q := by linarith
    by_cases ha1 : S.a i = 1
    · have hb0 : S.b i = 0 := by omega
      have hfac : ((S.a i : ℝ) - S.b i) * (q ^ S.b i - q ^ S.a i) = 1 - q := by
        simp [ha1, hb0]
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ h1q
      have hsum_er : ∑ j ∈ Finset.univ.erase i, S.a j = m - 1 := by
        have h := S.sum_a
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ha1] at h
        omega
      rw [← hsum_er, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun j _ => pow_nonneg hq0.le _)
        (fun j _ => pi_ge_pow_left hq0 hq1 (S.a j) (S.b j))
    · have ha0 : S.a i = 0 := by omega
      have hb1 : S.b i = 1 := by omega
      have hfac : ((S.a i : ℝ) - S.b i) * (q ^ S.b i - q ^ S.a i) = 1 - q := by
        simp [ha0, hb1]
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ h1q
      have hsum_er : ∑ j ∈ Finset.univ.erase i, S.b j = m - 1 := by
        have h := S.sum_b
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hb1] at h
        omega
      rw [← hsum_er, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun j _ => pow_nonneg hq0.le _)
        (fun j _ => pi_ge_pow_right hq0 hq1 (S.a j) (S.b j))

/-- Elementary improper exponential integral `∫_{0}^{∞} exp(-c t) dt = 1 / c` for `c > 0`. -/
lemma integral_exp_neg_mul_Ioi_zero {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ), Real.exp (-c * t) = 1 / c := by
  rw [integral_exp_mul_Ioi (by linarith : -c < 0) 0]
  simp [div_neg, neg_div]

/-- **Theorem 3 Improper Integral & Imbalance Bound Identity**:
for all `n ≥ 2`, `∫_0^∞ (1 - e^{-t}) e^{-(2n-2)t} dt = 1 / (2(n-1)(2n-1))` and
`4 - 2/n - 2 n (n - 1) ∫_0^∞ (1 - e^{-t}) e^{-(2n-2)t} dt = 4 - 2/n - n/(2n-1)`
(which equals `7/3` at `n = 2`). -/
theorem theorem3_integral_and_bound (n : ℕ) (hn : 2 ≤ n) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-t)) * Real.exp (-(2 * (n : ℝ) - 2) * t)) =
      1 / (2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1)) ∧
    4 - 2 / (n : ℝ) -
      2 * (n : ℝ) * ((n : ℝ) - 1) *
        (∫ t : ℝ in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-t)) * Real.exp (-(2 * (n : ℝ) - 2) * t)) =
      4 - 2 / (n : ℝ) - (n : ℝ) / (2 * (n : ℝ) - 1) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc1 : (0 : ℝ) < 2 * (n : ℝ) - 2 := by linarith
  have hc2 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hfun : (fun t : ℝ => (1 - Real.exp (-t)) * Real.exp (-(2 * (n : ℝ) - 2) * t)) =
      (fun t : ℝ => Real.exp (-(2 * (n : ℝ) - 2) * t) - Real.exp (-(2 * (n : ℝ) - 1) * t)) := by
    funext t
    rw [sub_mul, one_mul, ← Real.exp_add]
    congr 2; ring
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-(2 * (n : ℝ) - 2) * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint2 : IntegrableOn (fun t : ℝ => Real.exp (-(2 * (n : ℝ) - 1) * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hI : (∫ t : ℝ in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-t)) * Real.exp (-(2 * (n : ℝ) - 2) * t)) =
      1 / (2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1)) := by
    rw [hfun, MeasureTheory.integral_sub hint1 hint2,
      integral_exp_neg_mul_Ioi_zero hc1, integral_exp_neg_mul_Ioi_zero hc2]
    field_simp [hc1.ne', hc2.ne', (by linarith : (n : ℝ) - 1 ≠ 0)]
    ring
  refine ⟨hI, ?_⟩
  rw [hI]
  field_simp [(by linarith : (n : ℝ) ≠ 0), (by linarith : (n : ℝ) - 1 ≠ 0), hc2.ne']

theorem theorem3_bound_n2 :
    (4 : ℝ) - 2 / (2 : ℝ) - (2 : ℝ) / (2 * (2 : ℝ) - 1) = 7 / 3 := by
  norm_num

/-! ## Section 5: Theorem 4 (Steps 1–3) — `Q` Reduction, All-`n` Adjacent p-NC, Exact `n = 2`, and Lemma 1 -/

/-- Inverse component size sum `∑ i, 1 / s_i`. -/
noncomputable def invSizeSum {n : ℕ} (S : BipState n n) : ℝ :=
  ∑ i : Fin S.k, (1 : ℝ) / (s S i : ℝ)

/-- One-step expected forward increment `E[Δ(-∑ 1/s_r) | S] = E[Δ↓(∑ 1/s_r) | S]`. -/
noncomputable def expectedDeltaNegInvSize {n : ℕ} (S : BipState n n) : ℝ :=
  expectedDecrement invSizeSum S

lemma two_mul_sum_pairs_d {n : ℕ} (S : BipState n n) :
    2 * ∑ p ∈ pairs S.k, d S p.1 * d S p.2 = -W S := by
  have h := two_mul_sum_pairs (fun i j => d S i * d S j) (fun i j => mul_comm _ _)
  have hsum : ∑ i : Fin S.k, ∑ j : Fin S.k, d S i * d S j = 0 := by
    simp_rw [← Finset.mul_sum, sum_d_eq_zero, mul_zero, Finset.sum_const_zero]
  have hdiag : ∑ i : Fin S.k, d S i * d S i = W S := by
    unfold W; refine Finset.sum_congr rfl (fun i _ => by ring)
  linarith

lemma two_mul_sum_pairs_d_inv {n : ℕ} (S : BipState n n) :
    2 * ∑ p ∈ pairs S.k, d S p.1 * d S p.2 * (1 / (s S p.1 : ℝ) + 1 / (s S p.2 : ℝ)) =
      -2 * Sds S := by
  have hsym : ∀ i j : Fin S.k,
      d S i * d S j * (1 / (s S i : ℝ) + 1 / (s S j : ℝ)) =
      d S j * d S i * (1 / (s S j : ℝ) + 1 / (s S i : ℝ)) := fun i j => by ring
  have h := two_mul_sum_pairs (fun i j => d S i * d S j * (1 / (s S i : ℝ) + 1 / (s S j : ℝ))) hsym
  have hsum : ∑ i : Fin S.k, ∑ j : Fin S.k,
      d S i * d S j * (1 / (s S i : ℝ) + 1 / (s S j : ℝ)) = 0 := by
    have h1 : ∀ i j : Fin S.k,
        d S i * d S j * (1 / (s S i : ℝ) + 1 / (s S j : ℝ)) =
        (d S i / (s S i : ℝ)) * d S j + d S i * (d S j / (s S j : ℝ)) := fun i j => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_d_eq_zero, mul_zero,
      Finset.sum_const_zero, zero_add, ← Finset.sum_mul, sum_d_eq_zero, zero_mul]
  have hdiag : ∑ i : Fin S.k,
      d S i * d S i * (1 / (s S i : ℝ) + 1 / (s S i : ℝ)) = 2 * Sds S := by
    unfold Sds
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  linarith

/-- Pair-sum form of `Z(S) * expectedDeltaPhi S` (Equation before (6)). -/
lemma Z_mul_expectedDeltaPhi_eq_pair_sum {m n : ℕ} (S : BipState m n) (hZ : 0 < Z S) :
    Z S * expectedDeltaPhi S =
      ∑ p ∈ pairs S.k, (4 * (s S p.1 : ℝ) * (s S p.2 : ℝ) - 2 * ((s S p.1 : ℝ) + (s S p.2 : ℝ))) := by
  unfold expectedDeltaPhi expectedDeltaPhiL expectedDeltaPhiR
  have hL : Z S * ((2 / Z S) * ∑ i : Fin S.k, ((n : ℝ) - S.b i) * ((S.a i : ℝ) + S.b i - 1) +
      (2 / Z S) * ∑ i : Fin S.k, ((m : ℝ) - S.a i) * ((S.a i : ℝ) + S.b i - 1)) =
      2 * ∑ i : Fin S.k, (((m : ℝ) + n) - (s S i : ℝ)) * ((s S i : ℝ) - 1) := by
    have hsum : (∑ i : Fin S.k, ((n : ℝ) - S.b i) * ((S.a i : ℝ) + S.b i - 1)) +
        (∑ i : Fin S.k, ((m : ℝ) - S.a i) * ((S.a i : ℝ) + S.b i - 1)) =
        ∑ i : Fin S.k, (((m : ℝ) + n) - (s S i : ℝ)) * ((s S i : ℝ) - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by simp only [s, Nat.cast_add]; ring)
    field_simp [hZ.ne']
    linarith
  rw [hL]
  have hpair := two_mul_sum_pairs
    (fun i j => 4 * (s S i : ℝ) * (s S j : ℝ) - 2 * ((s S i : ℝ) + (s S j : ℝ)))
    (fun i j => by ring)
  have hdouble : ∑ i : Fin S.k, ∑ j : Fin S.k,
      (4 * (s S i : ℝ) * (s S j : ℝ) - 2 * ((s S i : ℝ) + (s S j : ℝ))) =
      4 * ((m : ℝ) + n) ^ 2 - 4 * (S.k : ℝ) * ((m : ℝ) + n) := by
    have hsplit : ∀ i : Fin S.k,
        ∑ j : Fin S.k, (4 * (s S i : ℝ) * (s S j : ℝ) - 2 * ((s S i : ℝ) + (s S j : ℝ))) =
        (4 * ((m : ℝ) + n) - 2 * (S.k : ℝ)) * (s S i : ℝ) - 2 * ((m : ℝ) + n) := by
      intro i
      have hterm : ∀ j : Fin S.k,
          4 * (s S i : ℝ) * (s S j : ℝ) - 2 * ((s S i : ℝ) + (s S j : ℝ)) =
          (4 * (s S i : ℝ) - 2) * (s S j : ℝ) - 2 * (s S i : ℝ) := fun j => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_s_real, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_s_real,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hdiag : ∑ i : Fin S.k,
      (4 * (s S i : ℝ) * (s S i : ℝ) - 2 * ((s S i : ℝ) + (s S i : ℝ))) =
      4 * (∑ i : Fin S.k, (s S i : ℝ) ^ 2) - 4 * ((m : ℝ) + n) := by
    have hterm : ∀ i : Fin S.k,
        4 * (s S i : ℝ) * (s S i : ℝ) - 2 * ((s S i : ℝ) + (s S i : ℝ)) =
        4 * (s S i : ℝ) ^ 2 - 4 * (s S i : ℝ) := fun i => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_s_real]
  have hrhs : 2 * ∑ i : Fin S.k, (((m : ℝ) + n) - (s S i : ℝ)) * ((s S i : ℝ) - 1) =
      2 * ((m : ℝ) + n) ^ 2 - 2 * (S.k : ℝ) * ((m : ℝ) + n) -
      2 * (∑ i : Fin S.k, (s S i : ℝ) ^ 2) + 2 * ((m : ℝ) + n) := by
    have hterm : ∀ i : Fin S.k,
        (((m : ℝ) + n) - (s S i : ℝ)) * ((s S i : ℝ) - 1) =
        (((m : ℝ) + n) + 1) * (s S i : ℝ) - (s S i : ℝ) ^ 2 - ((m : ℝ) + n) := fun i => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_s_real, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- Step 1 one-step exact identity: `E[ΔΦ | S] = 8 - 4 E[Δ(-∑ 1/s_r) | S] - Q(S)`. -/
theorem step1_one_step {n : ℕ} (S : BipState n n) (hZ : 0 < Z S) :
    expectedDeltaPhi S = 8 - 4 * expectedDeltaNegInvSize S - Q S := by
  have hdec : Z S * expectedDeltaNegInvSize S =
      ∑ p ∈ pairs S.k, w S p.1 p.2 *
        (1 / (s S p.1 : ℝ) + 1 / (s S p.2 : ℝ) - 1 / ((s S p.1 : ℝ) + (s S p.2 : ℝ))) := by
    unfold expectedDeltaNegInvSize invSizeSum
    have h := Z_mul_expectedDecrement_sum S (fun a b => (1 : ℝ) / ((a + b : ℕ) : ℝ)) hZ
    rw [show (fun T : BipState n n => ∑ i : Fin T.k, (1 : ℝ) / (s T i : ℝ)) =
        (fun T : BipState n n => ∑ i : Fin T.k, (1 : ℝ) / ((T.a i + T.b i : ℕ) : ℝ)) from rfl, h]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [s, Nat.cast_add]; ring
  have hQJ : Z S * QJ S = 4 * ∑ p ∈ pairs S.k, w S p.1 p.2 / ((s S p.1 : ℝ) + (s S p.2 : ℝ)) := by
    unfold QJ; field_simp [hZ.ne']
  have hQimb : Z S * Qimb S = 2 * W S - 2 * Sds S := by
    unfold Qimb; field_simp [hZ.ne']
  have hdiff : Z S * expectedDeltaPhi S -
      (8 * Z S - 4 * (Z S * expectedDeltaNegInvSize S) - Z S * QJ S) =
      ∑ p ∈ pairs S.k, 2 * d S p.1 * d S p.2 * (2 - 1 / (s S p.1 : ℝ) - 1 / (s S p.2 : ℝ)) := by
    rw [Z_mul_expectedDeltaPhi_eq_pair_sum S hZ, hdec, hQJ]
    have h8Z : 8 * Z S = ∑ p ∈ pairs S.k, 8 * w S p.1 p.2 := by
      unfold Z; rw [Finset.mul_sum]
    rw [h8Z, Finset.mul_sum, Finset.mul_sum]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hs1 : (s S p.1 : ℝ) ≠ 0 := (s_pos_real S p.1).ne'
    have hs2 : (s S p.2 : ℝ) ≠ 0 := (s_pos_real S p.2).ne'
    have hs12 : (s S p.1 : ℝ) + (s S p.2 : ℝ) ≠ 0 := by
      linarith [s_pos_real S p.1, s_pos_real S p.2]
    have hw2 := two_mul_w_eq S p.1 p.2
    have hw1 : w S p.1 p.2 = ((s S p.1 : ℝ) * (s S p.2 : ℝ) - d S p.1 * d S p.2) / 2 := by
      linarith [hw2]
    rw [hw1]
    field_simp [hs1, hs2, hs12]
    ring
  have hdsum : ∑ p ∈ pairs S.k,
      2 * d S p.1 * d S p.2 * (2 - 1 / (s S p.1 : ℝ) - 1 / (s S p.2 : ℝ)) =
      -(2 * W S - 2 * Sds S) := by
    have hsplit : ∑ p ∈ pairs S.k,
        2 * d S p.1 * d S p.2 * (2 - 1 / (s S p.1 : ℝ) - 1 / (s S p.2 : ℝ)) =
        2 * (2 * ∑ p ∈ pairs S.k, d S p.1 * d S p.2) -
        (2 * ∑ p ∈ pairs S.k, d S p.1 * d S p.2 * (1 / (s S p.1 : ℝ) + 1 / (s S p.2 : ℝ))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => by ring)
    rw [hsplit, two_mul_sum_pairs_d S, two_mul_sum_pairs_d_inv S]
    ring
  have hmul : Z S * expectedDeltaPhi S =
      Z S * (8 - 4 * expectedDeltaNegInvSize S - Q S) := by
    unfold Q
    rw [mul_sub, mul_sub, mul_add, hQimb]
    linarith
  exact mul_left_cancel₀ hZ.ne' hmul

/-- Equation (6): exact telescoping `E[Φ] = 8 n - 8 + 2 / n - E[Q_tot]` for all `n ≥ 1`. -/
theorem step1_expectedPhi_eq_Q (n : ℕ) (hn : 1 ≤ n) :
    let S0 := initState n n hn hn
    expectedPhi S0 = 8 * (n : ℝ) - 8 + 2 / (n : ℝ) - expectedQ S0 := by
  intro S0
  have h1 : expectedPhi S0 =
      coalescentExpect (fun T => 8 - 4 * expectedDeltaNegInvSize T - Q T) S0 :=
    coalescentExpect_congr (fun T hT => step1_one_step T (Z_pos hn hn T hT)) S0
  rw [coalescentExpect_sub, coalescentExpect_sub, coalescentExpect_const hn hn,
    coalescentExpect_const_mul] at h1
  have htel : coalescentExpect expectedDeltaNegInvSize S0 =
      invSizeSum S0 - 1 / (2 * (n : ℝ)) := by
    refine coalescentExpect_telescope hn hn invSizeSum (1 / (2 * (n : ℝ))) ?_ S0
    intro T hk1
    unfold invSizeSum
    have hi0 : Fin T.k := ⟨0, by omega⟩
    have huniv : (Finset.univ : Finset (Fin T.k)) = {hi0} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by omega)
    rw [huniv, Finset.sum_singleton]
    have hmn := eq_mn_of_k_eq_one T hk1 hi0
    simp only [s, hmn.1, hmn.2, Nat.cast_add]; ring
  have hinv0 : invSizeSum S0 = 2 * (n : ℝ) := by
    unfold invSizeSum
    have hterm : ∀ i : Fin S0.k, (1 : ℝ) / (s S0 i : ℝ) = 1 := by
      intro i
      have hs1 : s S0 i = 1 := by simp only [S0, initState, s, BipState.a_mk, BipState.b_mk]; split_ifs <;> omega
      simp [hs1]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp only [S0, initState, BipState.k_mk, Nat.cast_add]; ring
  have hk0 : (S0.k : ℝ) = 2 * (n : ℝ) := by simp only [S0, initState, BipState.k_mk, Nat.cast_add]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [htel, hinv0, hk0] at h1
  unfold expectedQ
  field_simp [hn_pos.ne'] at h1 ⊢
  linarith

/-- Exact algebraic equivalences (5), (7a), and (7b) for all `n ≥ 2`. -/
theorem step1_equivalences (n : ℕ) (hn : 2 ≤ n) :
    let hn1 : 1 ≤ n := by omega
    let S0 := initState n n hn1 hn1
    (pAdj n < (p0 n n) ^ 2 ↔
      expectedPhi S0 < 2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2) ∧
    (pDisj n < (p0 n n) ^ 2 ↔
      expectedPhi S0 > (2 * (n : ℝ) - 1) * ((n : ℝ) - 1) * (3 * (n : ℝ) - 1) / (n : ℝ) ^ 2) ∧
    (pAdj n < (p0 n n) ^ 2 ↔
      expectedQ S0 > 8 - 8 / (n : ℝ) + 2 / (n : ℝ) ^ 2) ∧
    (pDisj n < (p0 n n) ^ 2 ↔
      expectedQ S0 < 2 * (n : ℝ) + 3 - 4 / (n : ℝ) + 1 / (n : ℝ) ^ 2) ∧
    (pDisj n < (p0 n n) ^ 2 ↔
      coalescentExpect (fun T => Q T - (T.k : ℝ) / (n : ℝ)) S0 <
        2 - 3 / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
  intro hn1 S0
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hp0_eq : p0 n n = (2 * (n : ℝ) - 1) / (n : ℝ) ^ 2 := by
    unfold p0; field_simp [hn_pos.ne']; ring
  have hpAdj_eq : pAdj n = expectedPhi S0 / (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
    simp [pAdj, hn1, S0]
  have hpDisj_eq : pDisj n =
      ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) - expectedPhi S0) /
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by
    simp [pDisj, hn1, S0]
  have hphi_Q := step1_expectedPhi_eq_Q n hn1
  dsimp only at hphi_Q
  have h5a : pAdj n < (p0 n n) ^ 2 ↔
      expectedPhi S0 < 2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [hpAdj_eq, hp0_eq]
    have hd : 0 < 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by positivity
    rw [div_lt_iff₀ hd]
    constructor <;> intro h
    · have h1 : ((2 * (n : ℝ) - 1) / (n : ℝ) ^ 2) ^ 2 * (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) =
          2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']
      linarith
    · have h1 : ((2 * (n : ℝ) - 1) / (n : ℝ) ^ 2) ^ 2 * (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) =
          2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']
      linarith
  have h5b : pDisj n < (p0 n n) ^ 2 ↔
      expectedPhi S0 > (2 * (n : ℝ) - 1) * ((n : ℝ) - 1) * (3 * (n : ℝ) - 1) / (n : ℝ) ^ 2 := by
    rw [hpDisj_eq, hp0_eq]
    have hd : 0 < (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by positivity
    rw [div_lt_iff₀ hd]
    have h1 : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) -
        ((2 * (n : ℝ) - 1) / (n : ℝ) ^ 2) ^ 2 * ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) =
        (2 * (n : ℝ) - 1) * ((n : ℝ) - 1) * (3 * (n : ℝ) - 1) / (n : ℝ) ^ 2 := by
      field_simp [hn_pos.ne']; ring
    constructor <;> intro h <;> linarith
  have h7a : pAdj n < (p0 n n) ^ 2 ↔
      expectedQ S0 > 8 - 8 / (n : ℝ) + 2 / (n : ℝ) ^ 2 := by
    rw [h5a, hphi_Q]
    have halg : 8 * (n : ℝ) - 8 + 2 / (n : ℝ) -
        2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2 =
        8 - 8 / (n : ℝ) + 2 / (n : ℝ) ^ 2 := by
      field_simp [hn_pos.ne']; ring
    constructor <;> intro h <;> linarith
  have h7b1 : pDisj n < (p0 n n) ^ 2 ↔
      expectedQ S0 < 2 * (n : ℝ) + 3 - 4 / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
    rw [h5b, hphi_Q]
    have halg : 8 * (n : ℝ) - 8 + 2 / (n : ℝ) -
        (2 * (n : ℝ) - 1) * ((n : ℝ) - 1) * (3 * (n : ℝ) - 1) / (n : ℝ) ^ 2 =
        2 * (n : ℝ) + 3 - 4 / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
      field_simp [hn_pos.ne']; ring
    constructor <;> intro h <;> linarith
  have hsumk : coalescentExpect (fun T : BipState n n => (T.k : ℝ) / (n : ℝ)) S0 =
      2 * (n : ℝ) + 1 - 1 / (n : ℝ) := by
    rw [coalescentExpect_of_k hn1 hn1 (fun k => (k : ℝ) / (n : ℝ)) S0]
    have hk0 : S0.k = 2 * n := by simp [S0, initState]; omega
    rw [hk0, ← Finset.sum_div]
    have hnat : 2 * ∑ j ∈ Finset.Icc 2 (2 * n), j = (2 * n) * (2 * n + 1) - 2 := by
      have h1 : Finset.Icc 1 (2 * n) = insert 1 (Finset.Icc 2 (2 * n)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : 1 ∉ Finset.Icc 2 (2 * n) := by simp
      have h3 : ∑ j ∈ Finset.Icc 1 (2 * n), j = ∑ j ∈ Finset.range (2 * n + 1), j := by
        have hrange : Finset.range (2 * n + 1) = insert 0 (Finset.Icc 1 (2 * n)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp), zero_add]
      have h4 := Finset.sum_range_id_mul_two (2 * n + 1)
      have h5 : ∑ j ∈ Finset.Icc 1 (2 * n), j = 1 + ∑ j ∈ Finset.Icc 2 (2 * n), j := by
        rw [h1, Finset.sum_insert h2]
      rw [h3] at h5
      have h6 : (2 * n + 1) * (2 * n + 1 - 1) = (2 * n) * (2 * n + 1) := by
        have : 2 * n + 1 - 1 = 2 * n := by omega
        rw [this, mul_comm]
      rw [h6] at h4
      omega
    have hreal : (2 : ℝ) * ∑ j ∈ Finset.Icc 2 (2 * n), (j : ℝ) =
        (2 * (n : ℝ)) * (2 * (n : ℝ) + 1) - 2 := by
      have hge : 2 ≤ (2 * n) * (2 * n + 1) := by nlinarith
      have hcast : ((2 * ∑ j ∈ Finset.Icc 2 (2 * n), j : ℕ) : ℝ) =
          (((2 * n) * (2 * n + 1) - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hge] at hcast
      push_cast at hcast
      linarith
    field_simp [hn_pos.ne']
    linarith
  have h7b2 : pDisj n < (p0 n n) ^ 2 ↔
      coalescentExpect (fun T => Q T - (T.k : ℝ) / (n : ℝ)) S0 <
        2 - 3 / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
    rw [h7b1, coalescentExpect_sub, hsumk]
    change coalescentExpect Q S0 < _ ↔ _
    have hrew : (2 * (n : ℝ) + 3 - 4 / (n : ℝ) + 1 / (n : ℝ) ^ 2) -
        (2 * (n : ℝ) + 1 - 1 / (n : ℝ)) = 2 - 3 / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by ring
    constructor <;> intro h <;> linarith
  exact ⟨h5a, h5b, h7a, h7b1, h7b2⟩

/-! ### Exact `n = 2` Coalescent Evaluation (`E[Φ] = 4`, `E[Imb^{bal}] = 7/3`) -/

lemma coalescentExpect_of_k_eq_two {m n : ℕ} (r : BipState m n → ℝ) (S : BipState m n)
    (hk : S.k = 2) : coalescentExpect r S = r S := by
  rw [coalescentExpect_step _ S (by omega)]
  have hstep : stepExpect (coalescentExpect r) S = 0 := by
    unfold stepExpect
    have hsum : ∑ p ∈ (pairs S.k).attach,
        (if hw : 0 < wNat S p.1.1 p.1.2 then
          w S p.1.1 p.1.2 * coalescentExpect r (mergeState S p.1.1 p.1.2 (mem_pairs.mp p.2) hw)
        else 0) = 0 := by
      refine Finset.sum_eq_zero (fun p _ => ?_)
      split_ifs with hw
      · rw [coalescentExpect_of_k_eq_one _ _ (by simp [mergeState, hk]), mul_zero]
      · rfl
    rw [hsum, mul_zero]
  rw [hstep, add_zero]

lemma bipState_2_2_k2_eval (S : BipState 2 2) (hk : S.k = 2) :
    ((∀ i : Fin S.k, S.a i = 1 ∧ S.b i = 1) →
      expectedPhi S = 4 ∧ expectedBalImb S = 0) ∧
    ((∃ i : Fin S.k, S.a i + S.b i = 3) →
      expectedPhi S = 2 ∧ expectedBalImb S = 1) := by
  let i0 : Fin S.k := ⟨0, by omega⟩
  let i1 : Fin S.k := ⟨1, by omega⟩
  have hfin2 : ∀ f : Fin S.k → ℝ, ∑ i : Fin S.k, f i = f i0 + f i1 := by
    intro f
    have hu : (Finset.univ : Finset (Fin S.k)) = {i0, i1} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hne : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    rw [hu, Finset.sum_pair hne]
  have hfin2N : ∀ f : Fin S.k → ℕ, ∑ i : Fin S.k, f i = f i0 + f i1 := by
    intro f
    have hu : (Finset.univ : Finset (Fin S.k)) = {i0, i1} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hne : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    rw [hu, Finset.sum_pair hne]
  have ha_sum := S.sum_a; rw [hfin2N] at ha_sum
  have hb_sum := S.sum_b; rw [hfin2N] at hb_sum
  have hp0 := S.pos_size i0; have hp1 := S.pos_size i1
  have hv0 := S.bip_valid i0; have hv1 := S.bip_valid i1
  constructor
  · intro hall
    have h0 := hall i0; have h1 := hall i1
    have hZ : Z S = 2 := by rw [Z_eq, hfin2]; simp [h0.1, h0.2, h1.1, h1.2]; norm_num
    constructor
    · unfold expectedPhi
      rw [coalescentExpect_of_k_eq_two _ S hk]
      unfold expectedDeltaPhi expectedDeltaPhiL expectedDeltaPhiR
      rw [hZ, hfin2, hfin2]
      simp [h0.1, h0.2, h1.1, h1.2]; norm_num
    · unfold expectedBalImb
      rw [coalescentExpect_of_k_eq_two _ S hk]
      unfold W d
      rw [hZ, hfin2]
      simp [h0.1, h0.2, h1.1, h1.2]
  · rintro ⟨j, hj⟩
    have hj01 : j = i0 ∨ j = i1 := by
      have : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hcases :
        (S.a i0 = 2 ∧ S.b i0 = 1 ∧ S.a i1 = 0 ∧ S.b i1 = 1) ∨
        (S.a i0 = 1 ∧ S.b i0 = 2 ∧ S.a i1 = 1 ∧ S.b i1 = 0) ∨
        (S.a i0 = 0 ∧ S.b i0 = 1 ∧ S.a i1 = 2 ∧ S.b i1 = 1) ∨
        (S.a i0 = 1 ∧ S.b i0 = 0 ∧ S.a i1 = 1 ∧ S.b i1 = 2) := by
      rcases hj01 with rfl | rfl <;> omega
    rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    · have hZ : Z S = 2 := by rw [Z_eq, hfin2]; simp [h1, h2, h3, h4]; norm_num
      constructor
      · unfold expectedPhi
        rw [coalescentExpect_of_k_eq_two _ S hk]
        unfold expectedDeltaPhi expectedDeltaPhiL expectedDeltaPhiR
        rw [hZ, hfin2, hfin2]
        simp [h1, h2, h3, h4]; norm_num
      · unfold expectedBalImb
        rw [coalescentExpect_of_k_eq_two _ S hk]
        unfold W d
        rw [hZ, hfin2]
        simp [h1, h2, h3, h4]; norm_num

private def canon3State : BipState 2 2 :=
  ⟨3, fun i => if i.1 = 0 then 1 else if i.1 = 1 then 1 else 0,
   ⟨fun i => if i.1 = 0 then 1 else if i.1 = 1 then 0 else 1,
    by omega,
    by decide,
    by decide,
    fun i => by have := i.2; dsimp only; split_ifs <;> omega,
    fun i h => by have := i.2; dsimp only at h ⊢; split_ifs at h ⊢ <;> omega⟩⟩

private lemma canon3State_eval :
    expectedPhi canon3State = 4 ∧ expectedBalImb canon3State = 4 / 3 := by
  let i0 : Fin canon3State.k := ⟨0, by decide⟩
  let i1 : Fin canon3State.k := ⟨1, by decide⟩
  let i2 : Fin canon3State.k := ⟨2, by decide⟩
  have hlt01 : i0 < i1 := by decide
  have hlt02 : i0 < i2 := by decide
  have hlt12 : i1 < i2 := by decide
  have hfin3 : ∀ {M : Type} [AddCommMonoid M] (f : Fin canon3State.k → M),
      ∑ i : Fin canon3State.k, f i = f i0 + f i1 + f i2 :=
    fun f => Fin.sum_univ_three f
  have hpairs : pairs canon3State.k = {(i0, i1), (i0, i2), (i1, i2)} := by decide
  have hZ : Z canon3State = 3 := by
    rw [Z_eq, hfin3]; simp [canon3State, i0, i1, i2]; norm_num
  have hdPhi : expectedDeltaPhi canon3State = 4 / 3 := by
    unfold expectedDeltaPhi expectedDeltaPhiL expectedDeltaPhiR
    rw [hZ, hfin3, hfin3]; simp [canon3State, i0, i1, i2]; norm_num
  have hW : W canon3State / Z canon3State = 2 / 3 := by
    unfold W d; rw [hZ, hfin3]; simp [canon3State, i0, i1, i2]; norm_num
  have hw01 : wNat canon3State i0 i1 = 1 := by decide
  have hw02 : wNat canon3State i0 i2 = 1 := by decide
  have hw12 : wNat canon3State i1 i2 = 1 := by decide
  have hpos01 : 0 < wNat canon3State i0 i1 := by omega
  have hpos02 : 0 < wNat canon3State i0 i2 := by omega
  have hpos12 : 0 < wNat canon3State i1 i2 := by omega
  have m01 : expectedPhi (mergeState canon3State i0 i1 hlt01 hpos01) = 2 ∧
      expectedBalImb (mergeState canon3State i0 i1 hlt01 hpos01) = 1 :=
    (bipState_2_2_k2_eval _ rfl).2 ⟨⟨0, show 0 < 2 by omega⟩, rfl⟩
  have m02 : expectedPhi (mergeState canon3State i0 i2 hlt02 hpos02) = 2 ∧
      expectedBalImb (mergeState canon3State i0 i2 hlt02 hpos02) = 1 :=
    (bipState_2_2_k2_eval _ rfl).2 ⟨⟨0, show 0 < 2 by omega⟩, rfl⟩
  have m12 : expectedPhi (mergeState canon3State i1 i2 hlt12 hpos12) = 4 ∧
      expectedBalImb (mergeState canon3State i1 i2 hlt12 hpos12) = 0 := by
    refine (bipState_2_2_k2_eval _ rfl).1 (fun r => ?_)
    have hr2 : r.1 < 2 := r.2
    have hr : r = ⟨0, show 0 < 2 by omega⟩ ∨ r = ⟨1, show 1 < 2 by omega⟩ := by
      by_cases h0 : r.1 = 0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (show r.1 = 1 by omega))
    rcases hr with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hsum_attach : ∀ (f : {p // p ∈ pairs canon3State.k} → ℝ),
      ∑ p ∈ (pairs canon3State.k).attach, f p =
      f ⟨(i0, i1), mem_pairs.mpr hlt01⟩ +
      f ⟨(i0, i2), mem_pairs.mpr hlt02⟩ +
      f ⟨(i1, i2), mem_pairs.mpr hlt12⟩ := by
    intro f
    let a0 : {p // p ∈ pairs canon3State.k} := ⟨(i0, i1), mem_pairs.mpr hlt01⟩
    let a1 : {p // p ∈ pairs canon3State.k} := ⟨(i0, i2), mem_pairs.mpr hlt02⟩
    let a2 : {p // p ∈ pairs canon3State.k} := ⟨(i1, i2), mem_pairs.mpr hlt12⟩
    have hu : (pairs canon3State.k).attach = {a0, a1, a2} := by
      ext ⟨p, hp⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff, a0, a1, a2]
      rw [hpairs] at hp; simpa using hp
    have h1 : a0 ≠ a1 := fun h => by
      have := congrArg (fun x => x.1.2.1) h; dsimp [a0, a1, i1, i2] at this; omega
    have h2 : a0 ≠ a2 := fun h => by
      have := congrArg (fun x => x.1.1.1) h; dsimp [a0, a2, i0, i1] at this; omega
    have h3 : a1 ≠ a2 := fun h => by
      have := congrArg (fun x => x.1.1.1) h; dsimp [a1, a2, i0, i1] at this; omega
    rw [hu, Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3, add_assoc]
  unfold expectedPhi expectedBalImb at m01 m02 m12 ⊢
  rw [coalescentExpect_step _ canon3State (by decide),
    coalescentExpect_step _ canon3State (by decide), hdPhi, hW]
  unfold stepExpect
  rw [hZ, hsum_attach, hsum_attach]
  simp only [hpos01, hpos02, hpos12, ↓reduceDIte]
  simp only [w, hw01, hw02, hw12, Nat.cast_one, one_mul, m01.1, m02.1, m12.1, m01.2, m02.2, m12.2]
  constructor <;> norm_num

lemma bipState_2_2_k3_eval (S : BipState 2 2) (hk : S.k = 3) :
    expectedPhi S = 4 ∧ expectedBalImb S = 4 / 3 := by
  let i0 : Fin S.k := ⟨0, by omega⟩
  let i1 : Fin S.k := ⟨1, by omega⟩
  let i2 : Fin S.k := ⟨2, by omega⟩
  have hne01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hne02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have hne12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have hfin3 : ∀ (f : Fin S.k → ℕ), ∑ i : Fin S.k, f i = f i0 + f i1 + f i2 := by
    intro f
    have hu : (Finset.univ : Finset (Fin S.k)) = {i0, i1, i2} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rw [hu, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12, add_assoc]
  have ha_sum := S.sum_a; rw [hfin3 S.a] at ha_sum
  have hb_sum := S.sum_b; rw [hfin3 S.b] at hb_sum
  have hp0 := S.pos_size i0; have hp1 := S.pos_size i1; have hp2 := S.pos_size i2
  have hv0 := S.bip_valid i0; have hv1 := S.bip_valid i1; have hv2 := S.bip_valid i2
  have hex : ∃ (x0 x1 x2 : Fin S.k), x0 ≠ x1 ∧ x0 ≠ x2 ∧ x1 ≠ x2 ∧
      S.a x0 = 1 ∧ S.b x0 = 1 ∧ S.a x1 = 1 ∧ S.b x1 = 0 ∧ S.a x2 = 0 ∧ S.b x2 = 1 := by
    by_cases h0 : 2 ≤ S.a i0 + S.b i0
    · have := hv0 h0
      by_cases ha1 : S.a i1 = 1
      · exact ⟨i0, i1, i2, hne01, hne02, hne12, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨i0, i2, i1, hne02, hne01, hne12.symm, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases h1 : 2 ≤ S.a i1 + S.b i1
      · have := hv1 h1
        by_cases ha0 : S.a i0 = 1
        · exact ⟨i1, i0, i2, hne01.symm, hne12, hne02, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨i1, i2, i0, hne12, hne01.symm, hne02.symm, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have h2 : 2 ≤ S.a i2 + S.b i2 := by omega
        have := hv2 h2
        by_cases ha0 : S.a i0 = 1
        · exact ⟨i2, i0, i1, hne02.symm, hne12.symm, hne01, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨i2, i1, i0, hne12.symm, hne02.symm, hne01.symm, by omega, by omega, by omega, by omega, by omega, by omega⟩
  rcases hex with ⟨x0, x1, x2, h01, h02, h12, ha0, hb0, ha1, hb1, ha2, hb2⟩
  have hmem3 : ∀ j : Fin S.k, j = x0 ∨ j = x1 ∨ j = x2 := by
    intro j
    have hu : ({x0, x1, x2} : Finset (Fin S.k)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12,
        Fintype.card_fin, hk]
    have hmem : j ∈ ({x0, x1, x2} : Finset (Fin S.k)) := by rw [hu]; exact Finset.mem_univ j
    simpa using hmem
  let g : Fin canon3State.k → Fin S.k := fun r => if r.1 = 0 then x0 else if r.1 = 1 then x1 else x2
  let f : Fin S.k → Fin canon3State.k := fun j =>
    if j = x0 then ⟨0, by decide⟩ else if j = x1 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  have heq : StateEquiv S canon3State := by
    refine ⟨⟨f, g, ?_, ?_⟩, ?_, ?_⟩
    · intro j
      rcases hmem3 j with rfl | rfl | rfl
      · simp [f, g]
      · simp [f, g, h01.symm]
      · simp [f, g, h02.symm, h12.symm]
    · intro r
      have hr3 : r.1 < 3 := r.2
      have hr : r = ⟨0, by decide⟩ ∨ r = ⟨1, by decide⟩ ∨ r = ⟨2, by decide⟩ := by
        by_cases h0 : r.1 = 0
        · exact Or.inl (Fin.ext h0)
        · by_cases h1 : r.1 = 1
          · exact Or.inr (Or.inl (Fin.ext h1))
          · exact Or.inr (Or.inr (Fin.ext (show r.1 = 2 by omega)))
      rcases hr with rfl | rfl | rfl
      · simp [f, g]
      · simp [f, g, h01.symm]
      · simp [f, g, h02.symm, h12.symm]
    · intro j
      change canon3State.a (f j) = S.a j
      rcases hmem3 j with rfl | rfl | rfl
      · simp [f, canon3State, ha0]
      · simp [f, canon3State, h01.symm, ha1]
      · simp [f, canon3State, h02.symm, h12.symm, ha2]
    · intro j
      change canon3State.b (f j) = S.b j
      rcases hmem3 j with rfl | rfl | rfl
      · simp [f, canon3State, hb0]
      · simp [f, canon3State, h01.symm, hb1]
      · simp [f, canon3State, h02.symm, h12.symm, hb2]
  have hinvPhi : ∀ T₁ T₂ : BipState 2 2, StateEquiv T₁ T₂ →
      expectedDeltaPhi T₁ = expectedDeltaPhi T₂ := by
    intro T₁ T₂ hT
    unfold expectedDeltaPhi expectedDeltaPhiL expectedDeltaPhiR
    rw [stateEquiv_Z_eq hT]
    rcases hT with ⟨e, ha, hb⟩
    have hL := Fintype.sum_equiv e (fun i => (((2 : ℕ) : ℝ) - T₁.b i) * ((T₁.a i : ℝ) + T₁.b i - 1))
      (fun j => (((2 : ℕ) : ℝ) - T₂.b j) * ((T₂.a j : ℝ) + T₂.b j - 1)) (fun i => by rw [ha i, hb i])
    have hR := Fintype.sum_equiv e (fun i => (((2 : ℕ) : ℝ) - T₁.a i) * ((T₁.a i : ℝ) + T₁.b i - 1))
      (fun j => (((2 : ℕ) : ℝ) - T₂.a j) * ((T₂.a j : ℝ) + T₂.b j - 1)) (fun i => by rw [ha i, hb i])
    rw [hL, hR]
  have hinvW : ∀ T₁ T₂ : BipState 2 2, StateEquiv T₁ T₂ → W T₁ / Z T₁ = W T₂ / Z T₂ := by
    intro T₁ T₂ hT
    rw [stateEquiv_Z_eq hT]
    congr 1; unfold W d
    rcases hT with ⟨e, ha, hb⟩
    exact Fintype.sum_equiv e _ _ (fun i => by rw [ha i, hb i])
  constructor
  · exact (coalescentExpect_stateEquiv expectedDeltaPhi hinvPhi heq).trans canon3State_eval.1
  · exact (coalescentExpect_stateEquiv (fun T => W T / Z T) hinvW heq).trans canon3State_eval.2

/-- Exact `n = 2` coalescent values: `E[Φ] = 4` and `E[Imb_{2,2}^{bal}] = 7/3`. -/
theorem n2_exact_coalescent :
    expectedPhi (initState 2 2 (by omega) (by omega)) = 4 ∧
    expectedBalImb (initState 2 2 (by omega) (by omega)) = 7 / 3 := by
  let S0 := initState 2 2 (by omega) (by omega)
  have hk0 : S0.k = 4 := rfl
  have hZ : Z S0 = 4 := by
    rw [Z_eq]
    have h0 : ∑ i : Fin S0.k, (S0.a i : ℝ) * S0.b i = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      simp only [S0, initState, BipState.a_mk, BipState.b_mk]; split_ifs <;> simp
    rw [h0]; norm_num
  have hdPhi : expectedDeltaPhi S0 = 0 := by
    unfold expectedDeltaPhi expectedDeltaPhiL expectedDeltaPhiR
    have h0L : ∑ i : Fin S0.k, (((2 : ℕ) : ℝ) - S0.b i) * ((S0.a i : ℝ) + S0.b i - 1) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      simp only [S0, initState, BipState.a_mk, BipState.b_mk]; split_ifs <;> norm_num
    have h0R : ∑ i : Fin S0.k, (((2 : ℕ) : ℝ) - S0.a i) * ((S0.a i : ℝ) + S0.b i - 1) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      simp only [S0, initState, BipState.a_mk, BipState.b_mk]; split_ifs <;> norm_num
    rw [h0L, h0R]; ring
  have hW : W S0 / Z S0 = 1 := by
    rw [hZ]
    have hW4 : W S0 = 4 := by
      unfold W d
      have h1 : ∀ i : Fin S0.k, ((S0.a i : ℝ) - S0.b i) ^ 2 = 1 := by
        intro i; simp only [S0, initState, BipState.a_mk, BipState.b_mk]; split_ifs <;> norm_num
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk0]
      norm_num
    rw [hW4]; norm_num
  constructor
  · unfold expectedPhi
    rw [coalescentExpect_step _ S0 (by omega), hdPhi, zero_add]
    have hstep : stepExpect expectedPhi S0 = stepExpect (fun _ => (4 : ℝ)) S0 :=
      stepExpect_congr (fun T hT => (bipState_2_2_k3_eval T (by omega)).1)
    change stepExpect expectedPhi S0 = 4
    rw [hstep, stepExpect_const 4 S0 (by linarith)]
  · unfold expectedBalImb
    rw [coalescentExpect_step _ S0 (by omega), hW]
    have hstep : stepExpect expectedBalImb S0 = stepExpect (fun _ => (4 / 3 : ℝ)) S0 :=
      stepExpect_congr (fun T hT => (bipState_2_2_k3_eval T (by omega)).2)
    change 1 + stepExpect expectedBalImb S0 = 7 / 3
    rw [hstep, stepExpect_const (4 / 3) S0 (by linarith)]
    norm_num

/-- Exact disjoint and adjacent strict p-NC at `n = 2` (`pAdj 2 = pDisj 2 = 1/2 < 9/16 = p0(2,2)^2`). -/
theorem theorem4_disjoint_pnc_n2 : pDisj 2 < (p0 2 2) ^ 2 := by
  have hphi := n2_exact_coalescent.1
  simp only [pDisj, p0, show (1 : ℕ) ≤ 2 by omega, ↓reduceDIte, hphi]
  norm_num

theorem theorem4_adjacent_pnc_n2 : pAdj 2 < (p0 2 2) ^ 2 := by
  have hphi := n2_exact_coalescent.1
  simp only [pAdj, p0, show (1 : ℕ) ≤ 2 by omega, ↓reduceDIte, hphi]
  norm_num

/-! ### Step 2: Adjacent Strict p-NC for ALL `n ≥ 2` -/

/-- Harmonic number `H_m = ∑_{j=1}^m 1 / j` as a real number. -/
noncomputable def harmonicR (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ)

lemma Qimb_nonneg {n : ℕ} (S : BipState n n) (hZ : 0 < Z S) : 0 ≤ Qimb S := by
  unfold Qimb W Sds
  refine mul_nonneg (by positivity) ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg (fun i _ => ?_)
  have hs1 : (1 : ℝ) ≤ (s S i : ℝ) := by exact_mod_cast s_pos S i
  have hpos : (0 : ℝ) < (s S i : ℝ) := by linarith
  have hrew : (d S i) ^ 2 - (d S i) ^ 2 / (s S i : ℝ) =
      (d S i) ^ 2 * ((s S i : ℝ) - 1) / (s S i : ℝ) := by
    field_simp [hpos.ne']
  rw [hrew]
  have hsub : 0 ≤ (s S i : ℝ) - 1 := by linarith
  positivity

/-- Deterministic statewise bound: in every `BipState n n` with `k ≥ 2`, every pair `i < j`
satisfies `s_i + s_j ≤ 2n - k + 2`, hence `Q(S) ≥ Q_J(S) ≥ 4 / (2n - k + 2)`. -/
lemma statewise_Q_lower_bound {n : ℕ} (S : BipState n n) (_hk : 2 ≤ S.k) (hZ : 0 < Z S) :
    4 / (2 * (n : ℝ) - (S.k : ℝ) + 2) ≤ Q S := by
  have hk_le : S.k ≤ 2 * n := by
    have h1 : ∑ _i : Fin S.k, 1 ≤ ∑ i : Fin S.k, s S i :=
      Finset.sum_le_sum (fun i _ => s_pos S i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      sum_s_nat] at h1
    omega
  have hpair_le : ∀ p ∈ pairs S.k, s S p.1 + s S p.2 ≤ 2 * n - S.k + 2 := by
    intro p hp
    have hne : p.1 ≠ p.2 := ne_of_lt (mem_pairs.mp hp)
    have hsum : ∑ r : Fin S.k, (s S r - 1) = 2 * n - S.k := by
      have hadd : (∑ r : Fin S.k, (s S r - 1)) + S.k = ∑ r : Fin S.k, s S r := by
        have h1 : S.k = ∑ _r : Fin S.k, 1 := by simp
        conv_lhs => rhs; rw [h1]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have := s_pos S r; omega
      rw [sum_s_nat] at hadd; omega
    have hsub : ({p.1, p.2} : Finset (Fin S.k)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun r => s S r - 1)
    rw [Finset.sum_pair hne, hsum] at hle
    have h1 := s_pos S p.1; have h2 := s_pos S p.2
    omega
  have hQJ : 4 / (2 * (n : ℝ) - (S.k : ℝ) + 2) ≤ QJ S := by
    unfold QJ
    have hden_pos : (0 : ℝ) < 2 * (n : ℝ) - (S.k : ℝ) + 2 := by
      have : (S.k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hk_le
      linarith
    have hsum_le : ∑ p ∈ pairs S.k, w S p.1 p.2 * (1 / (2 * (n : ℝ) - (S.k : ℝ) + 2)) ≤
        ∑ p ∈ pairs S.k, w S p.1 p.2 / ((s S p.1 : ℝ) + (s S p.2 : ℝ)) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      conv_rhs => rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ (w_nonneg S p.1 p.2)
      have hspos : (0 : ℝ) < (s S p.1 : ℝ) + (s S p.2 : ℝ) := by
        linarith [s_pos_real S p.1, s_pos_real S p.2]
      have hleR : (s S p.1 : ℝ) + (s S p.2 : ℝ) ≤ 2 * (n : ℝ) - (S.k : ℝ) + 2 := by
        have hnat := hpair_le p hp
        have hcast : ((s S p.1 + s S p.2 : ℕ) : ℝ) ≤ ((2 * n - S.k + 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hk_le] at hcast
        push_cast at hcast
        linarith
      exact one_div_le_one_div_of_le hspos hleR
    rw [← Finset.sum_mul] at hsum_le
    change Z S * (1 / (2 * (n : ℝ) - (S.k : ℝ) + 2)) ≤ _ at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 4 / Z S)
    have hlhs : (4 / Z S) * (Z S * (1 / (2 * (n : ℝ) - (S.k : ℝ) + 2))) =
        4 / (2 * (n : ℝ) - (S.k : ℝ) + 2) := by
      field_simp [hZ.ne', hden_pos.ne']
    linarith
  have hQimb := Qimb_nonneg S hZ
  unfold Q
  linarith

/-- Coalescent harmonic lower bound `E[Q_tot] ≥ 4 (H_{2n} - 1)` for all `n ≥ 1`. -/
theorem expectedQ_ge_harmonic (n : ℕ) (hn : 1 ≤ n) :
    4 * (harmonicR (2 * n) - 1) ≤ expectedQ (initState n n hn hn) := by
  let S0 := initState n n hn hn
  have hmono : coalescentExpect (fun T : BipState n n => 4 / (2 * (n : ℝ) - (T.k : ℝ) + 2)) S0 ≤
      expectedQ S0 :=
    coalescentExpect_mono hn hn (fun T hT => statewise_Q_lower_bound T hT (Z_pos hn hn T hT)) S0
  refine le_trans ?_ hmono
  rw [coalescentExpect_of_k hn hn (fun k => 4 / (2 * (n : ℝ) - (k : ℝ) + 2)) S0]
  have hk0 : S0.k = 2 * n := by simp [S0, initState]; omega
  rw [hk0]
  have hbij : ∑ k ∈ Finset.Icc 2 (2 * n), (4 : ℝ) / (2 * (n : ℝ) - (k : ℝ) + 2) =
      ∑ j ∈ Finset.Icc 2 (2 * n), (4 : ℝ) / (j : ℝ) := by
    refine Finset.sum_bij (fun k _ => 2 * n + 2 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨2 * n + 2 - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hcast : ((2 * n + 2 - k : ℕ) : ℝ) = 2 * (n : ℝ) - (k : ℝ) + 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]
  rw [hbij]
  have hH : harmonicR (2 * n) - 1 = ∑ j ∈ Finset.Icc 2 (2 * n), (1 : ℝ) / (j : ℝ) := by
    unfold harmonicR
    have hsplit : Finset.Icc 1 (2 * n) = insert 1 (Finset.Icc 2 (2 * n)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    norm_num
  rw [hH, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl (fun j _ => by ring))

lemma harmonicR_mono {a b : ℕ} (hab : a ≤ b) : harmonicR a ≤ harmonicR b := by
  unfold harmonicR
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
  intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega

/-- **Theorem 4 (Adjacent Part)**: Strict adjacent p-NC `pAdj n < (p0 n n)^2` for EVERY `n ≥ 2`. -/
theorem theorem4_adjacent_pnc (n : ℕ) (hn : 2 ≤ n) : pAdj n < (p0 n n) ^ 2 := by
  by_cases hn2 : n = 2
  · subst hn2; exact theorem4_adjacent_pnc_n2
  have hn3 : 3 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  rw [(step1_equivalences n hn).2.2.1]
  have hQ := expectedQ_ge_harmonic n hn1
  suffices h : 8 - 8 / (n : ℝ) + 2 / (n : ℝ) ^ 2 < 4 * (harmonicR (2 * n) - 1) by linarith
  by_cases hn6 : 6 ≤ n
  · have hH12 : harmonicR 12 ≤ harmonicR (2 * n) := harmonicR_mono (by omega)
    have hval12 : (8 : ℝ) < 4 * (harmonicR 12 - 1) := by
      unfold harmonicR
      have hset : Finset.Icc 1 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
      rw [hset]
      norm_num
    have hlt8 : 8 - 8 / (n : ℝ) + 2 / (n : ℝ) ^ 2 < 8 := by
      have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hdiff : 8 - (8 - 8 / (n : ℝ) + 2 / (n : ℝ) ^ 2) =
          (8 * (n : ℝ) - 2) / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring
      have hpos : 0 < (8 * (n : ℝ) - 2) / (n : ℝ) ^ 2 := by
        have : 0 < 8 * (n : ℝ) - 2 := by linarith
        positivity
      linarith
    linarith
  · have h345 : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases h345 with rfl | rfl | rfl
    · unfold harmonicR
      have hset : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
      rw [hset]; norm_num
    · unfold harmonicR
      have hset : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
      rw [hset]; norm_num
    · unfold harmonicR
      have hset : Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
      rw [hset]; norm_num

/-! ### Step 3: Lemma 1 — Sharpened Hilbert–Gupta Inequality (8) -/

/-- Hilbert / Cauchy matrix positive semidefiniteness via the Laplace integral on `(0, ∞)`. -/
lemma hilbert_matrix_psd {k : ℕ} (c : Fin k → ℝ) (σ : Fin k → ℝ) (hσ : ∀ i, 0 < σ i) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k, c i * c j / (σ i + σ j) := by
  have hint_pair : ∀ i j : Fin k,
      IntegrableOn (fun u : ℝ => (c i * Real.exp (-σ i * u)) * (c j * Real.exp (-σ j * u)))
        (Set.Ioi 0) := by
    intro i j
    have heq : (fun u : ℝ => (c i * Real.exp (-σ i * u)) * (c j * Real.exp (-σ j * u))) =
        (fun u : ℝ => (c i * c j) * Real.exp (-(σ i + σ j) * u)) := by
      funext u
      rw [show (c i * Real.exp (-σ i * u)) * (c j * Real.exp (-σ j * u)) =
        (c i * c j) * (Real.exp (-σ i * u) * Real.exp (-σ j * u)) by ring, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    exact (integrableOn_exp_mul_Ioi (by linarith [hσ i, hσ j]) 0).const_mul (c i * c j)
  have hval_pair : ∀ i j : Fin k,
      ∫ u : ℝ in Set.Ioi 0, (c i * Real.exp (-σ i * u)) * (c j * Real.exp (-σ j * u)) =
        c i * c j / (σ i + σ j) := by
    intro i j
    have heq : (fun u : ℝ => (c i * Real.exp (-σ i * u)) * (c j * Real.exp (-σ j * u))) =
        (fun u : ℝ => (c i * c j) * Real.exp (-(σ i + σ j) * u)) := by
      funext u
      rw [show (c i * Real.exp (-σ i * u)) * (c j * Real.exp (-σ j * u)) =
        (c i * c j) * (Real.exp (-σ i * u) * Real.exp (-σ j * u)) by ring, ← Real.exp_add]
      congr 2; ring
    rw [heq, MeasureTheory.integral_const_mul,
      integral_exp_neg_mul_Ioi_zero (by linarith [hσ i, hσ j])]
    ring
  have hsum_int :
      ∑ i : Fin k, ∑ j : Fin k, c i * c j / (σ i + σ j) =
        ∫ u : ℝ in Set.Ioi 0, (∑ i : Fin k, c i * Real.exp (-σ i * u)) ^ 2 := by
    have h1 : ∀ i : Fin k,
        ∑ j : Fin k, c i * c j / (σ i + σ j) =
          ∫ u : ℝ in Set.Ioi 0, ∑ j : Fin k,
            (c i * Real.exp (-σ i * u)) * (c j * Real.exp (-σ j * u)) := by
      intro i
      rw [MeasureTheory.integral_finsetSum _ (fun j _ => hint_pair i j)]
      exact Finset.sum_congr rfl (fun j _ => (hval_pair i j).symm)
    simp_rw [h1]
    rw [← MeasureTheory.integral_finsetSum _ (fun i _ =>
      MeasureTheory.integrable_finsetSum _ (fun j _ => hint_pair i j))]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
  rw [hsum_int]
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun u _ => sq_nonneg _)

/-- Nonnegative size-variance surplus `G(S) = (1/2) ∑_{i < j} (s_i - s_j)^2 (1/(s_i + s_j) - 1/(2n))`. -/
noncomputable def G_surplus {n : ℕ} (S : BipState n n) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ pairs S.k,
    ((s S p.1 : ℝ) - (s S p.2 : ℝ)) ^ 2 *
      (1 / ((s S p.1 : ℝ) + (s S p.2 : ℝ)) - 1 / (2 * (n : ℝ)))

lemma G_surplus_term_nonneg {n : ℕ} (_hn : 1 ≤ n) (S : BipState n n) {i j : Fin S.k} (hne : i ≠ j) :
    0 ≤ ((s S i : ℝ) - (s S j : ℝ)) ^ 2 *
      (1 / ((s S i : ℝ) + (s S j : ℝ)) - 1 / (2 * (n : ℝ))) := by
  refine mul_nonneg (sq_nonneg _) ?_
  have hspos : (0 : ℝ) < (s S i : ℝ) + (s S j : ℝ) := by
    linarith [s_pos_real S i, s_pos_real S j]
  have hle_nat : s S i + s S j ≤ 2 * n := by
    have hsub : ({i, j} : Finset (Fin S.k)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun r => s S r)
    rw [Finset.sum_pair hne, sum_s_nat] at hle
    omega
  have hle : (s S i : ℝ) + (s S j : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hle_nat
  have hinv := one_div_le_one_div_of_le hspos hle
  linarith

lemma G_surplus_nonneg {n : ℕ} (hn : 1 ≤ n) (S : BipState n n) : 0 ≤ G_surplus S := by
  unfold G_surplus
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg (fun p hp => G_surplus_term_nonneg hn S (ne_of_lt (mem_pairs.mp hp)))

/-- **Lemma 1 (Sharpened Hilbert–Gupta Inequality)**, Equation (8). -/
theorem lemma1_hilbert_gupta {n : ℕ} (hn : 1 ≤ n) (S : BipState n n) (hZ : 0 < Z S) :
    Z S * (Q S - (S.k : ℝ) / (n : ℝ)) ≤
      (2 - (S.k : ℝ) / (4 * (n : ℝ))) * W S - (3 / 2 : ℝ) * Sds S - G_surplus S := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_s_sq : ∑ p ∈ pairs S.k, ((s S p.1 : ℝ) - (s S p.2 : ℝ)) ^ 2 =
      (S.k : ℝ) * (∑ i : Fin S.k, (s S i : ℝ) ^ 2) - (2 * (n : ℝ)) ^ 2 := by
    have h := two_mul_sum_pairs (fun i j => ((s S i : ℝ) - (s S j : ℝ)) ^ 2) (fun i j => by ring)
    have hdouble : ∑ i : Fin S.k, ∑ j : Fin S.k, ((s S i : ℝ) - (s S j : ℝ)) ^ 2 =
        2 * (S.k : ℝ) * (∑ i : Fin S.k, (s S i : ℝ) ^ 2) - 2 * (2 * (n : ℝ)) ^ 2 := by
      have hinner : ∀ i : Fin S.k,
          ∑ j : Fin S.k, ((s S i : ℝ) - (s S j : ℝ)) ^ 2 =
          (S.k : ℝ) * (s S i : ℝ) ^ 2 - (4 * (n : ℝ)) * (s S i : ℝ) +
            ∑ j : Fin S.k, (s S j : ℝ) ^ 2 := by
        intro i
        have hterm : ∀ j : Fin S.k, ((s S i : ℝ) - (s S j : ℝ)) ^ 2 =
            (s S i : ℝ) ^ 2 - (2 * (s S i : ℝ)) * (s S j : ℝ) + (s S j : ℝ) ^ 2 := fun j => by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_s_real]
        ring
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_s_real, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hdiag : ∑ i : Fin S.k, ((s S i : ℝ) - (s S i : ℝ)) ^ 2 = 0 := by simp
    linarith
  have hsum_ss : ∑ p ∈ pairs S.k, (s S p.1 : ℝ) * (s S p.2 : ℝ) =
      2 * Z S - (1 / 2 : ℝ) * W S := by
    have h1 : 2 * Z S = ∑ p ∈ pairs S.k, ((s S p.1 : ℝ) * (s S p.2 : ℝ) - d S p.1 * d S p.2) := by
      unfold Z; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => two_mul_w_eq S p.1 p.2)
    rw [Finset.sum_sub_distrib] at h1
    linarith [two_mul_sum_pairs_d S]
  have hss_sq : 2 * ∑ p ∈ pairs S.k, (s S p.1 : ℝ) * (s S p.2 : ℝ) =
      (2 * (n : ℝ)) ^ 2 - ∑ i : Fin S.k, (s S i : ℝ) ^ 2 := by
    have h := two_mul_sum_pairs (fun i j => (s S i : ℝ) * (s S j : ℝ)) (fun i j => mul_comm _ _)
    have hdouble : ∑ i : Fin S.k, ∑ j : Fin S.k, (s S i : ℝ) * (s S j : ℝ) = (2 * (n : ℝ)) ^ 2 := by
      simp_rw [← Finset.mul_sum, sum_s_real, ← Finset.sum_mul, sum_s_real]; ring
    have hdiag : ∑ i : Fin S.k, (s S i : ℝ) * (s S i : ℝ) = ∑ i : Fin S.k, (s S i : ℝ) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have hsum_add : ∑ p ∈ pairs S.k, ((s S p.1 : ℝ) + (s S p.2 : ℝ)) =
      2 * (n : ℝ) * ((S.k : ℝ) - 1) := by
    have h := two_mul_sum_pairs (fun i j => (s S i : ℝ) + (s S j : ℝ)) (fun i j => add_comm _ _)
    have hdouble : ∑ i : Fin S.k, ∑ j : Fin S.k, ((s S i : ℝ) + (s S j : ℝ)) =
        2 * (S.k : ℝ) * (2 * (n : ℝ)) := by
      have hinner : ∀ i : Fin S.k, ∑ j : Fin S.k, ((s S i : ℝ) + (s S j : ℝ)) =
          (S.k : ℝ) * (s S i : ℝ) + ((n : ℝ) + (n : ℝ)) := by
        intro i
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sum_s_real]
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, sum_s_real, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hdiag : ∑ i : Fin S.k, ((s S i : ℝ) + (s S i : ℝ)) = 2 * (2 * (n : ℝ)) := by
      simp_rw [Finset.sum_add_distrib, sum_s_real]; ring
    linarith
  have hss_div : 2 * ∑ p ∈ pairs S.k, (s S p.1 : ℝ) * (s S p.2 : ℝ) / ((s S p.1 : ℝ) + (s S p.2 : ℝ)) =
      (n : ℝ) * ((S.k : ℝ) - 1) -
        (1 / 2 : ℝ) * ∑ p ∈ pairs S.k,
          ((s S p.1 : ℝ) - (s S p.2 : ℝ)) ^ 2 / ((s S p.1 : ℝ) + (s S p.2 : ℝ)) := by
    have hterm : ∀ p ∈ pairs S.k,
        2 * ((s S p.1 : ℝ) * (s S p.2 : ℝ) / ((s S p.1 : ℝ) + (s S p.2 : ℝ))) =
        ((s S p.1 : ℝ) + (s S p.2 : ℝ)) / 2 -
          ((s S p.1 : ℝ) - (s S p.2 : ℝ)) ^ 2 / (2 * ((s S p.1 : ℝ) + (s S p.2 : ℝ))) := by
      intro p _
      have hspos : (s S p.1 : ℝ) + (s S p.2 : ℝ) ≠ 0 := by
        linarith [s_pos_real S p.1, s_pos_real S p.2]
      field_simp [hspos]; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div,
      hsum_add]
    have h2 : ∑ p ∈ pairs S.k,
        ((s S p.1 : ℝ) - (s S p.2 : ℝ)) ^ 2 / (2 * ((s S p.1 : ℝ) + (s S p.2 : ℝ))) =
        (1 / 2 : ℝ) * ∑ p ∈ pairs S.k,
          ((s S p.1 : ℝ) - (s S p.2 : ℝ)) ^ 2 / ((s S p.1 : ℝ) + (s S p.2 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have hspos : (s S p.1 : ℝ) + (s S p.2 : ℝ) ≠ 0 := by
        linarith [s_pos_real S p.1, s_pos_real S p.2]
      field_simp [hspos]
    rw [h2]; ring
  have hG_expand : G_surplus S =
      (1 / 2 : ℝ) * (∑ p ∈ pairs S.k,
        ((s S p.1 : ℝ) - (s S p.2 : ℝ)) ^ 2 / ((s S p.1 : ℝ) + (s S p.2 : ℝ))) -
      (1 / (4 * (n : ℝ))) * (∑ p ∈ pairs S.k, ((s S p.1 : ℝ) - (s S p.2 : ℝ)) ^ 2) := by
    unfold G_surplus
    have hterm : ∀ p ∈ pairs S.k,
        ((s S p.1 : ℝ) - (s S p.2 : ℝ)) ^ 2 *
          (1 / ((s S p.1 : ℝ) + (s S p.2 : ℝ)) - 1 / (2 * (n : ℝ))) =
        ((s S p.1 : ℝ) - (s S p.2 : ℝ)) ^ 2 / ((s S p.1 : ℝ) + (s S p.2 : ℝ)) -
        (1 / (2 * (n : ℝ))) * ((s S p.1 : ℝ) - (s S p.2 : ℝ)) ^ 2 := fun p _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hpart1 : 2 * ∑ p ∈ pairs S.k, (s S p.1 : ℝ) * (s S p.2 : ℝ) / ((s S p.1 : ℝ) + (s S p.2 : ℝ)) -
      ((S.k : ℝ) / (n : ℝ)) * Z S =
      -((S.k : ℝ) / (4 * (n : ℝ))) * W S - G_surplus S := by
    rw [hss_div, hG_expand, hsum_s_sq]
    have hkn : ((S.k : ℝ) / (n : ℝ)) * Z S =
        (n : ℝ) * ((S.k : ℝ) - 1) -
          (1 / (4 * (n : ℝ))) * ((S.k : ℝ) * (∑ i : Fin S.k, (s S i : ℝ) ^ 2) - (2 * (n : ℝ)) ^ 2) +
          ((S.k : ℝ) / (4 * (n : ℝ))) * W S := by
      field_simp [hn_pos.ne']
      nlinarith [hsum_ss, hss_sq]
    linarith
  have hhilb : -(1 / 2 : ℝ) * Sds S ≤
      2 * ∑ p ∈ pairs S.k, d S p.1 * d S p.2 / ((s S p.1 : ℝ) + (s S p.2 : ℝ)) := by
    have hpsd := hilbert_matrix_psd (d S) (fun i => (s S i : ℝ)) (s_pos_real S)
    have hpair := two_mul_sum_pairs (fun i j => d S i * d S j / ((s S i : ℝ) + (s S j : ℝ)))
      (fun i j => by ring)
    have hdiag : ∑ i : Fin S.k, d S i * d S i / ((s S i : ℝ) + (s S i : ℝ)) =
        (1 / 2 : ℝ) * Sds S := by
      unfold Sds; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have hZQJ : Z S * QJ S =
      2 * (∑ p ∈ pairs S.k, (s S p.1 : ℝ) * (s S p.2 : ℝ) / ((s S p.1 : ℝ) + (s S p.2 : ℝ))) -
      2 * (∑ p ∈ pairs S.k, d S p.1 * d S p.2 / ((s S p.1 : ℝ) + (s S p.2 : ℝ))) := by
    unfold QJ
    have hmul : Z S * ((4 / Z S) * ∑ p ∈ pairs S.k, w S p.1 p.2 / ((s S p.1 : ℝ) + (s S p.2 : ℝ))) =
        ∑ p ∈ pairs S.k, 2 * (2 * w S p.1 p.2) / ((s S p.1 : ℝ) + (s S p.2 : ℝ)) := by
      field_simp [hZ.ne']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => by ring)
    rw [hmul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [two_mul_w_eq S p.1 p.2]; ring
  have hZQimb : Z S * Qimb S = 2 * W S - 2 * Sds S := by
    unfold Qimb; field_simp [hZ.ne']
  unfold Q
  rw [mul_sub, mul_add, hZQJ, hZQimb]
  linarith

/-! ## Section 6: Theorem 4 (Step 4) — Two-Term Lyapunov Proof of Disjoint p-NC for All `n ≥ 17` -/

/-- Potential weight function `g(s) = 16 (s - 2) / (5 s (2 s + 1))`. -/
noncomputable def gFun (s : ℝ) : ℝ := 16 * (s - 2) / (5 * s * (2 * s + 1))

/-- Component potential `f(a, b) = 0` for `a + b ≤ 2`, else `g(a + b) (a - b)^2`. -/
noncomputable def fFun (a b : ℕ) : ℝ :=
  if a + b ≤ 2 then 0 else gFun ((a + b : ℕ) : ℝ) * ((a : ℝ) - (b : ℝ)) ^ 2

lemma fFun_symm (a b : ℕ) : fFun a b = fFun b a := by
  unfold fFun
  rw [add_comm a b]
  split_ifs
  · rfl
  · ring

lemma fFun_of_le_two {a b : ℕ} (h : a + b ≤ 2) : fFun a b = 0 := by
  simp [fFun, h]

lemma fFun_of_ge_three {a b : ℕ} (h : 3 ≤ a + b) :
    fFun a b = gFun ((a + b : ℕ) : ℝ) * ((a : ℝ) - (b : ℝ)) ^ 2 := by
  unfold fFun
  simp only [show ¬ (a + b ≤ 2) by omega, ↓reduceIte]

lemma fFun_2_1 : fFun 2 1 = 16 / 105 := by
  rw [fFun_of_ge_three (by omega)]; unfold gFun; norm_num

lemma fFun_1_2 : fFun 1 2 = 16 / 105 := by
  rw [fFun_symm, fFun_2_1]

/-- Component classes `S₁` (`s = 1`), `S₂` (`s = 2`), `S₃` (`s ≥ 3`), and counts `N₂, m_L, m_R, D₁`. -/
def S1 {n : ℕ} (S : BipState n n) : Finset (Fin S.k) :=
  Finset.univ.filter (fun i : Fin S.k => s S i = 1)

def S2 {n : ℕ} (S : BipState n n) : Finset (Fin S.k) :=
  Finset.univ.filter (fun i : Fin S.k => s S i = 2)

def S3 {n : ℕ} (S : BipState n n) : Finset (Fin S.k) :=
  Finset.univ.filter (fun i : Fin S.k => 3 ≤ s S i)

def N2 {n : ℕ} (S : BipState n n) : ℕ := (S2 S).card

def mL {n : ℕ} (S : BipState n n) : ℕ :=
  (Finset.univ.filter (fun i : Fin S.k => S.a i = 1 ∧ S.b i = 0)).card

def mR {n : ℕ} (S : BipState n n) : ℕ :=
  (Finset.univ.filter (fun i : Fin S.k => S.a i = 0 ∧ S.b i = 1)).card

def D1 {n : ℕ} (S : BipState n n) : ℝ := (mL S : ℝ) - (mR S : ℝ)

lemma S1_card {n : ℕ} (S : BipState n n) : (S1 S).card = N1 S := rfl

lemma S1_mem_cases {n : ℕ} (S : BipState n n) {i : Fin S.k} (hi : i ∈ S1 S) :
    (S.a i = 1 ∧ S.b i = 0) ∨ (S.a i = 0 ∧ S.b i = 1) := by
  have hs1 : S.a i + S.b i = 1 := (Finset.mem_filter.mp hi).2
  omega

lemma S2_mem_eq {n : ℕ} (S : BipState n n) {i : Fin S.k} (hi : i ∈ S2 S) :
    S.a i = 1 ∧ S.b i = 1 := by
  have hs2 : S.a i + S.b i = 2 := (Finset.mem_filter.mp hi).2
  have hv := S.bip_valid i (by omega)
  omega

lemma N1_eq_mL_add_mR {n : ℕ} (S : BipState n n) : N1 S = mL S + mR S := by
  unfold N1 mL mR
  let Lset := Finset.univ.filter (fun i : Fin S.k => S.a i = 1 ∧ S.b i = 0)
  let Rset := Finset.univ.filter (fun i : Fin S.k => S.a i = 0 ∧ S.b i = 1)
  have hdisj : Disjoint Lset Rset := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : Finset.univ.filter (fun i : Fin S.k => s S i = 1) = Lset ∪ Rset := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Lset, Rset]
    unfold s
    constructor
    · intro h; by_cases ha : S.a i = 1
      · exact Or.inl ⟨ha, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

lemma sum_S1_d {n : ℕ} (S : BipState n n) : ∑ i ∈ S1 S, d S i = D1 S := by
  let Lset := Finset.univ.filter (fun i : Fin S.k => S.a i = 1 ∧ S.b i = 0)
  let Rset := Finset.univ.filter (fun i : Fin S.k => S.a i = 0 ∧ S.b i = 1)
  have hdisj : Disjoint Lset Rset := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : S1 S = Lset ∪ Rset := by
    ext i; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Lset, Rset]
    unfold s
    constructor
    · intro h; by_cases ha : S.a i = 1
      · exact Or.inl ⟨ha, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
  rw [hunion, Finset.sum_union hdisj]
  have hL : ∑ i ∈ Lset, d S i = (mL S : ℝ) := by
    have h1 : ∀ i ∈ Lset, d S i = 1 := by
      intro i hi; simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [d, hi.1, hi.2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hR : ∑ i ∈ Rset, d S i = -(mR S : ℝ) := by
    have h1 : ∀ i ∈ Rset, d S i = -1 := by
      intro i hi; simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [d, hi.1, hi.2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; unfold mR; ring
  rw [hL, hR]; unfold D1; ring

lemma sum_split_S123 {n : ℕ} {M : Type*} [AddCommMonoid M] (S : BipState n n) (φ : Fin S.k → M) :
    ∑ i : Fin S.k, φ i = (∑ i ∈ S1 S, φ i) + (∑ i ∈ S2 S, φ i) + (∑ i ∈ S3 S, φ i) := by
  have hd12 : Disjoint (S1 S) (S2 S) := by
    unfold S1 S2; rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hd12_3 : Disjoint (S1 S ∪ S2 S) (S3 S) := by
    rw [Finset.disjoint_left]
    intro i h12 h3
    simp only [Finset.mem_union, S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and] at h12 h3
    omega
  have hu : S1 S ∪ S2 S ∪ S3 S = Finset.univ := by
    ext i
    simp only [Finset.mem_union, S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := s_pos S i; omega
  rw [← hu, Finset.sum_union hd12_3, Finset.sum_union hd12]

lemma sum_pairs_split_S123 {n : ℕ} (S : BipState n n) (h : Fin S.k → Fin S.k → ℝ)
    (hsym : ∀ i j, h i j = h j i) :
    ∑ p ∈ pairs S.k, h p.1 p.2 =
      (∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S1 S ∧ p.2 ∈ S1 S), h p.1 p.2) +
      (∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S2 S ∧ p.2 ∈ S2 S), h p.1 p.2) +
      (∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S3 S ∧ p.2 ∈ S3 S), h p.1 p.2) +
      (∑ i ∈ S1 S, ∑ j ∈ S2 S, h i j) +
      (∑ i ∈ S1 S, ∑ j ∈ S3 S, h i j) +
      (∑ i ∈ S2 S, ∑ j ∈ S3 S, h i j) := by
  have hsub_pair : ∀ (A : Finset (Fin S.k)),
      2 * ∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A), h p.1 p.2 =
        (∑ i ∈ A, ∑ j ∈ A, h i j) - ∑ i ∈ A, h i i := by
    intro A
    let Slt := (pairs S.k).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)
    let Seq := (Finset.univ : Finset (Fin S.k × Fin S.k)).filter (fun p => p.1 = p.2 ∧ p.1 ∈ A)
    let Sgt := (Finset.univ : Finset (Fin S.k × Fin S.k)).filter
      (fun p => p.2 < p.1 ∧ p.1 ∈ A ∧ p.2 ∈ A)
    have hd1 : Disjoint Slt Seq := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Slt, Seq, Finset.mem_filter, mem_pairs, Finset.mem_univ, true_and] at h1 h2
      exact ne_of_lt h1.1 h2.1
    have hd2 : Disjoint (Slt ∪ Seq) Sgt := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_union, Slt, Seq, Sgt, Finset.mem_filter, mem_pairs,
        Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨hlt, _⟩ | ⟨heq, _⟩
      · exact lt_asymm hlt h2.1
      · exact ne_of_lt h2.1 heq.symm
    have hu : Slt ∪ Seq ∪ Sgt = A ×ˢ A := by
      ext p
      simp only [Finset.mem_union, Slt, Seq, Sgt, Finset.mem_filter, mem_pairs, Finset.mem_univ,
        true_and, Finset.mem_product]
      constructor
      · rintro ((⟨_, h1, h2⟩ | ⟨heq, h1⟩) | ⟨_, h1, h2⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨h1, heq ▸ h1⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hlt, h1, h2⟩)
        · exact Or.inl (Or.inr ⟨heq, h1⟩)
        · exact Or.inr ⟨hgt, h1, h2⟩
    have hsumA : ∑ i ∈ A, ∑ j ∈ A, h i j =
        (∑ p ∈ Slt, h p.1 p.2) + (∑ p ∈ Seq, h p.1 p.2) + (∑ p ∈ Sgt, h p.1 p.2) := by
      rw [← Finset.sum_product', ← hu, Finset.sum_union hd2, Finset.sum_union hd1]
    have hdiag : ∑ p ∈ Seq, h p.1 p.2 = ∑ i ∈ A, h i i := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_filter.mp hp).2.2
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext heq (hp₁.1.symm.trans (heq.trans hp₂.1))
      · intro i hi; exact ⟨(i, i), by simp [Seq, hi], rfl⟩
      · intro p hp
        simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp.1]
    have hswap : ∑ p ∈ Sgt, h p.1 p.2 = ∑ p ∈ Slt, h p.1 p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Slt, Sgt, Finset.mem_filter, mem_pairs, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, hp.2.2, hp.2.1⟩
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro p hp
        simp only [Slt, Sgt, Finset.mem_filter, mem_pairs, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨(p.2, p.1), ⟨hp.1, hp.2.2, hp.2.1⟩, rfl⟩
      · intro p _; exact hsym p.1 p.2
    linarith
  have htot := two_mul_sum_pairs h hsym
  have hdiag_tot : ∑ i : Fin S.k, h i i =
      (∑ i ∈ S1 S, h i i) + (∑ i ∈ S2 S, h i i) + (∑ i ∈ S3 S, h i i) := sum_split_S123 S _
  have hdouble_tot : ∑ i : Fin S.k, ∑ j : Fin S.k, h i j =
      (∑ i ∈ S1 S, ∑ j ∈ S1 S, h i j) + (∑ i ∈ S2 S, ∑ j ∈ S2 S, h i j) +
      (∑ i ∈ S3 S, ∑ j ∈ S3 S, h i j) +
      2 * (∑ i ∈ S1 S, ∑ j ∈ S2 S, h i j) +
      2 * (∑ i ∈ S1 S, ∑ j ∈ S3 S, h i j) +
      2 * (∑ i ∈ S2 S, ∑ j ∈ S3 S, h i j) := by
    rw [sum_split_S123 S (fun i => ∑ j : Fin S.k, h i j)]
    have h1 : ∀ A : Finset (Fin S.k),
        ∑ i ∈ A, ∑ j : Fin S.k, h i j =
          (∑ i ∈ A, ∑ j ∈ S1 S, h i j) + (∑ i ∈ A, ∑ j ∈ S2 S, h i j) +
            (∑ i ∈ A, ∑ j ∈ S3 S, h i j) := by
      intro A
      simp_rw [sum_split_S123 S (fun j => h _ j), Finset.sum_add_distrib]
    rw [h1 (S1 S), h1 (S2 S), h1 (S3 S)]
    have hsw : ∀ A B : Finset (Fin S.k), ∑ i ∈ B, ∑ j ∈ A, h i j = ∑ i ∈ A, ∑ j ∈ B, h i j := by
      intro A B; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun j _ => hsym j i))
    rw [hsw (S1 S) (S2 S), hsw (S1 S) (S3 S), hsw (S2 S) (S3 S)]
    ring
  linarith [hsub_pair (S1 S), hsub_pair (S2 S), hsub_pair (S3 S)]

/-- Primary imbalance potential `F(S) = ∑ f(a_i, b_i)`. -/
noncomputable def F_pot {n : ℕ} (S : BipState n n) : ℝ :=
  ∑ i : Fin S.k, fFun (S.a i) (S.b i)

/-- Secondary component-count potential `B(S) = N₁/n + 2(k-1)/n - (k-1)²/n²`. -/
noncomputable def B_pot {n : ℕ} (S : BipState n n) : ℝ :=
  (N1 S : ℝ) / (n : ℝ) + 2 * ((S.k : ℝ) - 1) / (n : ℝ) - ((S.k : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2

/-- Coupling constant `γ_B = 17/20`. -/
noncomputable def gammaB : ℝ := 17 / 20

/-- Two-term Lyapunov potential `V(S) = F(S) + (17/20) B(S)`. -/
noncomputable def V_pot {n : ℕ} (S : BipState n n) : ℝ :=
  F_pot S + gammaB * B_pot S

lemma V_pot_final {n : ℕ} (_hn : 1 ≤ n) (S : BipState n n) (hk : S.k = 1) : V_pot S = 0 := by
  have hi0 : Fin S.k := ⟨0, by omega⟩
  have huniv : (Finset.univ : Finset (Fin S.k)) = {hi0} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by omega)
  have hmn := eq_mn_of_k_eq_one S hk hi0
  have hF : F_pot S = 0 := by
    unfold F_pot; rw [huniv, Finset.sum_singleton, hmn.1, hmn.2]
    unfold fFun; split_ifs <;> ring
  have hN1 : N1 S = 0 := by
    unfold N1
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hmn_i := eq_mn_of_k_eq_one S hk i
    simp only [s, hmn_i.1, hmn_i.2]; omega
  have hB : B_pot S = 0 := by
    unfold B_pot; rw [hN1, hk]; simp
  unfold V_pot; rw [hF, hB]; ring

lemma V_pot_init (n : ℕ) (hn : 1 ≤ n) :
    V_pot (initState n n hn hn) =
      (17 / 20 : ℝ) * (2 + 2 / (n : ℝ) - 1 / (n : ℝ) ^ 2) := by
  let S0 := initState n n hn hn
  have hF : F_pot S0 = 0 := by
    unfold F_pot
    refine Finset.sum_eq_zero (fun i _ => ?_)
    apply fFun_of_le_two
    simp only [S0, initState, BipState.a_mk, BipState.b_mk]; split_ifs <;> omega
  have hN1 : N1 S0 = 2 * n := by
    unfold N1
    have hfilt : Finset.univ.filter (fun i : Fin S0.k => s S0 i = 1) = Finset.univ := by
      ext i
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, iff_true]
      simp only [s, S0, initState, BipState.a_mk, BipState.b_mk]
      split_ifs <;> omega
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    simp only [S0, initState, BipState.k_mk]; omega
  have hk0 : S0.k = 2 * n := by simp only [S0, initState, BipState.k_mk]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold V_pot gammaB B_pot
  rw [hF, hN1, hk0]
  push_cast
  field_simp [hn_pos.ne']
  ring

/-- Initial potential strict bound: `V(S_init) < 2 - 3/n + 1/n^2` for all `n ≥ 16`. -/
theorem V_pot_init_lt (n : ℕ) (hn : 16 ≤ n) :
    V_pot (initState n n (by omega) (by omega)) <
      2 - 3 / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
  rw [V_pot_init n (by omega)]
  have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let u : ℝ := (n : ℝ) - 16
  have hu : 0 ≤ u := by linarith
  have hdiff : (2 - 3 / (n : ℝ) + 1 / (n : ℝ) ^ 2) -
      (17 / 20 : ℝ) * (2 + 2 / (n : ℝ) - 1 / (n : ℝ) ^ 2) =
      (6 * u ^ 2 + 98 * u + 69) / (20 * (n : ℝ) ^ 2) := by
    have hne : (n : ℝ) = u + 16 := by simp [u]
    rw [hne]
    field_simp [(by linarith : u + 16 ≠ 0)]
    ring
  have hpos : 0 < (6 * u ^ 2 + 98 * u + 69) / (20 * (n : ℝ) ^ 2) := by positivity
  linarith

/-- Equation (9): exact one-step expected decrement of `B(S)` and its positive-sum representation. -/
theorem Z_mul_expectedDecrement_B_pot {n : ℕ} (hn : 1 ≤ n) (S : BipState n n)
    (hk : 2 ≤ S.k) (hZ : 0 < Z S) :
    Z S * expectedDecrement B_pot S =
      (N1 S : ℝ) + (Z S / (n : ℝ) ^ 2) * (2 * ((n : ℝ) - (S.k : ℝ)) + 3) ∧
    Z S * expectedDecrement B_pot S =
      ((N1 S : ℝ) * (N2 S : ℝ)) / (n : ℝ) ^ 2 +
      ((N1 S : ℝ) * ∑ j ∈ S3 S, (S.a j : ℝ) * S.b j) / (n : ℝ) ^ 2 +
      (Z S / (n : ℝ) ^ 2) * (3 + ∑ j ∈ S3 S, ((s S j : ℝ) - 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let N1fun : BipState n n → ℝ := fun T => ∑ i : Fin T.k, if T.a i + T.b i = 1 then (1 : ℝ) else 0
  have hN1_eq : ∀ T : BipState n n, (N1 T : ℝ) = N1fun T := by
    intro T; unfold N1 N1fun s
    rw [Finset.sum_boole]
  have hdecN1 : Z S * expectedDecrement N1fun S = (n : ℝ) * (N1 S : ℝ) := by
    rw [Z_mul_expectedDecrement_sum S (fun a b => if a + b = 1 then (1 : ℝ) else 0) hZ]
    have hterm : ∀ p ∈ pairs S.k,
        w S p.1 p.2 * ((if S.a p.1 + S.b p.1 = 1 then (1 : ℝ) else 0) +
          (if S.a p.2 + S.b p.2 = 1 then (1 : ℝ) else 0) -
          (if S.a p.1 + S.a p.2 + (S.b p.1 + S.b p.2) = 1 then (1 : ℝ) else 0)) =
        w S p.1 p.2 * ((if s S p.1 = 1 then (1 : ℝ) else 0) +
          (if s S p.2 = 1 then (1 : ℝ) else 0)) := by
      intro p _
      have h1 := S.pos_size p.1; have h2 := S.pos_size p.2
      have hne : S.a p.1 + S.a p.2 + (S.b p.1 + S.b p.2) ≠ 1 := by omega
      simp only [hne, ↓reduceIte, sub_zero, s]
      rfl
    rw [Finset.sum_congr rfl hterm]
    let ind : Fin S.k → ℝ := fun i => if s S i = 1 then 1 else 0
    have hpair := two_mul_sum_pairs (fun i j => w S i j * (ind i + ind j))
      (fun i j => by rw [w_symm, add_comm])
    have hdiag : ∑ i : Fin S.k, w S i i * (ind i + ind i) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      by_cases hs1 : s S i = 1
      · have h0 : w S i i = 0 := by
          rw [w_eq_real]; unfold s at hs1
          have : (S.a i = 1 ∧ S.b i = 0) ∨ (S.a i = 0 ∧ S.b i = 1) := by omega
          rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        simp [h0]
      · simp [ind, hs1]
    have hdouble : ∑ i : Fin S.k, ∑ j : Fin S.k, w S i j * (ind i + ind j) =
        2 * (n : ℝ) * (N1 S : ℝ) := by
      have hsplit : ∑ i : Fin S.k, ∑ j : Fin S.k, w S i j * (ind i + ind j) =
          2 * ∑ i : Fin S.k, ind i * (∑ j : Fin S.k, w S i j) := by
        have h1 : ∀ i j : Fin S.k, w S i j * (ind i + ind j) =
            ind i * w S i j + ind j * w S j i := fun i j => by rw [w_symm S j i]; ring
        simp_rw [h1, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => ind j * w S j i)]
        simp_rw [← Finset.mul_sum]
        ring
      rw [hsplit]
      have hrow : ∀ i : Fin S.k, ind i * (∑ j : Fin S.k, w S i j) = (n : ℝ) * ind i := by
        intro i
        have hsumw : ∑ j : Fin S.k, w S i j = (n : ℝ) * (s S i : ℝ) := by
          simp_rw [w_eq_real, Finset.sum_add_distrib, ← Finset.mul_sum, sum_b_real, sum_a_real]
          simp only [s, Nat.cast_add]; ring
        rw [hsumw]
        by_cases hs1 : s S i = 1
        · simp [ind, hs1]
        · simp [ind, hs1]
      simp_rw [hrow, ← Finset.mul_sum]
      have hsumind : ∑ i : Fin S.k, ind i = (N1 S : ℝ) := by
        unfold ind N1; rw [Finset.sum_boole]
      rw [hsumind]; ring
    linarith
  have hdecB : expectedDecrement B_pot S =
      (1 / (n : ℝ)) * expectedDecrement N1fun S +
      (2 * ((n : ℝ) - (S.k : ℝ)) + 3) / (n : ℝ) ^ 2 := by
    unfold expectedDecrement
    have hB_eq : ∀ T : BipState n n, B_pot T =
        (1 / (n : ℝ)) * N1fun T +
          (2 * ((T.k : ℝ) - 1) / (n : ℝ) - ((T.k : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2) := by
      intro T; unfold B_pot; rw [hN1_eq T]; ring
    rw [hB_eq S]
    have hstepB : stepExpect B_pot S =
        (1 / (n : ℝ)) * stepExpect N1fun S +
          (2 * (((S.k - 1 : ℕ) : ℝ) - 1) / (n : ℝ) - (((S.k - 1 : ℕ) : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2) := by
      have hcongr : stepExpect B_pot S =
          stepExpect (fun T => (1 / (n : ℝ)) * N1fun T +
            (2 * (((S.k - 1 : ℕ) : ℝ) - 1) / (n : ℝ) - (((S.k - 1 : ℕ) : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2)) S :=
        stepExpect_congr (fun T hT => by rw [hB_eq T, hT])
      rw [hcongr, stepExpect_add, stepExpect_const_mul, stepExpect_const _ S hZ]
    rw [hstepB]
    have hkm1 : ((S.k - 1 : ℕ) : ℝ) = (S.k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hkm1]
    field_simp [hn_pos.ne']
    ring
  have hpart1 : Z S * expectedDecrement B_pot S =
      (N1 S : ℝ) + (Z S / (n : ℝ) ^ 2) * (2 * ((n : ℝ) - (S.k : ℝ)) + 3) := by
    rw [hdecB, mul_add]
    have h1 : Z S * ((1 / (n : ℝ)) * expectedDecrement N1fun S) = (N1 S : ℝ) := by
      calc Z S * ((1 / (n : ℝ)) * expectedDecrement N1fun S)
          = (1 / (n : ℝ)) * (Z S * expectedDecrement N1fun S) := by ring
        _ = (1 / (n : ℝ)) * ((n : ℝ) * (N1 S : ℝ)) := by rw [hdecN1]
        _ = (N1 S : ℝ) := by field_simp [hn_pos.ne']
    rw [h1]; ring
  refine ⟨hpart1, ?_⟩
  rw [hpart1]
  have hsum_ab : ∑ i : Fin S.k, (S.a i : ℝ) * S.b i =
      (N2 S : ℝ) + ∑ j ∈ S3 S, (S.a j : ℝ) * S.b j := by
    rw [sum_split_S123 S (fun i => (S.a i : ℝ) * S.b i)]
    have h1 : ∑ i ∈ S1 S, (S.a i : ℝ) * S.b i = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      rcases S1_mem_cases S hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
    have h2 : ∑ i ∈ S2 S, (S.a i : ℝ) * S.b i = (N2 S : ℝ) := by
      have hterm : ∀ i ∈ S2 S, (S.a i : ℝ) * S.b i = 1 := by
        intro i hi; have h := S2_mem_eq S hi; simp [h.1, h.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    rw [h1, h2, zero_add]
  have hsum_sm2 : ∑ j ∈ S3 S, ((s S j : ℝ) - 2) = (N1 S : ℝ) + 2 * ((n : ℝ) - (S.k : ℝ)) := by
    have htot : ∑ i : Fin S.k, ((s S i : ℝ) - 2) = 2 * ((n : ℝ) - (S.k : ℝ)) := by
      rw [Finset.sum_sub_distrib, sum_s_real, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [sum_split_S123 S (fun i => (s S i : ℝ) - 2)] at htot
    have h1 : ∑ i ∈ S1 S, ((s S i : ℝ) - 2) = -(N1 S : ℝ) := by
      have ht : ∀ i ∈ S1 S, (s S i : ℝ) - 2 = -1 := by
        intro i hi; have hs1 : s S i = 1 := (Finset.mem_filter.mp hi).2; simp [hs1]; norm_num
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, S1_card]; ring
    have h2 : ∑ i ∈ S2 S, ((s S i : ℝ) - 2) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hs2 : s S i = 2 := (Finset.mem_filter.mp hi).2; simp [hs2]
    rw [h1, h2, add_zero] at htot
    linarith
  have hZeq : (N2 S : ℝ) + ∑ j ∈ S3 S, (S.a j : ℝ) * S.b j = (n : ℝ) ^ 2 - Z S := by
    have := Z_eq S; linarith
  rw [hsum_sm2]
  have hcomb : ((N1 S : ℝ) * (N2 S : ℝ)) / (n : ℝ) ^ 2 +
      ((N1 S : ℝ) * ∑ j ∈ S3 S, (S.a j : ℝ) * S.b j) / (n : ℝ) ^ 2 =
      (N1 S : ℝ) * ((n : ℝ) ^ 2 - Z S) / (n : ℝ) ^ 2 := by
    rw [← hZeq]; ring
  rw [hcomb]
  field_simp [hn_pos.ne']
  ring

/-! ### Exact Algebraic Decomposition (11) of `GAP(S)` -/

/-- Piecewise weight function `θ(s)` on component sizes. -/
noncomputable def theta (s : ℕ) : ℝ :=
  match s with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 18 / 25
  | 4 => 6 / 5
  | 5 => 31 / 20
  | 6 => 8 / 5
  | k => 2 - 3 / (2 * (k : ℝ))

lemma theta_of_ge_seven {k : ℕ} (hk : 7 ≤ k) : theta k = 2 - 3 / (2 * (k : ℝ)) := by
  cases k with
  | zero => omega
  | succ k1 => cases k1 with
    | zero => omega
    | succ k2 => cases k2 with
      | zero => omega
      | succ k3 => cases k3 with
        | zero => omega
        | succ k4 => cases k4 with
          | zero => omega
          | succ k5 => cases k5 with
            | zero => omega
            | succ k6 => cases k6 with
              | zero => omega
              | succ k7 => rfl

/-- Small-component deficit cost `c(s, d) = (2 - 3/(2s) - θ(s)) d²` (vanishes for `s ≤ 2` and `s ≥ 7`). -/
noncomputable def cCost (s : ℕ) (d : ℝ) : ℝ :=
  if s ≤ 2 then 0 else (2 - 3 / (2 * (s : ℝ)) - theta s) * d ^ 2

lemma cCost_of_ge_seven {k : ℕ} (hk : 7 ≤ k) (d : ℝ) : cCost k d = 0 := by
  unfold cCost
  simp only [show ¬ (k ≤ 2) by omega, ↓reduceIte, theta_of_ge_seven hk]
  ring

/-- Total small-component deficit `C_{3456}(S) = ∑_{j ∈ S₃} c(s_j, d_j)`. -/
noncomputable def C3456 {n : ℕ} (S : BipState n n) : ℝ :=
  ∑ j ∈ S3 S, cCost (s S j) (d S j)

/-- Singleton–component interaction functions `Ψ_∞(a, b)`, `Ψ(a, b, n)`, `Ψ_{++}(a, b, n)`. -/
noncomputable def Psi_inf (a b : ℕ) : ℝ :=
  (b : ℝ) * (fFun a b - fFun (a + 1) b) +
    (((a + b : ℕ) : ℝ) - 1) ^ 2 / (2 * (((a + b : ℕ) : ℝ) + 1)) +
    theta (a + b) * ((a : ℝ) - (b : ℝ))

noncomputable def Psi (a b n : ℕ) : ℝ :=
  Psi_inf a b - ((a + b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - 1) / (4 * (n : ℝ))

noncomputable def Psi_pp (a b n : ℕ) : ℝ :=
  Psi_inf a b -
    (((a + b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - 1) - ((a : ℝ) - (b : ℝ)) ^ 2) / (4 * (n : ℝ)) +
    gammaB * ((a : ℝ) * (b : ℝ)) / (n : ℝ) ^ 2

/-- The five pieces of Equation (11) and `GAP(S)` of Equation (10). -/
noncomputable def A_term {n : ℕ} (S : BipState n n) : ℝ :=
  ∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S3 S ∧ p.2 ∈ S3 S),
    (w S p.1 p.2 * (fFun (S.a p.1) (S.b p.1) + fFun (S.a p.2) (S.b p.2) -
        fFun (S.a p.1 + S.a p.2) (S.b p.1 + S.b p.2)) +
      (theta (s S p.1) + theta (s S p.2)) * d S p.1 * d S p.2)

noncomputable def B_term {n : ℕ} (S : BipState n n) : ℝ :=
  (N2 S : ℝ) * ∑ j ∈ S3 S,
    ((s S j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j + 1) (S.b j + 1)) +
      (1 / 2 : ℝ) * ((s S j : ℝ) - 2) ^ 2 * (1 / ((s S j : ℝ) + 2) - 1 / (2 * (n : ℝ))))

noncomputable def C_star {n : ℕ} (S : BipState n n) : ℝ :=
  (N1 S : ℝ) * (N2 S : ℝ) * (1 / 70 - 1 / (2 * (n : ℝ)))

noncomputable def D_star {n : ℕ} (S : BipState n n) : ℝ :=
  (∑ j ∈ S3 S, ((mL S : ℝ) * Psi (S.a j) (S.b j) n + (mR S : ℝ) * Psi (S.b j) (S.a j) n)) +
    gammaB * Z S * expectedDecrement B_pot S +
    ((S.k : ℝ) / (4 * (n : ℝ))) * (∑ j ∈ S3 S, (d S j) ^ 2) -
    C3456 S

noncomputable def G_33 {n : ℕ} (S : BipState n n) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S3 S ∧ p.2 ∈ S3 S),
    ((s S p.1 : ℝ) - (s S p.2 : ℝ)) ^ 2 *
      (1 / ((s S p.1 : ℝ) + (s S p.2 : ℝ)) - 1 / (2 * (n : ℝ)))

noncomputable def GAP {n : ℕ} (S : BipState n n) : ℝ :=
  Z S * expectedDecrement F_pot S +
    gammaB * Z S * expectedDecrement B_pot S +
    G_surplus S +
    (3 / 2 : ℝ) * Sds S -
    (2 - (S.k : ℝ) / (4 * (n : ℝ))) * W S

lemma G_33_nonneg {n : ℕ} (hn : 1 ≤ n) (S : BipState n n) : 0 ≤ G_33 S := by
  unfold G_33
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun p hp => ?_))
  exact G_surplus_term_nonneg hn S (ne_of_lt (mem_pairs.mp (Finset.mem_filter.mp hp).1))

/-- Exact algebraic decomposition (11): `GAP(S) = A(S) + B(S) + C*(S) + D*(S) + G(S₃ × S₃)`. -/
theorem gap_decomp {n : ℕ} (hn : 1 ≤ n) (S : BipState n n) (hZ : 0 < Z S) :
    GAP S = A_term S + B_term S + C_star S + D_star S + G_33 S := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- 1. Zero identity from `∑ d_i = 0`
  have hzero : (∑ j ∈ S3 S, theta (s S j) * (d S j) ^ 2) +
      (∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S3 S ∧ p.2 ∈ S3 S),
        (theta (s S p.1) + theta (s S p.2)) * d S p.1 * d S p.2) +
      D1 S * (∑ j ∈ S3 S, theta (s S j) * d S j) = 0 := by
    have hprod : (∑ i : Fin S.k, d S i) * (∑ j : Fin S.k, theta (s S j) * d S j) = 0 := by
      rw [sum_d_eq_zero, zero_mul]
    have hth : ∑ j : Fin S.k, theta (s S j) * d S j = ∑ j ∈ S3 S, theta (s S j) * d S j := by
      rw [sum_split_S123 S (fun j => theta (s S j) * d S j)]
      have h1 : ∑ j ∈ S1 S, theta (s S j) * d S j = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          have : s S j = 1 := (Finset.mem_filter.mp hj).2; simp [this, theta])
      have h2 : ∑ j ∈ S2 S, theta (s S j) * d S j = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          have : s S j = 2 := (Finset.mem_filter.mp hj).2; simp [this, theta])
      rw [h1, h2, zero_add, zero_add]
    have hdsplit : ∑ i : Fin S.k, d S i = D1 S + ∑ i ∈ S3 S, d S i := by
      rw [sum_split_S123 S (d S), sum_S1_d]
      have h2 : ∑ i ∈ S2 S, d S i = 0 :=
        Finset.sum_eq_zero (fun i hi => by
          have h := S2_mem_eq S hi; simp [d, h.1, h.2])
      rw [h2, add_zero]
    rw [hdsplit, hth] at hprod
    have hS3pair : 2 * ∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S3 S ∧ p.2 ∈ S3 S),
        (theta (s S p.1) + theta (s S p.2)) * d S p.1 * d S p.2 =
        2 * (∑ i ∈ S3 S, d S i) * (∑ j ∈ S3 S, theta (s S j) * d S j) -
        2 * ∑ j ∈ S3 S, theta (s S j) * (d S j) ^ 2 := by
      have hsplit := sum_pairs_split_S123 S
        (fun i j => (theta (s S i) + theta (s S j)) * d S i * d S j) (fun i j => by ring)
      have htot := two_mul_sum_pairs
        (fun i j => (theta (s S i) + theta (s S j)) * d S i * d S j) (fun i j => by ring)
      have hdouble : ∑ i : Fin S.k, ∑ j : Fin S.k,
          (theta (s S i) + theta (s S j)) * d S i * d S j = 0 := by
        have h1 : ∀ i j : Fin S.k,
            (theta (s S i) + theta (s S j)) * d S i * d S j =
            (theta (s S i) * d S i) * d S j + d S i * (theta (s S j) * d S j) := fun i j => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_d_eq_zero, mul_zero,
          Finset.sum_const_zero, zero_add, ← Finset.sum_mul, sum_d_eq_zero, zero_mul]
      have hdiag : ∑ i : Fin S.k, (theta (s S i) + theta (s S i)) * d S i * d S i =
          2 * ∑ j ∈ S3 S, theta (s S j) * (d S j) ^ 2 := by
        rw [sum_split_S123 S]
        have h1 : ∑ i ∈ S1 S, (theta (s S i) + theta (s S i)) * d S i * d S i = 0 :=
          Finset.sum_eq_zero (fun i hi => by
            have : s S i = 1 := (Finset.mem_filter.mp hi).2; simp [this, theta])
        have h2 : ∑ i ∈ S2 S, (theta (s S i) + theta (s S i)) * d S i * d S i = 0 :=
          Finset.sum_eq_zero (fun i hi => by
            have : s S i = 2 := (Finset.mem_filter.mp hi).2; simp [this, theta])
        rw [h1, h2, zero_add, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      have hp11 : ∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S1 S ∧ p.2 ∈ S1 S),
          (theta (s S p.1) + theta (s S p.2)) * d S p.1 * d S p.2 = 0 :=
        Finset.sum_eq_zero (fun p hp => by
          have h1 : s S p.1 = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.1).2
          have h2 : s S p.2 = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.2).2
          simp [h1, h2, theta])
      have hp22 : ∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S2 S ∧ p.2 ∈ S2 S),
          (theta (s S p.1) + theta (s S p.2)) * d S p.1 * d S p.2 = 0 :=
        Finset.sum_eq_zero (fun p hp => by
          have h1 : s S p.1 = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.1).2
          have h2 : s S p.2 = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.2).2
          simp [h1, h2, theta])
      have hp12 : ∑ i ∈ S1 S, ∑ j ∈ S2 S,
          (theta (s S i) + theta (s S j)) * d S i * d S j = 0 :=
        Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => by
          have h1 : s S i = 1 := (Finset.mem_filter.mp hi).2
          have h2 : s S j = 2 := (Finset.mem_filter.mp hj).2
          simp [h1, h2, theta]))
      have hp23 : ∑ i ∈ S2 S, ∑ j ∈ S3 S,
          (theta (s S i) + theta (s S j)) * d S i * d S j = 0 :=
        Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j _ => by
          have h2 := S2_mem_eq S hi; simp [d, h2.1, h2.2]))
      have hp13 : ∑ i ∈ S1 S, ∑ j ∈ S3 S,
          (theta (s S i) + theta (s S j)) * d S i * d S j =
          D1 S * ∑ j ∈ S3 S, theta (s S j) * d S j := by
        have hterm : ∀ i ∈ S1 S, ∑ j ∈ S3 S, (theta (s S i) + theta (s S j)) * d S i * d S j =
            d S i * ∑ j ∈ S3 S, theta (s S j) * d S j := by
          intro i hi
          have hs1 : s S i = 1 := (Finset.mem_filter.mp hi).2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by simp [hs1, theta]; ring)
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_S1_d]
      rw [hp11, hp22, hp12, hp23, hp13] at hsplit
      linarith
    linarith
  -- 2. Split `Z * Δ↓ F` across the 6 pair classes
  have hDF : Z S * expectedDecrement F_pot S =
      (∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S3 S ∧ p.2 ∈ S3 S),
        w S p.1 p.2 * (fFun (S.a p.1) (S.b p.1) + fFun (S.a p.2) (S.b p.2) -
          fFun (S.a p.1 + S.a p.2) (S.b p.1 + S.b p.2))) -
      (N1 S : ℝ) * (N2 S : ℝ) * fFun 2 1 +
      (∑ j ∈ S3 S, ((mL S : ℝ) * (S.b j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j + 1) (S.b j)) +
        (mR S : ℝ) * (S.a j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j) (S.b j + 1)))) +
      (N2 S : ℝ) * ∑ j ∈ S3 S, (s S j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j + 1) (S.b j + 1)) := by
    unfold F_pot
    rw [Z_mul_expectedDecrement_sum S fFun hZ]
    rw [sum_pairs_split_S123 S (fun i j => w S i j * (fFun (S.a i) (S.b i) + fFun (S.a j) (S.b j) -
        fFun (S.a i + S.a j) (S.b i + S.b j)))
      (fun i j => by rw [w_symm, add_comm (S.a i), add_comm (S.b i)]; ring)]
    have h11 : ∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S1 S ∧ p.2 ∈ S1 S),
        w S p.1 p.2 * (fFun (S.a p.1) (S.b p.1) + fFun (S.a p.2) (S.b p.2) -
          fFun (S.a p.1 + S.a p.2) (S.b p.1 + S.b p.2)) = 0 :=
      Finset.sum_eq_zero (fun p hp => by
        have h1 : S.a p.1 + S.b p.1 = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.1).2
        have h2 : S.a p.2 + S.b p.2 = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.2).2
        rw [fFun_of_le_two (by omega), fFun_of_le_two (by omega), fFun_of_le_two (by omega)]; ring)
    have h22 : ∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S2 S ∧ p.2 ∈ S2 S),
        w S p.1 p.2 * (fFun (S.a p.1) (S.b p.1) + fFun (S.a p.2) (S.b p.2) -
          fFun (S.a p.1 + S.a p.2) (S.b p.1 + S.b p.2)) = 0 :=
      Finset.sum_eq_zero (fun p hp => by
        have h1 := S2_mem_eq S (Finset.mem_filter.mp hp).2.1
        have h2 := S2_mem_eq S (Finset.mem_filter.mp hp).2.2
        rw [h1.1, h1.2, h2.1, h2.2, fFun_of_le_two (by omega), fFun_of_ge_three (by omega)]
        norm_num)
    have h12 : ∑ i ∈ S1 S, ∑ j ∈ S2 S,
        w S i j * (fFun (S.a i) (S.b i) + fFun (S.a j) (S.b j) -
          fFun (S.a i + S.a j) (S.b i + S.b j)) =
        -(N1 S : ℝ) * (N2 S : ℝ) * fFun 2 1 := by
      have ht : ∀ i ∈ S1 S, ∀ j ∈ S2 S,
          w S i j * (fFun (S.a i) (S.b i) + fFun (S.a j) (S.b j) -
            fFun (S.a i + S.a j) (S.b i + S.b j)) = -fFun 2 1 := by
        intro i hi j hj
        have h2 := S2_mem_eq S hj
        rcases S1_mem_cases S hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [w_eq_real, ha, hb, h2.1, h2.2, fFun_of_le_two (by omega), fFun_of_le_two (by omega)]
          norm_num
        · rw [w_eq_real, ha, hb, h2.1, h2.2, fFun_of_le_two (by omega), fFun_of_le_two (by omega),
            show (0 + 1 : ℕ) = 1 by rfl, show (1 + 1 : ℕ) = 2 by rfl, fFun_symm 1 2]
          norm_num
      have hsum : ∑ i ∈ S1 S, ∑ j ∈ S2 S,
          w S i j * (fFun (S.a i) (S.b i) + fFun (S.a j) (S.b j) -
            fFun (S.a i + S.a j) (S.b i + S.b j)) =
          ∑ _i ∈ S1 S, ∑ _j ∈ S2 S, (-fFun 2 1) :=
        Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ht i hi j hj))
      rw [hsum]
      simp only [Finset.sum_const, S1_card, N2, nsmul_eq_mul]; ring
    have h23 : ∑ i ∈ S2 S, ∑ j ∈ S3 S,
        w S i j * (fFun (S.a i) (S.b i) + fFun (S.a j) (S.b j) -
          fFun (S.a i + S.a j) (S.b i + S.b j)) =
        (N2 S : ℝ) * ∑ j ∈ S3 S, (s S j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j + 1) (S.b j + 1)) := by
      have ht : ∀ i ∈ S2 S, ∀ j ∈ S3 S,
          w S i j * (fFun (S.a i) (S.b i) + fFun (S.a j) (S.b j) -
            fFun (S.a i + S.a j) (S.b i + S.b j)) =
          (s S j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j + 1) (S.b j + 1)) := by
        intro i hi j _
        have h2 := S2_mem_eq S hi
        rw [w_eq_real, h2.1, h2.2, fFun_of_le_two (by omega), zero_add,
          add_comm 1 (S.a j), add_comm 1 (S.b j)]
        simp only [s, Nat.cast_add]; ring
      have hsum : ∑ i ∈ S2 S, ∑ j ∈ S3 S,
          w S i j * (fFun (S.a i) (S.b i) + fFun (S.a j) (S.b j) -
            fFun (S.a i + S.a j) (S.b i + S.b j)) =
          ∑ _i ∈ S2 S, ∑ j ∈ S3 S,
            (s S j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j + 1) (S.b j + 1)) :=
        Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ht i hi j hj))
      rw [hsum, Finset.sum_const, nsmul_eq_mul]; rfl
    have h13 : ∑ i ∈ S1 S, ∑ j ∈ S3 S,
        w S i j * (fFun (S.a i) (S.b i) + fFun (S.a j) (S.b j) -
          fFun (S.a i + S.a j) (S.b i + S.b j)) =
        ∑ j ∈ S3 S, ((mL S : ℝ) * (S.b j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j + 1) (S.b j)) +
          (mR S : ℝ) * (S.a j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j) (S.b j + 1))) := by
      let Lset := Finset.univ.filter (fun i : Fin S.k => S.a i = 1 ∧ S.b i = 0)
      let Rset := Finset.univ.filter (fun i : Fin S.k => S.a i = 0 ∧ S.b i = 1)
      have hdisj : Disjoint Lset Rset := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hu : S1 S = Lset ∪ Rset := by
        ext i; simp only [S1, Lset, Rset, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
        unfold s
        constructor
        · intro h; by_cases ha : S.a i = 1
          · exact Or.inl ⟨ha, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
      rw [hu, Finset.sum_union hdisj]
      have hL : ∑ i ∈ Lset, ∑ j ∈ S3 S,
          w S i j * (fFun (S.a i) (S.b i) + fFun (S.a j) (S.b j) -
            fFun (S.a i + S.a j) (S.b i + S.b j)) =
          ∑ j ∈ S3 S, (mL S : ℝ) * (S.b j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j + 1) (S.b j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have ht : ∀ i ∈ Lset, w S i j * (fFun (S.a i) (S.b i) + fFun (S.a j) (S.b j) -
            fFun (S.a i + S.a j) (S.b i + S.b j)) =
            (S.b j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j + 1) (S.b j)) := by
          intro i hi
          simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [w_eq_real, hi.1, hi.2, fFun_of_le_two (by omega), zero_add, add_comm 1 (S.a j),
            zero_add]; ring
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]; unfold mL; ring
      have hR : ∑ i ∈ Rset, ∑ j ∈ S3 S,
          w S i j * (fFun (S.a i) (S.b i) + fFun (S.a j) (S.b j) -
            fFun (S.a i + S.a j) (S.b i + S.b j)) =
          ∑ j ∈ S3 S, (mR S : ℝ) * (S.a j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j) (S.b j + 1)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have ht : ∀ i ∈ Rset, w S i j * (fFun (S.a i) (S.b i) + fFun (S.a j) (S.b j) -
            fFun (S.a i + S.a j) (S.b i + S.b j)) =
            (S.a j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j) (S.b j + 1)) := by
          intro i hi
          simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [w_eq_real, hi.1, hi.2, fFun_of_le_two (by omega), zero_add, zero_add,
            add_comm 1 (S.b j)]; ring
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]; unfold mR; ring
      rw [hL, hR, ← Finset.sum_add_distrib]
    rw [h11, h22, h12, h13, h23]; ring
  -- 3. Split `G_surplus` across the 6 pair classes
  have hG : G_surplus S =
      G_33 S + (N1 S : ℝ) * (N2 S : ℝ) * (1 / 6 - 1 / (4 * (n : ℝ))) +
      (N1 S : ℝ) * ∑ j ∈ S3 S, ((1 / 2 : ℝ) * ((s S j : ℝ) - 1) ^ 2 *
        (1 / ((s S j : ℝ) + 1) - 1 / (2 * (n : ℝ)))) +
      (N2 S : ℝ) * ∑ j ∈ S3 S, ((1 / 2 : ℝ) * ((s S j : ℝ) - 2) ^ 2 *
        (1 / ((s S j : ℝ) + 2) - 1 / (2 * (n : ℝ)))) := by
    unfold G_surplus G_33
    rw [sum_pairs_split_S123 S (fun i j => ((s S i : ℝ) - (s S j : ℝ)) ^ 2 *
        (1 / ((s S i : ℝ) + (s S j : ℝ)) - 1 / (2 * (n : ℝ))))
      (fun i j => by rw [add_comm (s S i : ℝ)]; ring)]
    have h11 : ∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S1 S ∧ p.2 ∈ S1 S),
        ((s S p.1 : ℝ) - (s S p.2 : ℝ)) ^ 2 *
          (1 / ((s S p.1 : ℝ) + (s S p.2 : ℝ)) - 1 / (2 * (n : ℝ))) = 0 :=
      Finset.sum_eq_zero (fun p hp => by
        have h1 : s S p.1 = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.1).2
        have h2 : s S p.2 = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.2).2
        simp [h1, h2])
    have h22 : ∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S2 S ∧ p.2 ∈ S2 S),
        ((s S p.1 : ℝ) - (s S p.2 : ℝ)) ^ 2 *
          (1 / ((s S p.1 : ℝ) + (s S p.2 : ℝ)) - 1 / (2 * (n : ℝ))) = 0 :=
      Finset.sum_eq_zero (fun p hp => by
        have h1 : s S p.1 = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.1).2
        have h2 : s S p.2 = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.2).2
        simp [h1, h2])
    have h12 : ∑ i ∈ S1 S, ∑ j ∈ S2 S,
        ((s S i : ℝ) - (s S j : ℝ)) ^ 2 *
          (1 / ((s S i : ℝ) + (s S j : ℝ)) - 1 / (2 * (n : ℝ))) =
        (N1 S : ℝ) * (N2 S : ℝ) * (1 / 3 - 1 / (2 * (n : ℝ))) := by
      have ht : ∀ i ∈ S1 S, ∀ j ∈ S2 S,
          ((s S i : ℝ) - (s S j : ℝ)) ^ 2 *
            (1 / ((s S i : ℝ) + (s S j : ℝ)) - 1 / (2 * (n : ℝ))) =
          1 / 3 - 1 / (2 * (n : ℝ)) := by
        intro i hi j hj
        have h1 : s S i = 1 := (Finset.mem_filter.mp hi).2
        have h2 : s S j = 2 := (Finset.mem_filter.mp hj).2
        simp [h1, h2]; norm_num
      rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ht i hi j hj))]
      simp only [Finset.sum_const, S1_card, N2, nsmul_eq_mul]; ring
    have h13 : ∑ i ∈ S1 S, ∑ j ∈ S3 S,
        ((s S i : ℝ) - (s S j : ℝ)) ^ 2 *
          (1 / ((s S i : ℝ) + (s S j : ℝ)) - 1 / (2 * (n : ℝ))) =
        (N1 S : ℝ) * ∑ j ∈ S3 S, ((s S j : ℝ) - 1) ^ 2 *
          (1 / ((s S j : ℝ) + 1) - 1 / (2 * (n : ℝ))) := by
      have ht : ∀ i ∈ S1 S, ∀ j ∈ S3 S,
          ((s S i : ℝ) - (s S j : ℝ)) ^ 2 *
            (1 / ((s S i : ℝ) + (s S j : ℝ)) - 1 / (2 * (n : ℝ))) =
          ((s S j : ℝ) - 1) ^ 2 * (1 / ((s S j : ℝ) + 1) - 1 / (2 * (n : ℝ))) := by
        intro i hi j _
        have h1 : s S i = 1 := (Finset.mem_filter.mp hi).2
        rw [h1, Nat.cast_one, add_comm (1 : ℝ)]; ring
      rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ht i hi j hj))]
      simp only [Finset.sum_const, S1_card, nsmul_eq_mul]
    have h23 : ∑ i ∈ S2 S, ∑ j ∈ S3 S,
        ((s S i : ℝ) - (s S j : ℝ)) ^ 2 *
          (1 / ((s S i : ℝ) + (s S j : ℝ)) - 1 / (2 * (n : ℝ))) =
        (N2 S : ℝ) * ∑ j ∈ S3 S, ((s S j : ℝ) - 2) ^ 2 *
          (1 / ((s S j : ℝ) + 2) - 1 / (2 * (n : ℝ))) := by
      have ht : ∀ i ∈ S2 S, ∀ j ∈ S3 S,
          ((s S i : ℝ) - (s S j : ℝ)) ^ 2 *
            (1 / ((s S i : ℝ) + (s S j : ℝ)) - 1 / (2 * (n : ℝ))) =
          ((s S j : ℝ) - 2) ^ 2 * (1 / ((s S j : ℝ) + 2) - 1 / (2 * (n : ℝ))) := by
        intro i hi j _
        have h2 : s S i = 2 := (Finset.mem_filter.mp hi).2
        rw [h2, Nat.cast_ofNat, add_comm (2 : ℝ)]; ring
      rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ht i hi j hj))]
      simp only [Finset.sum_const, N2, nsmul_eq_mul]
    rw [h11, h22, h12, h13, h23]
    have hmul1 : (1 / 2 : ℝ) * ((N1 S : ℝ) * ∑ j ∈ S3 S, ((s S j : ℝ) - 1) ^ 2 *
        (1 / ((s S j : ℝ) + 1) - 1 / (2 * (n : ℝ)))) =
        (N1 S : ℝ) * ∑ j ∈ S3 S, ((1 / 2 : ℝ) * ((s S j : ℝ) - 1) ^ 2 *
          (1 / ((s S j : ℝ) + 1) - 1 / (2 * (n : ℝ)))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have hmul2 : (1 / 2 : ℝ) * ((N2 S : ℝ) * ∑ j ∈ S3 S, ((s S j : ℝ) - 2) ^ 2 *
        (1 / ((s S j : ℝ) + 2) - 1 / (2 * (n : ℝ)))) =
        (N2 S : ℝ) * ∑ j ∈ S3 S, ((1 / 2 : ℝ) * ((s S j : ℝ) - 2) ^ 2 *
          (1 / ((s S j : ℝ) + 2) - 1 / (2 * (n : ℝ)))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have h12' : (1 / 2 : ℝ) * ((N1 S : ℝ) * (N2 S : ℝ) * (1 / 3 - 1 / (2 * (n : ℝ)))) =
        (N1 S : ℝ) * (N2 S : ℝ) * (1 / 6 - 1 / (4 * (n : ℝ))) := by ring
    rw [zero_add, zero_add, mul_add, mul_add, mul_add, h12', hmul1, hmul2]
  -- 4. Split diagonal terms `(3/2) Sds - (2 - k/(4n)) W`
  have hdiag : (3 / 2 : ℝ) * Sds S - (2 - (S.k : ℝ) / (4 * (n : ℝ))) * W S +
      ∑ j ∈ S3 S, theta (s S j) * (d S j) ^ 2 =
      -(N1 S : ℝ) * (N2 S : ℝ) / (4 * (n : ℝ)) -
      (N1 S : ℝ) * (∑ j ∈ S3 S, ((s S j : ℝ) - 1) / (4 * (n : ℝ))) +
      ((S.k : ℝ) / (4 * (n : ℝ))) * (∑ j ∈ S3 S, (d S j) ^ 2) - C3456 S := by
    have h2nk : 2 * (n : ℝ) - (S.k : ℝ) = (N2 S : ℝ) + ∑ j ∈ S3 S, ((s S j : ℝ) - 1) := by
      have htot : ∑ i : Fin S.k, ((s S i : ℝ) - 1) = 2 * (n : ℝ) - (S.k : ℝ) := by
        rw [Finset.sum_sub_distrib, sum_s_real, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]; ring
      rw [sum_split_S123 S (fun i => (s S i : ℝ) - 1)] at htot
      have h1 : ∑ i ∈ S1 S, ((s S i : ℝ) - 1) = 0 :=
        Finset.sum_eq_zero (fun i hi => by
          have hs1 : s S i = 1 := (Finset.mem_filter.mp hi).2; simp [hs1])
      have h2 : ∑ i ∈ S2 S, ((s S i : ℝ) - 1) = (N2 S : ℝ) := by
        have ht : ∀ i ∈ S2 S, (s S i : ℝ) - 1 = 1 := by
          intro i hi; have hs2 : s S i = 2 := (Finset.mem_filter.mp hi).2; simp [hs2]; norm_num
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      rw [h1, h2, zero_add] at htot; linarith
    have hcomb : (3 / 2 : ℝ) * Sds S - (2 - (S.k : ℝ) / (4 * (n : ℝ))) * W S =
        ∑ i : Fin S.k, ((3 / (2 * (s S i : ℝ))) - (2 - (S.k : ℝ) / (4 * (n : ℝ)))) * (d S i) ^ 2 := by
      unfold Sds W
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hcomb, sum_split_S123 S]
    have hS1d : ∑ i ∈ S1 S,
        (3 / (2 * (s S i : ℝ)) - (2 - (S.k : ℝ) / (4 * (n : ℝ)))) * (d S i) ^ 2 =
        -(N1 S : ℝ) * (2 * (n : ℝ) - (S.k : ℝ)) / (4 * (n : ℝ)) := by
      have ht : ∀ i ∈ S1 S,
          (3 / (2 * (s S i : ℝ)) - (2 - (S.k : ℝ) / (4 * (n : ℝ)))) * (d S i) ^ 2 =
          -(2 * (n : ℝ) - (S.k : ℝ)) / (4 * (n : ℝ)) := by
        intro i hi
        have hs1 : s S i = 1 := (Finset.mem_filter.mp hi).2
        have hd1 : (d S i) ^ 2 = 1 := by
          rcases S1_mem_cases S hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [d, h1, h2]
        rw [hs1, hd1]
        field_simp [hn_pos.ne']; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_const, S1_card, nsmul_eq_mul]; ring
    have hS2d : ∑ i ∈ S2 S,
        (3 / (2 * (s S i : ℝ)) - (2 - (S.k : ℝ) / (4 * (n : ℝ)))) * (d S i) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun i hi => by have h := S2_mem_eq S hi; simp [d, h.1, h.2])
    have hS3d : (∑ j ∈ S3 S,
        (3 / (2 * (s S j : ℝ)) - (2 - (S.k : ℝ) / (4 * (n : ℝ)))) * (d S j) ^ 2) +
        (∑ j ∈ S3 S, theta (s S j) * (d S j) ^ 2) =
        ((S.k : ℝ) / (4 * (n : ℝ))) * (∑ j ∈ S3 S, (d S j) ^ 2) - C3456 S := by
      unfold C3456
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hs3 : 3 ≤ s S j := (Finset.mem_filter.mp hj).2
      unfold cCost; simp only [show ¬ (s S j ≤ 2) by omega, ↓reduceIte]; ring
    rw [hS1d, hS2d, add_zero, add_assoc, hS3d, h2nk]
    have hsplit_s1 : -(N1 S : ℝ) * ((N2 S : ℝ) + ∑ j ∈ S3 S, ((s S j : ℝ) - 1)) / (4 * (n : ℝ)) =
        -(N1 S : ℝ) * (N2 S : ℝ) / (4 * (n : ℝ)) -
        (N1 S : ℝ) * (∑ j ∈ S3 S, ((s S j : ℝ) - 1) / (4 * (n : ℝ))) := by
      rw [← Finset.sum_div]; ring
    linarith only [hsplit_s1]
  -- 5. Combine `S₁ × S₃` terms into `∑_{j ∈ S₃} (mL Ψ(a_j, b_j, n) + mR Ψ(b_j, a_j, n))`
  have hPsi_sum :
      (∑ j ∈ S3 S, ((mL S : ℝ) * (S.b j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j + 1) (S.b j)) +
        (mR S : ℝ) * (S.a j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j) (S.b j + 1)))) +
      (N1 S : ℝ) * ∑ j ∈ S3 S, ((1 / 2 : ℝ) * ((s S j : ℝ) - 1) ^ 2 *
        (1 / ((s S j : ℝ) + 1) - 1 / (2 * (n : ℝ)))) +
      D1 S * (∑ j ∈ S3 S, theta (s S j) * d S j) -
      (N1 S : ℝ) * (∑ j ∈ S3 S, ((s S j : ℝ) - 1) / (4 * (n : ℝ))) =
      ∑ j ∈ S3 S, ((mL S : ℝ) * Psi (S.a j) (S.b j) n + (mR S : ℝ) * Psi (S.b j) (S.a j) n) := by
    have hN1R : (N1 S : ℝ) = (mL S : ℝ) + (mR S : ℝ) := by exact_mod_cast N1_eq_mL_add_mR S
    rw [hN1R, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold Psi Psi_inf D1 s d
    rw [add_comm (S.b j) (S.a j), fFun_symm (S.b j) (S.a j), fFun_symm (S.b j + 1) (S.a j)]
    have hba1 : S.a j + (S.b j + 1) = S.a j + S.b j + 1 := by omega
    have hs1 : (S.a j : ℝ) + (S.b j : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hs1, hn_pos.ne']
    ring
  -- 6. Assemble all pieces
  have hA_split : A_term S =
      (∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S3 S ∧ p.2 ∈ S3 S),
        w S p.1 p.2 * (fFun (S.a p.1) (S.b p.1) + fFun (S.a p.2) (S.b p.2) -
          fFun (S.a p.1 + S.a p.2) (S.b p.1 + S.b p.2))) +
      (∑ p ∈ (pairs S.k).filter (fun p => p.1 ∈ S3 S ∧ p.2 ∈ S3 S),
        (theta (s S p.1) + theta (s S p.2)) * d S p.1 * d S p.2) := by
    unfold A_term; rw [Finset.sum_add_distrib]
  have hB_split : B_term S =
      (N2 S : ℝ) * ∑ j ∈ S3 S, (s S j : ℝ) * (fFun (S.a j) (S.b j) - fFun (S.a j + 1) (S.b j + 1)) +
      (N2 S : ℝ) * ∑ j ∈ S3 S, (1 / 2 : ℝ) * ((s S j : ℝ) - 2) ^ 2 *
        (1 / ((s S j : ℝ) + 2) - 1 / (2 * (n : ℝ))) := by
    unfold B_term; rw [Finset.sum_add_distrib, mul_add]
  have hC_eq : C_star S =
      -(N1 S : ℝ) * (N2 S : ℝ) * fFun 2 1 +
      (N1 S : ℝ) * (N2 S : ℝ) * (1 / 6 - 1 / (4 * (n : ℝ))) -
      (N1 S : ℝ) * (N2 S : ℝ) / (4 * (n : ℝ)) := by
    unfold C_star; rw [fFun_2_1]; ring
  unfold GAP D_star
  rw [hDF, hG, hA_split, hB_split, hC_eq]
  have hneg : -(N1 S : ℝ) * (N2 S : ℝ) / (4 * (n : ℝ)) =
      -((N1 S : ℝ) * (N2 S : ℝ) / (4 * (n : ℝ))) := by ring
  linarith only [hzero, hdiag, hPsi_sum, hneg]

/-! ### Lemma 2 (`A_term S ≥ 0` for all `S`) -/

private lemma lemma2_A0_pos {s1 s2 : ℝ} (h1 : 3 ≤ s1) (h2 : 3 ≤ s2)
    (hcase : 4 ≤ s1 ∨ 5 ≤ s2) :
    0 < (s1 * s2 / 2) * (gFun s1 - gFun (s1 + s2)) := by
  unfold gFun
  have hs1 : (0 : ℝ) < s1 := by linarith
  have hs2 : (0 : ℝ) < s2 := by linarith
  have hs12 : (0 : ℝ) < s1 + s2 := by linarith
  have h21 : (0 : ℝ) < 2 * s1 + 1 := by linarith
  have h212 : (0 : ℝ) < 2 * (s1 + s2) + 1 := by linarith
  have heq : (s1 * s2 / 2) * (16 * (s1 - 2) / (5 * s1 * (2 * s1 + 1)) -
      16 * (s1 + s2 - 2) / (5 * (s1 + s2) * (2 * (s1 + s2) + 1))) =
      16 * s2 ^ 2 * (s1 ^ 2 + s1 * s2 - 4 * s1 - 2 * s2 - 1) /
        (5 * (s1 + s2) * (2 * s1 + 1) * (2 * (s1 + s2) + 1)) := by
    field_simp [hs1.ne', hs2.ne', hs12.ne', h21.ne', h212.ne']; ring
  rw [heq]
  have hnum : 0 < s1 ^ 2 + s1 * s2 - 4 * s1 - 2 * s2 - 1 := by
    rcases hcase with h4 | h5
    · let u1 : ℝ := s1 - 4; let u2 : ℝ := s2 - 3
      have hu1 : 0 ≤ u1 := by linarith
      have hu2 : 0 ≤ u2 := by linarith
      have hrew : s1 ^ 2 + s1 * s2 - 4 * s1 - 2 * s2 - 1 =
          u1 ^ 2 + u1 * u2 + 7 * u1 + 2 * u2 + 5 := by simp [u1, u2]; ring
      rw [hrew]; positivity
    · let u1 : ℝ := s1 - 3; let u2 : ℝ := s2 - 5
      have hu1 : 0 ≤ u1 := by linarith
      have hu2 : 0 ≤ u2 := by linarith
      have hrew : s1 ^ 2 + s1 * s2 - 4 * s1 - 2 * s2 - 1 =
          u1 ^ 2 + u1 * u2 + 7 * u1 + u2 + 1 := by simp [u1, u2]; ring
      rw [hrew]; positivity
  positivity

private lemma add_nonneg_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := add_nonneg ha hb
private lemma mul_nonneg_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb
private lemma sq_nonneg_real (a : ℝ) : 0 ≤ a ^ 2 := sq_nonneg a
private lemma pow_nonneg_real {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ a ^ n := pow_nonneg ha n
private lemma zero_le_one_real : (0 : ℝ) ≤ 1 := zero_le_one
private lemma ofNat_nonneg_real (n : ℕ) [n.AtLeastTwo] : (0 : ℝ) ≤ OfNat.ofNat n := by
  rw [← Nat.cast_ofNat]; exact Nat.cast_nonneg n



private lemma lemma2_psd_clear {Ao Co Bo th s2 A C B dA dC dB den M1 M2 : ℝ}
    (hden : 0 < den)
    (hA : Ao * dA = A) (hC : Co * dC = C) (hB : (Bo - th - (2 - 3 / (2 * s2))) * dB = B)
    (hM1 : 4 * den = M1 * (dA * dC)) (hM2 : den = M2 * dB ^ 2)
    (hnonneg : 0 ≤ M1 * A * C - M2 * B ^ 2) :
    0 ≤ 4 * Ao * Co - (Bo - th - (2 - 3 / (2 * s2))) ^ 2 := by
  suffices h : 0 ≤ (4 * Ao * Co - (Bo - th - (2 - 3 / (2 * s2))) ^ 2) * den from
    nonneg_of_mul_nonneg_left h hden
  have h1 : 4 * Ao * Co * den = M1 * A * C := by
    calc 4 * Ao * Co * den = Ao * Co * (4 * den) := by ring
      _ = Ao * Co * (M1 * (dA * dC)) := by rw [hM1]
      _ = M1 * (Ao * dA) * (Co * dC) := by ring
      _ = M1 * A * C := by rw [hA, hC]
  have h2 : (Bo - th - (2 - 3 / (2 * s2))) ^ 2 * den = M2 * B ^ 2 := by
    calc (Bo - th - (2 - 3 / (2 * s2))) ^ 2 * den
        = (Bo - th - (2 - 3 / (2 * s2))) ^ 2 * (M2 * dB ^ 2) := by rw [hM2]
      _ = M2 * ((Bo - th - (2 - 3 / (2 * s2))) * dB) ^ 2 := by ring
      _ = M2 * B ^ 2 := by rw [hB]
  rw [sub_mul, h1, h2]
  exact hnonneg

private lemma lemma2_mul_A {s1 s2 : ℝ} (hp1 : s1 ≠ 0) (hp12 : s1 + s2 ≠ 0)
    (h21 : 2 * s1 + 1 ≠ 0) (h212 : 2 * (s1 + s2) + 1 ≠ 0) :
    ((s1 * s2 / 2) * (gFun s1 - gFun (s1 + s2))) *
      (5 * (s1 + s2) * (2 * s1 + 1) * (2 * (s1 + s2) + 1)) =
      16 * s2 ^ 2 * (s1 ^ 2 + s1 * s2 - 4 * s1 - 2 * s2 - 1) := by
  unfold gFun
  have hd1 : 5 * s1 * (2 * s1 + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp1) h21
  have hd2 : 5 * (s1 + s2) * (2 * (s1 + s2) + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hp12) h212
  rw [mul_sub, sub_mul]
  have ht1 : (s1 * s2 / 2) * (16 * (s1 - 2) / (5 * s1 * (2 * s1 + 1))) *
      (5 * (s1 + s2) * (2 * s1 + 1) * (2 * (s1 + s2) + 1)) =
      8 * s2 * (s1 - 2) * (s1 + s2) * (2 * (s1 + s2) + 1) := by
    rw [show (s1 * s2 / 2) * (16 * (s1 - 2) / (5 * s1 * (2 * s1 + 1))) *
      (5 * (s1 + s2) * (2 * s1 + 1) * (2 * (s1 + s2) + 1)) =
      (8 * s2 * (s1 - 2) * (s1 + s2) * (2 * (s1 + s2) + 1)) *
      ((5 * s1 * (2 * s1 + 1)) / (5 * s1 * (2 * s1 + 1))) by ring, div_self hd1, mul_one]
  have ht2 : (s1 * s2 / 2) * (16 * (s1 + s2 - 2) / (5 * (s1 + s2) * (2 * (s1 + s2) + 1))) *
      (5 * (s1 + s2) * (2 * s1 + 1) * (2 * (s1 + s2) + 1)) =
      8 * s1 * s2 * (s1 + s2 - 2) * (2 * s1 + 1) := by
    rw [show (s1 * s2 / 2) * (16 * (s1 + s2 - 2) / (5 * (s1 + s2) * (2 * (s1 + s2) + 1))) *
      (5 * (s1 + s2) * (2 * s1 + 1) * (2 * (s1 + s2) + 1)) =
      (8 * s1 * s2 * (s1 + s2 - 2) * (2 * s1 + 1)) *
      ((5 * (s1 + s2) * (2 * (s1 + s2) + 1)) / (5 * (s1 + s2) * (2 * (s1 + s2) + 1))) by ring,
      div_self hd2, mul_one]
  rw [ht1, ht2]; ring

private lemma lemma2_mul_B {s1 s2 th : ℝ} (hp2 : s2 ≠ 0) (hp12 : s1 + s2 ≠ 0)
    (h212 : 2 * (s1 + s2) + 1 ≠ 0) :
    (s1 * s2 * gFun (s1 + s2) - th - (2 - 3 / (2 * s2))) *
      (10 * s2 * (s1 + s2) * (2 * (s1 + s2) + 1)) =
      32 * s1 * s2 ^ 2 * (s1 + s2 - 2) -
      10 * (th + 2) * s2 * (s1 + s2) * (2 * (s1 + s2) + 1) +
      15 * (s1 + s2) * (2 * (s1 + s2) + 1) := by
  unfold gFun
  have hd1 : 5 * (s1 + s2) * (2 * (s1 + s2) + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hp12) h212
  have hd2 : 2 * s2 ≠ 0 := mul_ne_zero (by norm_num) hp2
  have ht1 : s1 * s2 * (16 * (s1 + s2 - 2) / (5 * (s1 + s2) * (2 * (s1 + s2) + 1))) *
      (10 * s2 * (s1 + s2) * (2 * (s1 + s2) + 1)) = 32 * s1 * s2 ^ 2 * (s1 + s2 - 2) := by
    rw [show s1 * s2 * (16 * (s1 + s2 - 2) / (5 * (s1 + s2) * (2 * (s1 + s2) + 1))) *
      (10 * s2 * (s1 + s2) * (2 * (s1 + s2) + 1)) =
      (32 * s1 * s2 ^ 2 * (s1 + s2 - 2)) *
      ((5 * (s1 + s2) * (2 * (s1 + s2) + 1)) / (5 * (s1 + s2) * (2 * (s1 + s2) + 1))) by ring,
      div_self hd1, mul_one]
  have ht2 : (3 / (2 * s2)) * (10 * s2 * (s1 + s2) * (2 * (s1 + s2) + 1)) =
      15 * (s1 + s2) * (2 * (s1 + s2) + 1) := by
    rw [show (3 / (2 * s2)) * (10 * s2 * (s1 + s2) * (2 * (s1 + s2) + 1)) =
      (15 * (s1 + s2) * (2 * (s1 + s2) + 1)) * ((2 * s2) / (2 * s2)) by ring,
      div_self hd2, mul_one]
  rw [sub_mul, sub_mul, sub_mul, ht1, ht2]; ring

private lemma lemma2_psd_ge7 {s1 s2 : ℝ} (h1 : 7 ≤ s1) (h2 : 7 ≤ s2) :
    let Ao := (s1 * s2 / 2) * (gFun s1 - gFun (s1 + s2))
    let Co := (s1 * s2 / 2) * (gFun s2 - gFun (s1 + s2))
    let Bo := s1 * s2 * gFun (s1 + s2)
    0 ≤ 4 * Ao * Co - (Bo - (2 - 3 / (2 * s1)) - (2 - 3 / (2 * s2))) ^ 2 := by
  intro Ao Co Bo
  let u1 : ℝ := s1 - 7
  let u2 : ℝ := s2 - 7
  have hu1 : 0 ≤ u1 := by linarith only [h1]
  have hu2 : 0 ≤ u2 := by linarith only [h2]
  have hs1 : s1 = u1 + 7 := by simp [u1]
  have hs2 : s2 = u2 + 7 := by simp [u2]
  have hp1 : (0 : ℝ) < s1 := by linarith only [h1]
  have hp2 : (0 : ℝ) < s2 := by linarith only [h2]
  have hp12 : (0 : ℝ) < s1 + s2 := by linarith only [h1, h2]
  have h21 : (0 : ℝ) < 2 * s1 + 1 := by linarith only [h1]
  have h22 : (0 : ℝ) < 2 * s2 + 1 := by linarith only [h2]
  have h212 : (0 : ℝ) < 2 * (s1 + s2) + 1 := by linarith only [h1, h2]
  let P1 : ℝ := s1 ^ 2 + s1 * s2 - 4 * s1 - 2 * s2 - 1
  let P2 : ℝ := s2 ^ 2 + s1 * s2 - 4 * s2 - 2 * s1 - 1
  let numB : ℝ :=
    32 * s1 ^ 3 * s2 ^ 2 - 80 * s1 ^ 3 * s2 + 30 * s1 ^ 3 +
    32 * s1 ^ 2 * s2 ^ 3 - 224 * s1 ^ 2 * s2 ^ 2 + 50 * s1 ^ 2 * s2 + 15 * s1 ^ 2 -
    80 * s1 * s2 ^ 3 + 50 * s1 * s2 ^ 2 + 30 * s1 * s2 + 30 * s2 ^ 3 + 15 * s2 ^ 2
  have hAo : Ao * (5 * (s1 + s2) * (2 * s1 + 1) * (2 * (s1 + s2) + 1)) = 16 * s2 ^ 2 * P1 :=
    lemma2_mul_A hp1.ne' hp12.ne' h21.ne' h212.ne'
  have hCo : Co * (5 * (s1 + s2) * (2 * s2 + 1) * (2 * (s1 + s2) + 1)) = 16 * s1 ^ 2 * P2 := by
    have h := lemma2_mul_A hp2.ne' (by linarith only [h1, h2] : s2 + s1 ≠ 0) h22.ne'
      (by linarith only [h1, h2] : 2 * (s2 + s1) + 1 ≠ 0)
    have hcomm : s2 + s1 = s1 + s2 := add_comm s2 s1
    rw [hcomm] at h
    calc Co * (5 * (s1 + s2) * (2 * s2 + 1) * (2 * (s1 + s2) + 1))
        = ((s2 * s1 / 2) * (gFun s2 - gFun (s1 + s2))) *
            (5 * (s1 + s2) * (2 * s2 + 1) * (2 * (s1 + s2) + 1)) := by simp only [Co]; ring
      _ = 16 * s1 ^ 2 * (s2 ^ 2 + s2 * s1 - 4 * s2 - 2 * s1 - 1) := h
      _ = 16 * s1 ^ 2 * P2 := by simp only [P2]; ring
  have hBterm : (Bo - (2 - 3 / (2 * s1)) - (2 - 3 / (2 * s2))) *
      (10 * s1 * s2 * (s1 + s2) * (2 * (s1 + s2) + 1)) = numB := by
    have hb := lemma2_mul_B (th := 2 - 3 / (2 * s1)) hp2.ne' hp12.ne' h212.ne'
    have hmul : (Bo - (2 - 3 / (2 * s1)) - (2 - 3 / (2 * s2))) *
        (10 * s1 * s2 * (s1 + s2) * (2 * (s1 + s2) + 1)) =
        s1 * ((Bo - (2 - 3 / (2 * s1)) - (2 - 3 / (2 * s2))) *
          (10 * s2 * (s1 + s2) * (2 * (s1 + s2) + 1))) := by ring
    rw [hmul, hb]
    have hd1 : 2 * s1 ≠ 0 := mul_ne_zero (by norm_num) hp1.ne'
    have hdiv : s1 * (10 * (2 - 3 / (2 * s1) + 2) * s2 * (s1 + s2) * (2 * (s1 + s2) + 1)) =
        (40 * s1 - 15) * s2 * (s1 + s2) * (2 * (s1 + s2) + 1) := by
      have ht : s1 * (3 / (2 * s1)) = (3 / 2 : ℝ) * ((2 * s1) / (2 * s1)) := by ring
      calc s1 * (10 * (2 - 3 / (2 * s1) + 2) * s2 * (s1 + s2) * (2 * (s1 + s2) + 1))
          = (40 * s1 - 10 * (s1 * (3 / (2 * s1)))) * s2 * (s1 + s2) * (2 * (s1 + s2) + 1) := by ring
        _ = (40 * s1 - 15) * s2 * (s1 + s2) * (2 * (s1 + s2) + 1) := by rw [ht, div_self hd1]; ring
    rw [mul_add, mul_sub, hdiv]; simp only [numB]; ring
  let den : ℝ := 100 * s1 ^ 2 * s2 ^ 2 * (s1 + s2) ^ 2 * (2 * s1 + 1) *
    (2 * s2 + 1) * (2 * (s1 + s2) + 1) ^ 2
  have hden : 0 < den := by positivity
  refine lemma2_psd_clear hden hAo hCo hBterm (M1 := 16 * s1 ^ 2 * s2 ^ 2)
    (M2 := (2 * s1 + 1) * (2 * s2 + 1)) (by simp only [den]; ring) (by simp only [den]; ring) ?_
  have hshift : 16 * s1 ^ 2 * s2 ^ 2 * (16 * s2 ^ 2 * P1) * (16 * s1 ^ 2 * P2) -
      (2 * s1 + 1) * (2 * s2 + 1) * numB ^ 2 =
      (16849160 * u2 ^ 7 + 1130922340 * u2 ^ 6 + 31541370750 * u2 ^ 5 +
        472669569175 * u2 ^ 4 + 4102949484200 * u2 ^ 3 + 20607740422920 * u2 ^ 2 +
        55396297100480 * u2 + 61364956802800) +
      u1 * (10704240 * u2 ^ 7 + 772745000 * u2 ^ 6 + 22950160980 * u2 ^ 5 +
        363036780870 * u2 ^ 4 + 3301940020060 * u2 ^ 3 + 17280918546360 * u2 ^ 2 +
        48231840002640 * u2 + 55396297100480) +
      u1 ^ 2 * (2529280 * u2 ^ 7 + 203512480 * u2 ^ 6 + 6600193240 * u2 ^ 5 +
        112139296780 * u2 ^ 4 + 1081123789660 * u2 ^ 3 + 5938904883850 * u2 ^ 2 +
        17280918546360 * u2 + 20607740422920) +
      u1 ^ 3 * (263680 * u2 ^ 7 + 25524480 * u2 ^ 6 + 947483280 * u2 ^ 5 +
        17810236920 * u2 ^ 4 + 185388952120 * u2 ^ 3 + 1081123789660 * u2 ^ 2 +
        3301940020060 * u2 + 4102949484200) +
      u1 ^ 4 * (10240 * u2 ^ 7 + 1489920 * u2 ^ 6 + 70091520 * u2 ^ 5 +
        1538452160 * u2 ^ 4 + 17810236920 * u2 ^ 3 + 112139296780 * u2 ^ 2 +
        363036780870 * u2 + 472669569175) +
      u1 ^ 5 * (30720 * u2 ^ 6 + 2452480 * u2 ^ 5 + 70091520 * u2 ^ 4 +
        947483280 * u2 ^ 3 + 6600193240 * u2 ^ 2 + 22950160980 * u2 + 31541370750) +
      u1 ^ 6 * (30720 * u2 ^ 5 + 1489920 * u2 ^ 4 + 25524480 * u2 ^ 3 +
        203512480 * u2 ^ 2 + 772745000 * u2 + 1130922340) +
      u1 ^ 7 * (10240 * u2 ^ 4 + 263680 * u2 ^ 3 + 2529280 * u2 ^ 2 +
        10704240 * u2 + 16849160) := by
    let a0 : ℝ := 20480 * (u2 + 7) ^ 4 * (u2 + 11) * (u2 ^ 2 + 17 * u2 + 55)
    let a1 : ℝ := 4096 * (u2 + 7) ^ 4 * (u2 ^ 3 + 39 * u2 ^ 2 + 424 * u2 + 1210)
    let a2 : ℝ := 4096 * (u2 + 7) ^ 4 * (2 * u2 ^ 2 + 39 * u2 + 140)
    let a3 : ℝ := 4096 * (u2 + 5) * (u2 + 7) ^ 4
    let b0 : ℝ := 1038 * u2 ^ 3 + 22163 * u2 ^ 2 + 132916 * u2 + 211484
    let b1 : ℝ := 368 * u2 ^ 3 + 9346 * u2 ^ 2 + 65718 * u2 + 132916
    let b2 : ℝ := 32 * u2 ^ 3 + 1120 * u2 ^ 2 + 9346 * u2 + 22163
    let b3 : ℝ := 32 * u2 ^ 2 + 368 * u2 + 1038
    let c : ℝ := 2 * u2 + 15
    have hA_eq : 16 * s1 ^ 2 * s2 ^ 2 * (16 * s2 ^ 2 * P1) * (16 * s1 ^ 2 * P2) =
        (2401 + 1372 * u1 + 294 * u1 ^ 2 + 28 * u1 ^ 3 + u1 ^ 4) *
          (a0 + a1 * u1 + a2 * u1 ^ 2 + a3 * u1 ^ 3) := by
      have h1' : s1 ^ 4 = 2401 + 1372 * u1 + 294 * u1 ^ 2 + 28 * u1 ^ 3 + u1 ^ 4 := by
        rw [hs1]; ring
      have h2' : 4096 * s2 ^ 4 * (P1 * P2) = a0 + a1 * u1 + a2 * u1 ^ 2 + a3 * u1 ^ 3 := by
        have hPP : P1 * P2 = 5 * (u2 + 11) * (u2 ^ 2 + 17 * u2 + 55) +
            (u2 ^ 3 + 39 * u2 ^ 2 + 424 * u2 + 1210) * u1 +
            (2 * u2 ^ 2 + 39 * u2 + 140) * u1 ^ 2 + (u2 + 5) * u1 ^ 3 := by
          simp only [P1, P2]; rw [hs1, hs2]; ring
        rw [hPP, hs2]; simp only [a0, a1, a2, a3]; ring
      calc 16 * s1 ^ 2 * s2 ^ 2 * (16 * s2 ^ 2 * P1) * (16 * s1 ^ 2 * P2)
          = s1 ^ 4 * (4096 * s2 ^ 4 * (P1 * P2)) := by ring
        _ = _ := by rw [h1', h2']
    have hB_eq : numB = b0 + b1 * u1 + b2 * u1 ^ 2 + b3 * u1 ^ 3 := by
      simp only [numB, b0, b1, b2, b3]; rw [hs1, hs2]; ring
    have h2s1 : 2 * s1 + 1 = 2 * u1 + 15 := by rw [hs1]; ring
    have h2s2 : 2 * s2 + 1 = c := by simp only [c]; rw [hs2]; ring
    rw [hA_eq, hB_eq, h2s1, h2s2]
    have hsym : (2401 + 1372 * u1 + 294 * u1 ^ 2 + 28 * u1 ^ 3 + u1 ^ 4) *
          (a0 + a1 * u1 + a2 * u1 ^ 2 + a3 * u1 ^ 3) -
        (2 * u1 + 15) * c * (b0 + b1 * u1 + b2 * u1 ^ 2 + b3 * u1 ^ 3) ^ 2 =
        (2401 * a0 - 15 * c * b0 ^ 2) +
        u1 * (2401 * a1 + 1372 * a0 - c * (2 * b0 ^ 2 + 30 * b0 * b1)) +
        u1 ^ 2 * (2401 * a2 + 1372 * a1 + 294 * a0 - c * (4 * b0 * b1 + 15 * (b1 ^ 2 + 2 * b0 * b2))) +
        u1 ^ 3 * (2401 * a3 + 1372 * a2 + 294 * a1 + 28 * a0 -
          c * (2 * (b1 ^ 2 + 2 * b0 * b2) + 30 * (b0 * b3 + b1 * b2))) +
        u1 ^ 4 * (1372 * a3 + 294 * a2 + 28 * a1 + a0 -
          c * (4 * (b0 * b3 + b1 * b2) + 15 * (b2 ^ 2 + 2 * b1 * b3))) +
        u1 ^ 5 * (294 * a3 + 28 * a2 + a1 - c * (2 * (b2 ^ 2 + 2 * b1 * b3) + 30 * b2 * b3)) +
        u1 ^ 6 * (28 * a3 + a2 - c * (4 * b2 * b3 + 15 * b3 ^ 2)) +
        u1 ^ 7 * (a3 - 2 * c * b3 ^ 2) := by ring
    rw [hsym]
    have hc0 : 2401 * a0 - 15 * c * b0 ^ 2 =
        16849160 * u2 ^ 7 + 1130922340 * u2 ^ 6 + 31541370750 * u2 ^ 5 +
        472669569175 * u2 ^ 4 + 4102949484200 * u2 ^ 3 + 20607740422920 * u2 ^ 2 +
        55396297100480 * u2 + 61364956802800 := by simp only [a0, b0, c]; ring
    have hc1 : 2401 * a1 + 1372 * a0 - c * (2 * b0 ^ 2 + 30 * b0 * b1) =
        10704240 * u2 ^ 7 + 772745000 * u2 ^ 6 + 22950160980 * u2 ^ 5 +
        363036780870 * u2 ^ 4 + 3301940020060 * u2 ^ 3 + 17280918546360 * u2 ^ 2 +
        48231840002640 * u2 + 55396297100480 := by simp only [a0, a1, b0, b1, c]; ring
    have hc2 : 2401 * a2 + 1372 * a1 + 294 * a0 - c * (4 * b0 * b1 + 15 * (b1 ^ 2 + 2 * b0 * b2)) =
        2529280 * u2 ^ 7 + 203512480 * u2 ^ 6 + 6600193240 * u2 ^ 5 +
        112139296780 * u2 ^ 4 + 1081123789660 * u2 ^ 3 + 5938904883850 * u2 ^ 2 +
        17280918546360 * u2 + 20607740422920 := by simp only [a0, a1, a2, b0, b1, b2, c]; ring
    have hc3 : 2401 * a3 + 1372 * a2 + 294 * a1 + 28 * a0 -
        c * (2 * (b1 ^ 2 + 2 * b0 * b2) + 30 * (b0 * b3 + b1 * b2)) =
        263680 * u2 ^ 7 + 25524480 * u2 ^ 6 + 947483280 * u2 ^ 5 +
        17810236920 * u2 ^ 4 + 185388952120 * u2 ^ 3 + 1081123789660 * u2 ^ 2 +
        3301940020060 * u2 + 4102949484200 := by simp only [a0, a1, a2, a3, b0, b1, b2, b3, c]; ring
    have hc4 : 1372 * a3 + 294 * a2 + 28 * a1 + a0 -
        c * (4 * (b0 * b3 + b1 * b2) + 15 * (b2 ^ 2 + 2 * b1 * b3)) =
        10240 * u2 ^ 7 + 1489920 * u2 ^ 6 + 70091520 * u2 ^ 5 +
        1538452160 * u2 ^ 4 + 17810236920 * u2 ^ 3 + 112139296780 * u2 ^ 2 +
        363036780870 * u2 + 472669569175 := by simp only [a0, a1, a2, a3, b0, b1, b2, b3, c]; ring
    have hc5 : 294 * a3 + 28 * a2 + a1 - c * (2 * (b2 ^ 2 + 2 * b1 * b3) + 30 * b2 * b3) =
        30720 * u2 ^ 6 + 2452480 * u2 ^ 5 + 70091520 * u2 ^ 4 +
        947483280 * u2 ^ 3 + 6600193240 * u2 ^ 2 + 22950160980 * u2 + 31541370750 := by
      simp only [a1, a2, a3, b1, b2, b3, c]; ring
    have hc6 : 28 * a3 + a2 - c * (4 * b2 * b3 + 15 * b3 ^ 2) =
        30720 * u2 ^ 5 + 1489920 * u2 ^ 4 + 25524480 * u2 ^ 3 +
        203512480 * u2 ^ 2 + 772745000 * u2 + 1130922340 := by simp only [a2, a3, b2, b3, c]; ring
    have hc7 : a3 - 2 * c * b3 ^ 2 =
        10240 * u2 ^ 4 + 263680 * u2 ^ 3 + 2529280 * u2 ^ 2 + 10704240 * u2 + 16849160 := by
      simp only [a3, b3, c]; ring
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  rw [hshift]
  (repeat (first | with_reducible assumption | with_reducible apply add_nonneg_real | with_reducible exact sq_nonneg_real _ | with_reducible apply pow_nonneg_real | with_reducible apply mul_nonneg_real | with_reducible exact ofNat_nonneg_real _))

private lemma lemma2_psd_small_ge7 (s1 : ℕ) (h1a : 3 ≤ s1) (h1b : s1 ≤ 6)
    {s2 : ℝ} (h2 : 7 ≤ s2) :
    let s1R : ℝ := (s1 : ℝ)
    let Ao := (s1R * s2 / 2) * (gFun s1R - gFun (s1R + s2))
    let Co := (s1R * s2 / 2) * (gFun s2 - gFun (s1R + s2))
    let Bo := s1R * s2 * gFun (s1R + s2)
    0 ≤ 4 * Ao * Co - (Bo - theta s1 - (2 - 3 / (2 * s2))) ^ 2 := by
  intro s1R Ao Co Bo
  let u2 : ℝ := s2 - 7
  have hu2 : 0 ≤ u2 := by linarith only [h2]
  have hs2 : s2 = u2 + 7 := by simp [u2]
  have hs1R_pos : (0 : ℝ) < s1R := by
    have : (3 : ℝ) ≤ (s1 : ℝ) := by exact_mod_cast h1a
    linarith only [this]
  have hp2 : (0 : ℝ) < s2 := by linarith only [h2]
  have hp12 : (0 : ℝ) < s1R + s2 := by linarith only [hs1R_pos, hp2]
  have h21 : (0 : ℝ) < 2 * s1R + 1 := by linarith only [hs1R_pos]
  have h22 : (0 : ℝ) < 2 * s2 + 1 := by linarith only [h2]
  have h212 : (0 : ℝ) < 2 * (s1R + s2) + 1 := by linarith only [hp12]
  have hA := lemma2_mul_A hs1R_pos.ne' hp12.ne' h21.ne' h212.ne'
  have hC : Co * (5 * (s1R + s2) * (2 * s2 + 1) * (2 * (s1R + s2) + 1)) =
      16 * s1R ^ 2 * (s2 ^ 2 + s1R * s2 - 4 * s2 - 2 * s1R - 1) := by
    have h := lemma2_mul_A hp2.ne' (by linarith only [hp12] : s2 + s1R ≠ 0) h22.ne'
      (by linarith only [hp12] : 2 * (s2 + s1R) + 1 ≠ 0)
    rw [add_comm s2 s1R] at h
    calc Co * (5 * (s1R + s2) * (2 * s2 + 1) * (2 * (s1R + s2) + 1))
        = ((s2 * s1R / 2) * (gFun s2 - gFun (s1R + s2))) *
            (5 * (s1R + s2) * (2 * s2 + 1) * (2 * (s1R + s2) + 1)) := by simp only [Co]; ring
      _ = 16 * s1R ^ 2 * (s2 ^ 2 + s2 * s1R - 4 * s2 - 2 * s1R - 1) := h
      _ = 16 * s1R ^ 2 * (s2 ^ 2 + s1R * s2 - 4 * s2 - 2 * s1R - 1) := by ring
  have hB := lemma2_mul_B (th := theta s1) hp2.ne' hp12.ne' h212.ne'
  let den : ℝ := 100 * s2 ^ 2 * (s1R + s2) ^ 2 * (2 * s1R + 1) *
    (2 * s2 + 1) * (2 * (s1R + s2) + 1) ^ 2
  have hden : 0 < den := by positivity
  refine lemma2_psd_clear hden hA hC hB (M1 := 16 * s2 ^ 2)
    (M2 := (2 * s1R + 1) * (2 * s2 + 1)) (by simp only [den]; ring) (by simp only [den]; ring) ?_
  have hcases : s1 = 3 ∨ s1 = 4 ∨ s1 = 5 ∨ s1 = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hp1 : s1R ^ 2 + s1R * s2 - 4 * s1R - 2 * s2 - 1 = u2 + 3 := by
      simp only [s1R]; push_cast; rw [hs2]; ring
    have hp2 : s2 ^ 2 + s1R * s2 - 4 * s2 - 2 * s1R - 1 = u2 ^ 2 + 13 * u2 + 35 := by
      simp only [s1R]; push_cast; rw [hs2]; ring
    have hnb : 32 * s1R * s2 ^ 2 * (s1R + s2 - 2) -
        10 * (theta 3 + 2) * s2 * (s1R + s2) * (2 * (s1R + s2) + 1) +
        15 * (s1R + s2) * (2 * (s1R + s2) + 1) =
        (1 / 5 : ℝ) * (208 * u2 ^ 3 + 3230 * u2 ^ 2 + 12763 * u2 + 3990) := by
      simp only [s1R, theta]; push_cast; rw [hs2]; ring
    rw [hp1, hp2, hnb]
    have hc : 16 * s2 ^ 2 * (16 * s2 ^ 2 * (u2 + 3)) * (16 * s1R ^ 2 * (u2 ^ 2 + 13 * u2 + 35)) -
        (2 * s1R + 1) * (2 * s2 + 1) *
          ((1 / 5 : ℝ) * (208 * u2 ^ 3 + 3230 * u2 ^ 2 + 12763 * u2 + 3990)) ^ 2 =
        (1 / 25 : ℝ) * (315904 * u2 ^ 7 + 17196160 * u2 ^ 6 + 390546888 * u2 ^ 5 +
          4775498980 * u2 ^ 4 + 33730758334 * u2 ^ 3 + 136185995295 * u2 ^ 2 +
          285593055300 * u2 + 230668357500) := by
      simp only [s1R]; push_cast; rw [hs2]; ring
    rw [hc]; exact mul_nonneg (by norm_num) (by (repeat (first | with_reducible assumption | with_reducible apply add_nonneg_real | with_reducible exact sq_nonneg_real _ | with_reducible apply pow_nonneg_real | with_reducible apply mul_nonneg_real | with_reducible exact ofNat_nonneg_real _)))
  · have hp1 : s1R ^ 2 + s1R * s2 - 4 * s1R - 2 * s2 - 1 = 2 * u2 + 13 := by
      simp only [s1R]; push_cast; rw [hs2]; ring
    have hp2 : s2 ^ 2 + s1R * s2 - 4 * s2 - 2 * s1R - 1 = u2 ^ 2 + 14 * u2 + 40 := by
      simp only [s1R]; push_cast; rw [hs2]; ring
    have hnb : 32 * s1R * s2 ^ 2 * (s1R + s2 - 2) -
        10 * (theta 4 + 2) * s2 * (s1R + s2) * (2 * (s1R + s2) + 1) +
        15 * (s1R + s2) * (2 * (s1R + s2) + 1) =
        64 * u2 ^ 3 + 1086 * u2 ^ 2 + 4899 * u2 + 3571 := by
      simp only [s1R, theta]; push_cast; rw [hs2]; ring
    rw [hp1, hp2, hnb]
    have hc : 16 * s2 ^ 2 * (16 * s2 ^ 2 * (2 * u2 + 13)) * (16 * s1R ^ 2 * (u2 ^ 2 + 14 * u2 + 40)) -
        (2 * s1R + 1) * (2 * s2 + 1) * (64 * u2 ^ 3 + 1086 * u2 ^ 2 + 4899 * u2 + 3571) ^ 2 =
        57344 * u2 ^ 7 + 3301888 * u2 ^ 6 + 79658424 * u2 ^ 5 + 1041020476 * u2 ^ 4 +
        7933739018 * u2 ^ 3 + 35111494161 * u2 ^ 2 + 83029205504 * u2 + 80101481185 := by
      simp only [s1R]; push_cast; rw [hs2]; ring
    rw [hc]; (repeat (first | with_reducible assumption | with_reducible apply add_nonneg_real | with_reducible exact sq_nonneg_real _ | with_reducible apply pow_nonneg_real | with_reducible apply mul_nonneg_real | with_reducible exact ofNat_nonneg_real _))
  · have hp1 : s1R ^ 2 + s1R * s2 - 4 * s1R - 2 * s2 - 1 = 3 * u2 + 25 := by
      simp only [s1R]; push_cast; rw [hs2]; ring
    have hp2 : s2 ^ 2 + s1R * s2 - 4 * s2 - 2 * s1R - 1 = u2 ^ 2 + 15 * u2 + 45 := by
      simp only [s1R]; push_cast; rw [hs2]; ring
    have hnb : 32 * s1R * s2 ^ 2 * (s1R + s2 - 2) -
        10 * (theta 5 + 2) * s2 * (s1R + s2) * (2 * (s1R + s2) + 1) +
        15 * (s1R + s2) * (2 * (s1R + s2) + 1) =
        (1 / 2 : ℝ) * (178 * u2 ^ 3 + 3267 * u2 ^ 2 + 16297 * u2 + 16700) := by
      simp only [s1R, theta]; push_cast; rw [hs2]; ring
    rw [hp1, hp2, hnb]
    have hc : 16 * s2 ^ 2 * (16 * s2 ^ 2 * (3 * u2 + 25)) * (16 * s1R ^ 2 * (u2 ^ 2 + 15 * u2 + 45)) -
        (2 * s1R + 1) * (2 * s2 + 1) *
          ((1 / 2 : ℝ) * (178 * u2 ^ 3 + 3267 * u2 ^ 2 + 16297 * u2 + 16700)) ^ 2 =
        (1 / 4 : ℝ) * (531752 * u2 ^ 7 + 32263396 * u2 ^ 6 + 818625158 * u2 ^ 5 +
          11233535579 * u2 ^ 4 + 89811619932 * u2 ^ 3 + 417119796915 * u2 ^ 2 +
          1037828549000 * u2 + 1060363950000) := by
      simp only [s1R]; push_cast; rw [hs2]; ring
    rw [hc]; exact mul_nonneg (by norm_num) (by (repeat (first | with_reducible assumption | with_reducible apply add_nonneg_real | with_reducible exact sq_nonneg_real _ | with_reducible apply pow_nonneg_real | with_reducible apply mul_nonneg_real | with_reducible exact ofNat_nonneg_real _)))
  · have hp1 : s1R ^ 2 + s1R * s2 - 4 * s1R - 2 * s2 - 1 = 4 * u2 + 39 := by
      simp only [s1R]; push_cast; rw [hs2]; ring
    have hp2 : s2 ^ 2 + s1R * s2 - 4 * s2 - 2 * s1R - 1 = u2 ^ 2 + 16 * u2 + 50 := by
      simp only [s1R]; push_cast; rw [hs2]; ring
    have hnb : 32 * s1R * s2 ^ 2 * (s1R + s2 - 2) -
        10 * (theta 6 + 2) * s2 * (s1R + s2) * (2 * (s1R + s2) + 1) +
        15 * (s1R + s2) * (2 * (s1R + s2) + 1) =
        120 * u2 ^ 3 + 2418 * u2 ^ 2 + 13779 * u2 + 20301 := by
      simp only [s1R, theta]; push_cast; rw [hs2]; ring
    rw [hp1, hp2, hnb]
    have hc : 16 * s2 ^ 2 * (16 * s2 ^ 2 * (4 * u2 + 39)) * (16 * s1R ^ 2 * (u2 ^ 2 + 16 * u2 + 50)) -
        (2 * s1R + 1) * (2 * s2 + 1) * (120 * u2 ^ 3 + 2418 * u2 ^ 2 + 13779 * u2 + 20301) ^ 2 =
        215424 * u2 ^ 7 + 13806720 * u2 ^ 6 + 369016920 * u2 ^ 5 + 5319982188 * u2 ^ 4 +
        44594350074 * u2 ^ 3 + 216993030813 * u2 ^ 2 + 566425159308 * u2 + 610016152005 := by
      simp only [s1R]; push_cast; rw [hs2]; ring
    rw [hc]; (repeat (first | with_reducible assumption | with_reducible apply add_nonneg_real | with_reducible exact sq_nonneg_real _ | with_reducible apply pow_nonneg_real | with_reducible apply mul_nonneg_real | with_reducible exact ofNat_nonneg_real _))

/-- **Lemma 2 (`S₃ × S₃` pairwise inequality)**: for any two bipartite-valid components with `s₁, s₂ ≥ 3`. -/
lemma lemma2_pair_nonneg (a1 b1 a2 b2 : ℕ)
    (hs1 : 3 ≤ a1 + b1) (hs2 : 3 ≤ a2 + b2)
    (hv1 : 1 ≤ a1 ∧ 1 ≤ b1) (hv2 : 1 ≤ a2 ∧ 1 ≤ b2) :
    let s1 := a1 + b1
    let s2 := a2 + b2
    let d1 : ℝ := (a1 : ℝ) - b1
    let d2 : ℝ := (a2 : ℝ) - b2
    let w12 : ℝ := (a1 : ℝ) * b2 + (b1 : ℝ) * a2
    0 ≤ w12 * (fFun a1 b1 + fFun a2 b2 - fFun (a1 + a2) (b1 + b2)) +
      (theta s1 + theta s2) * d1 * d2 := by
  suffices hord : ∀ (x1 y1 x2 y2 : ℕ), 3 ≤ x1 + y1 → 3 ≤ x2 + y2 → x1 + y1 ≤ x2 + y2 →
      (1 ≤ x1 ∧ 1 ≤ y1) → (1 ≤ x2 ∧ 1 ≤ y2) →
      0 ≤ ((x1 : ℝ) * y2 + (y1 : ℝ) * x2) *
          (fFun x1 y1 + fFun x2 y2 - fFun (x1 + x2) (y1 + y2)) +
        (theta (x1 + y1) + theta (x2 + y2)) * ((x1 : ℝ) - y1) * ((x2 : ℝ) - y2) by
    rcases le_total (a1 + b1) (a2 + b2) with hle | hle
    · exact hord a1 b1 a2 b2 hs1 hs2 hle hv1 hv2
    · have h := hord a2 b2 a1 b1 hs2 hs1 hle hv2 hv1
      have hcomm : ((a1 : ℝ) * b2 + (b1 : ℝ) * a2) *
          (fFun a1 b1 + fFun a2 b2 - fFun (a1 + a2) (b1 + b2)) +
        (theta (a1 + b1) + theta (a2 + b2)) * ((a1 : ℝ) - b1) * ((a2 : ℝ) - b2) =
        ((a2 : ℝ) * b1 + (b2 : ℝ) * a1) *
          (fFun a2 b2 + fFun a1 b1 - fFun (a2 + a1) (b2 + b1)) +
        (theta (a2 + b2) + theta (a1 + b1)) * ((a2 : ℝ) - b2) * ((a1 : ℝ) - b1) := by
        rw [add_comm a1 a2, add_comm b1 b2]; ring
      linarith
  intro x1 y1 x2 y2 h1 h2 hle h1v h2v
  set s1 := x1 + y1
  set s2 := x2 + y2
  let d1 : ℝ := (x1 : ℝ) - y1
  let d2 : ℝ := (x2 : ℝ) - y2
  let w12 : ℝ := (x1 : ℝ) * y2 + (y1 : ℝ) * x2
  -- Handle `(3, 3)` and `(3, 4)` directly (using simultaneous swap symmetry `(x, y) ↦ (y, x)`)
  have hswap_symm : ∀ (a b c d : ℕ),
      ((a : ℝ) * d + (b : ℝ) * c) * (fFun a b + fFun c d - fFun (a + c) (b + d)) +
        (theta (a + b) + theta (c + d)) * ((a : ℝ) - b) * ((c : ℝ) - d) =
      ((b : ℝ) * c + (a : ℝ) * d) * (fFun b a + fFun d c - fFun (b + d) (a + c)) +
        (theta (b + a) + theta (d + c)) * ((b : ℝ) - a) * ((d : ℝ) - c) := by
    intro a b c d
    rw [fFun_symm a b, fFun_symm c d, fFun_symm (a + c) (b + d), add_comm a b, add_comm c d]; ring
  by_cases h33 : s1 = 3 ∧ s2 = 3
  · have h21 : ∀ x2 y2 : ℕ, (x2 = 2 ∧ y2 = 1) ∨ (x2 = 1 ∧ y2 = 2) →
        0 ≤ ((2 : ℝ) * y2 + (1 : ℝ) * x2) * (fFun 2 1 + fFun x2 y2 - fFun (2 + x2) (1 + y2)) +
          (theta (2 + 1) + theta (x2 + y2)) * ((2 : ℝ) - 1) * ((x2 : ℝ) - y2) := by
      rintro x2 y2 (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (simp only [fFun, gFun, theta]; norm_num)
    have hc1 : (x1 = 2 ∧ y1 = 1) ∨ (x1 = 1 ∧ y1 = 2) := by omega
    have hc2 : (x2 = 2 ∧ y2 = 1) ∨ (x2 = 1 ∧ y2 = 2) := by omega
    rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using h21 x2 y2 hc2
    · rw [hswap_symm]; simpa using h21 y2 x2 (by omega)
  by_cases h34 : s1 = 3 ∧ s2 = 4
  · have h21 : ∀ x2 y2 : ℕ, (x2 = 3 ∧ y2 = 1) ∨ (x2 = 2 ∧ y2 = 2) ∨ (x2 = 1 ∧ y2 = 3) →
        0 ≤ ((2 : ℝ) * y2 + (1 : ℝ) * x2) * (fFun 2 1 + fFun x2 y2 - fFun (2 + x2) (1 + y2)) +
          (theta (2 + 1) + theta (x2 + y2)) * ((2 : ℝ) - 1) * ((x2 : ℝ) - y2) := by
      rintro x2 y2 (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (simp only [fFun, gFun, theta]; norm_num)
    have hc1 : (x1 = 2 ∧ y1 = 1) ∨ (x1 = 1 ∧ y1 = 2) := by omega
    have hc2 : (x2 = 3 ∧ y2 = 1) ∨ (x2 = 2 ∧ y2 = 2) ∨ (x2 = 1 ∧ y2 = 3) := by omega
    rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using h21 x2 y2 hc2
    · rw [hswap_symm]; simpa using h21 y2 x2 (by omega)
  -- Remaining pairs: `4 ≤ s1 ∨ 5 ≤ s2` and `4 ≤ s2`
  have hcaseA : 4 ≤ s1 ∨ 5 ≤ s2 := by omega
  have hcaseC : 4 ≤ s2 := by omega
  have hs1R : (3 : ℝ) ≤ (s1 : ℝ) := by exact_mod_cast h1
  have hs2R : (3 : ℝ) ≤ (s2 : ℝ) := by exact_mod_cast h2
  have hs12_ge3 : 3 ≤ (x1 + x2) + (y1 + y2) := by omega
  have hf1 : fFun x1 y1 = gFun (s1 : ℝ) * d1 ^ 2 := by
    rw [fFun_of_ge_three h1]
  have hf2 : fFun x2 y2 = gFun (s2 : ℝ) * d2 ^ 2 := by
    rw [fFun_of_ge_three h2]
  have hf12 : fFun (x1 + x2) (y1 + y2) = gFun ((s1 : ℝ) + (s2 : ℝ)) * (d1 + d2) ^ 2 := by
    rw [fFun_of_ge_three hs12_ge3]
    have hsum : (((x1 + x2) + (y1 + y2) : ℕ) : ℝ) = (s1 : ℝ) + (s2 : ℝ) := by
      simp only [s1, s2]; push_cast; ring
    rw [hsum]
    have hd : ((x1 + x2 : ℕ) : ℝ) - ((y1 + y2 : ℕ) : ℝ) = d1 + d2 := by
      simp only [d1, d2]; push_cast; ring
    rw [hd]
  let Ao : ℝ := ((s1 : ℝ) * (s2 : ℝ) / 2) * (gFun (s1 : ℝ) - gFun ((s1 : ℝ) + (s2 : ℝ)))
  let Co : ℝ := ((s1 : ℝ) * (s2 : ℝ) / 2) * (gFun (s2 : ℝ) - gFun ((s1 : ℝ) + (s2 : ℝ)))
  let Bo : ℝ := (s1 : ℝ) * (s2 : ℝ) * gFun ((s1 : ℝ) + (s2 : ℝ))
  have hAo_pos : 0 < Ao := by
    refine lemma2_A0_pos hs1R hs2R ?_
    rcases hcaseA with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have hCo_pos : 0 < Co := by
    have h := lemma2_A0_pos hs2R hs1R (Or.inl (by exact_mod_cast hcaseC))
    have heq : Co = ((s2 : ℝ) * (s1 : ℝ) / 2) * (gFun (s2 : ℝ) - gFun ((s2 : ℝ) + (s1 : ℝ))) := by
      simp only [Co]; rw [add_comm (s2 : ℝ) (s1 : ℝ)]; ring
    linarith
  have hBo_pos : 0 < Bo := by
    simp only [Bo, gFun]
    have h1' : (0 : ℝ) < (s1 : ℝ) := by linarith
    have h2' : (0 : ℝ) < (s2 : ℝ) := by linarith
    have h3' : (0 : ℝ) < (s1 : ℝ) + (s2 : ℝ) - 2 := by linarith
    have h4' : (0 : ℝ) < 2 * ((s1 : ℝ) + (s2 : ℝ)) + 1 := by linarith
    positivity
  have hth_nonneg : 0 ≤ theta s1 + theta s2 := by
    have ht1 : ∀ k : ℕ, 0 ≤ theta k := by
      intro k
      by_cases hk : 7 ≤ k
      · rw [theta_of_ge_seven hk]
        have hkR : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hpos : (0 : ℝ) < 2 * (k : ℝ) := by linarith
        rw [sub_nonneg, div_le_iff₀ hpos]; linarith
      · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [theta]; norm_num)
    linarith [ht1 s1, ht1 s2]
  have hpsd : 0 ≤ 4 * Ao * Co - (Bo - theta s1 - theta s2) ^ 2 := by
    by_cases hs1_7 : 7 ≤ s1
    · have hs2_7 : 7 ≤ s2 := by omega
      rw [theta_of_ge_seven hs1_7, theta_of_ge_seven hs2_7]
      exact lemma2_psd_ge7 (by exact_mod_cast hs1_7) (by exact_mod_cast hs2_7)
    · by_cases hs2_7 : 7 ≤ s2
      · rw [theta_of_ge_seven hs2_7]
        exact lemma2_psd_small_ge7 s1 h1 (by omega) (by exact_mod_cast hs2_7)
      · have hp_cases :
            (s1 = 3 ∧ s2 = 5) ∨ (s1 = 3 ∧ s2 = 6) ∨
            (s1 = 4 ∧ s2 = 4) ∨ (s1 = 4 ∧ s2 = 5) ∨ (s1 = 4 ∧ s2 = 6) ∨
            (s1 = 5 ∧ s2 = 5) ∨ (s1 = 5 ∧ s2 = 6) ∨ (s1 = 6 ∧ s2 = 6) := by
          have hs1_c : s1 = 3 ∨ s1 = 4 ∨ s1 = 5 ∨ s1 = 6 := by omega
          rcases hs1_c with h | h | h | h
          · have : s2 = 5 ∨ s2 = 6 := by omega
            rcases this with h' | h' <;> simp [h, h']
          · have : s2 = 4 ∨ s2 = 5 ∨ s2 = 6 := by omega
            rcases this with h' | h' | h' <;> simp [h, h']
          · have : s2 = 5 ∨ s2 = 6 := by omega
            rcases this with h' | h' <;> simp [h, h']
          · have : s2 = 6 := by omega
            simp [h, this]
        have hg3 : gFun 3 = 16 / 105 := by unfold gFun; norm_num
        have hg4 : gFun 4 = 8 / 45 := by unfold gFun; norm_num
        have hg5 : gFun 5 = 48 / 275 := by unfold gFun; norm_num
        have hg6 : gFun 6 = 32 / 195 := by unfold gFun; norm_num
        have hg8 : gFun 8 = 12 / 85 := by unfold gFun; norm_num
        have hg9 : gFun 9 = 112 / 855 := by unfold gFun; norm_num
        have hg10 : gFun 10 = 64 / 525 := by unfold gFun; norm_num
        have hg11 : gFun 11 = 144 / 1265 := by unfold gFun; norm_num
        have hg12 : gFun 12 = 8 / 75 := by unfold gFun; norm_num
        rcases hp_cases with ⟨hs1e, hs2e⟩ | ⟨hs1e, hs2e⟩ | ⟨hs1e, hs2e⟩ | ⟨hs1e, hs2e⟩ |
          ⟨hs1e, hs2e⟩ | ⟨hs1e, hs2e⟩ | ⟨hs1e, hs2e⟩ | ⟨hs1e, hs2e⟩
        · simp only [Ao, Co, Bo, hs1e, hs2e, theta]; push_cast
          rw [show (3 : ℝ) + 5 = 8 by norm_num, hg3, hg5, hg8]; norm_num
        · simp only [Ao, Co, Bo, hs1e, hs2e, theta]; push_cast
          rw [show (3 : ℝ) + 6 = 9 by norm_num, hg3, hg6, hg9]; norm_num
        · simp only [Ao, Co, Bo, hs1e, hs2e, theta]; push_cast
          rw [show (4 : ℝ) + 4 = 8 by norm_num, hg4, hg8]; norm_num
        · simp only [Ao, Co, Bo, hs1e, hs2e, theta]; push_cast
          rw [show (4 : ℝ) + 5 = 9 by norm_num, hg4, hg5, hg9]; norm_num
        · simp only [Ao, Co, Bo, hs1e, hs2e, theta]; push_cast
          rw [show (4 : ℝ) + 6 = 10 by norm_num, hg4, hg6, hg10]; norm_num
        · simp only [Ao, Co, Bo, hs1e, hs2e, theta]; push_cast
          rw [show (5 : ℝ) + 5 = 10 by norm_num, hg5, hg10]; norm_num
        · simp only [Ao, Co, Bo, hs1e, hs2e, theta]; push_cast
          rw [show (5 : ℝ) + 6 = 11 by norm_num, hg5, hg6, hg11]; norm_num
        · simp only [Ao, Co, Bo, hs1e, hs2e, theta]; push_cast
          rw [show (6 : ℝ) + 6 = 12 by norm_num, hg6, hg12]; norm_num
  have hQ_nonneg : 0 ≤ Ao * d1 ^ 2 - (Bo - theta s1 - theta s2) * d1 * d2 + Co * d2 ^ 2 := by
    have hid : 4 * Ao * (Ao * d1 ^ 2 - (Bo - theta s1 - theta s2) * d1 * d2 + Co * d2 ^ 2) =
        (2 * Ao * d1 - (Bo - theta s1 - theta s2) * d2) ^ 2 +
          (4 * Ao * Co - (Bo - theta s1 - theta s2) ^ 2) * d2 ^ 2 := by ring
    have hrhs : 0 ≤ (2 * Ao * d1 - (Bo - theta s1 - theta s2) * d2) ^ 2 +
        (4 * Ao * Co - (Bo - theta s1 - theta s2) ^ 2) * d2 ^ 2 := by
      have h1' : 0 ≤ (2 * Ao * d1 - (Bo - theta s1 - theta s2) * d2) ^ 2 := sq_nonneg _
      have h2' : 0 ≤ (4 * Ao * Co - (Bo - theta s1 - theta s2) ^ 2) * d2 ^ 2 :=
        mul_nonneg hpsd (sq_nonneg _)
      linarith
    have hmul : 0 ≤ 4 * Ao * (Ao * d1 ^ 2 - (Bo - theta s1 - theta s2) * d1 * d2 + Co * d2 ^ 2) := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul (by linarith)
  set Δf := fFun x1 y1 + fFun x2 y2 - fFun (x1 + x2) (y1 + y2)
  have hhalf_df : ((s1 : ℝ) * (s2 : ℝ) / 2) * Δf = Ao * d1 ^ 2 - Bo * d1 * d2 + Co * d2 ^ 2 := by
    simp only [Δf, hf1, hf2, hf12, Ao, Bo, Co]; ring
  have hw_eq : w12 = ((s1 : ℝ) * (s2 : ℝ) - d1 * d2) / 2 := by
    simp only [w12, s1, s2, d1, d2]; push_cast; ring
  have hw_nonneg : 0 ≤ w12 := by simp only [w12]; positivity
  by_cases hsign : d1 * d2 ≤ 0
  · have hdf_nonneg : 0 ≤ Δf := by
      have h1' : 0 ≤ Ao * d1 ^ 2 - Bo * d1 * d2 + Co * d2 ^ 2 := by
        have hA : 0 ≤ Ao * d1 ^ 2 := mul_nonneg hAo_pos.le (sq_nonneg _)
        have hC : 0 ≤ Co * d2 ^ 2 := mul_nonneg hCo_pos.le (sq_nonneg _)
        have hB : 0 ≤ -Bo * d1 * d2 := by
          rw [show -Bo * d1 * d2 = Bo * -(d1 * d2) by ring]
          exact mul_nonneg hBo_pos.le (neg_nonneg.mpr hsign)
        linarith only [hA, hB, hC]
      have hpos : (0 : ℝ) < (s1 : ℝ) * (s2 : ℝ) / 2 := by positivity
      exact nonneg_of_mul_nonneg_right (by linarith only [hhalf_df, h1']) hpos
    have hw_ge : (s1 : ℝ) * (s2 : ℝ) / 2 ≤ w12 := by rw [hw_eq]; linarith only [hsign]
    have hmul : ((s1 : ℝ) * (s2 : ℝ) / 2) * Δf ≤ w12 * Δf := mul_le_mul_of_nonneg_right hw_ge hdf_nonneg
    linarith only [hmul, hhalf_df, hQ_nonneg]
  · push Not at hsign
    by_cases hdf : 0 ≤ Δf
    · have h1' : 0 ≤ w12 * Δf := mul_nonneg hw_nonneg hdf
      have h2' : 0 ≤ (theta s1 + theta s2) * d1 * d2 := by
        rw [mul_assoc]; exact mul_nonneg hth_nonneg hsign.le
      linarith only [h1', h2']
    · push Not at hdf
      have hw_lt : w12 ≤ (s1 : ℝ) * (s2 : ℝ) / 2 := by rw [hw_eq]; linarith only [hsign]
      have hmul : ((s1 : ℝ) * (s2 : ℝ) / 2) * Δf ≤ w12 * Δf :=
        mul_le_mul_of_nonpos_right hw_lt hdf.le
      linarith only [hmul, hhalf_df, hQ_nonneg]

/-- **Lemma 2**: `A_term S ≥ 0` for every bipartite-valid state `S`. -/
theorem lemma2_A_term_nonneg {n : ℕ} (S : BipState n n) : 0 ≤ A_term S := by
  unfold A_term
  refine Finset.sum_nonneg (fun p hp => ?_)
  have h1 : 3 ≤ s S p.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.1).2
  have h2 : 3 ≤ s S p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.2).2
  have hv1 := S.bip_valid p.1 (by unfold s at h1; omega)
  have hv2 := S.bip_valid p.2 (by unfold s at h2; omega)
  have h := lemma2_pair_nonneg (S.a p.1) (S.b p.1) (S.a p.2) (S.b p.2) h1 h2 hv1 hv2
  simpa only [w_eq_real, s, d] using h

/-! ### Lemma 3 (`B_term S ≥ 0` for all `n ≥ 8`) -/

/-- Exact pairwise identity for `S₂ × S₃` interaction in Lemma 3. -/
lemma lemma3_pair_nonneg {n a b : ℕ} (hn : 8 ≤ n) (hs3 : 3 ≤ a + b)
    (hs_le : a + b + 2 ≤ 2 * n) (hv : 1 ≤ a ∧ 1 ≤ b) :
    0 ≤ ((a + b : ℕ) : ℝ) * (fFun a b - fFun (a + 1) (b + 1)) +
      (1 / 2 : ℝ) * (((a + b : ℕ) : ℝ) - 2) ^ 2 *
        (1 / (((a + b : ℕ) : ℝ) + 2) - 1 / (2 * (n : ℝ))) := by
  set s0 := a + b
  set sR : ℝ := (s0 : ℝ)
  set dR : ℝ := (a : ℝ) - (b : ℝ)
  have hsR3 : (3 : ℝ) ≤ sR := by change (3 : ℝ) ≤ (s0 : ℝ); exact_mod_cast hs3
  have hnR8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hleR : sR + 2 ≤ 2 * (n : ℝ) := by
    change (s0 : ℝ) + 2 ≤ 2 * (n : ℝ); exact_mod_cast hs_le
  have hf1 : fFun a b = gFun sR * dR ^ 2 := by rw [fFun_of_ge_three hs3]
  have hf2 : fFun (a + 1) (b + 1) = gFun (sR + 2) * dR ^ 2 := by
    rw [fFun_of_ge_three (by omega)]
    have hs' : (((a + 1) + (b + 1) : ℕ) : ℝ) = sR + 2 := by simp only [sR, s0]; push_cast; ring
    have hd' : ((a + 1 : ℕ) : ℝ) - ((b + 1 : ℕ) : ℝ) = dR := by simp only [dR]; push_cast; ring
    rw [hs', hd']
  have hdiff : sR * (fFun a b - fFun (a + 1) (b + 1)) =
      64 * dR ^ 2 * (sR ^ 2 - 2 * sR - 5) / (5 * (sR + 2) * (2 * sR + 1) * (2 * sR + 5)) := by
    rw [hf1, hf2]
    unfold gFun
    field_simp [(by linarith : sR ≠ 0), (by linarith : sR + 2 ≠ 0),
      (by linarith : 2 * sR + 1 ≠ 0), (by linarith : 2 * (sR + 2) + 1 ≠ 0)]
    ring
  rw [hdiff]
  by_cases hs4 : 4 ≤ s0
  · have hsR4 : (4 : ℝ) ≤ sR := by change (4 : ℝ) ≤ (s0 : ℝ); exact_mod_cast hs4
    have hpoly : 0 ≤ sR ^ 2 - 2 * sR - 5 := by
      have hrew : sR ^ 2 - 2 * sR - 5 = (sR - 4) ^ 2 + 6 * (sR - 4) + 3 := by ring
      rw [hrew]
      have hsub : 0 ≤ sR - 4 := by linarith
      positivity
    have hterm1 : 0 ≤ 64 * dR ^ 2 * (sR ^ 2 - 2 * sR - 5) /
        (5 * (sR + 2) * (2 * sR + 1) * (2 * sR + 5)) := by positivity
    have hterm2 : 0 ≤ (1 / 2 : ℝ) * (sR - 2) ^ 2 * (1 / (sR + 2) - 1 / (2 * (n : ℝ))) := by
      have hinv := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < sR + 2) hleR
      have : 0 ≤ 1 / (sR + 2) - 1 / (2 * (n : ℝ)) := by linarith
      positivity
    linarith
  · have hs_eq3 : s0 = 3 := by omega
    have hab : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by omega
    have hd_sq : dR ^ 2 = 1 := by
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (simp [dR, ha, hb]; norm_num)
    have hsR_eq3 : sR = 3 := by change (s0 : ℝ) = 3; exact_mod_cast hs_eq3
    rw [hsR_eq3, hd_sq]
    have hinv : 1 / (2 * (n : ℝ)) ≤ 1 / 16 := by
      apply one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith

/-- **Lemma 3**: `B_term S ≥ 0` for all `n ≥ 8` and every `S : BipState n n`. -/
theorem lemma3_B_term_nonneg {n : ℕ} (hn : 8 ≤ n) (S : BipState n n) : 0 ≤ B_term S := by
  unfold B_term
  by_cases hN2 : N2 S = 0
  · simp [hN2]
  · refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j hj => ?_))
    have hs3 : 3 ≤ s S j := (Finset.mem_filter.mp hj).2
    have hnonempty : (S2 S).Nonempty := Finset.card_pos.mp (by unfold N2 at hN2; omega)
    rcases hnonempty with ⟨i2, hi2⟩
    have hs2 : s S i2 = 2 := (Finset.mem_filter.mp hi2).2
    have hne : i2 ≠ j := by intro heq; subst heq; omega
    have hsum_le : s S j + 2 ≤ 2 * n := by
      have hsub : ({i2, j} : Finset (Fin S.k)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun r => s S r)
      rw [Finset.sum_pair hne, sum_s_nat, hs2] at hle
      omega
    exact lemma3_pair_nonneg hn hs3 hsum_le (S.bip_valid j (by unfold s at hs3; omega))

/-! ### Lemma 4 (`Ψ_{++}(a, b, n) ≥ 0` for `3 ≤ a + b ≤ 3 n / 2` and `n ≥ 17`) -/

private lemma lemma4_psi_inf_ge7 {a b : ℕ} (hs7 : 7 ≤ a + b) (hv : 1 ≤ a ∧ 1 ≤ b) :
    (47 / 100 : ℝ) * ((a + b : ℕ) : ℝ) - 13 / 5 ≤ Psi_inf a b := by
  set s0 := a + b
  set sR : ℝ := (s0 : ℝ)
  set dR : ℝ := (a : ℝ) - (b : ℝ)
  have hsR7 : (7 : ℝ) ≤ sR := by change (7 : ℝ) ≤ (s0 : ℝ); exact_mod_cast hs7
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hv.1
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hv.2
  have ha_eq : (a : ℝ) = (sR + dR) / 2 := by simp only [sR, s0, dR]; push_cast; ring
  have hb_eq : (b : ℝ) = (sR - dR) / 2 := by simp only [sR, s0, dR]; push_cast; ring
  have hd_le : dR ≤ sR - 2 := by simp only [sR, s0, dR]; push_cast; linarith
  have hden : (0 : ℝ) < 100 * sR * (sR + 1) * (2 * sR + 1) * (2 * sR + 3) := by positivity
  suffices hnum : 0 ≤ (Psi_inf a b - ((47 / 100 : ℝ) * sR - 13 / 5)) *
      (100 * sR * (sR + 1) * (2 * sR + 1) * (2 * sR + 3)) by
    have := nonneg_of_mul_nonneg_left hnum hden
    linarith
  let c3 : ℝ := -32 * (sR ^ 2 - 3 * sR - 3)
  let c2 : ℝ := 32 * sR * (sR - 2) * (3 * sR + 2)
  let c1 : ℝ := (2 * sR + 1) * (8 * sR ^ 3 + 118 * sR ^ 2 - 31 * sR - 45)
  let c0_10 : ℝ := 3 * sR * (2 * sR + 1) * (2 * sR ^ 3 + 25 * sR ^ 2 + 373 * sR + 310)
  have hclear : (Psi_inf a b - ((47 / 100 : ℝ) * sR - 13 / 5)) *
      (100 * sR * (sR + 1) * (2 * sR + 1) * (2 * sR + 3)) =
      10 * c3 * dR ^ 3 + 10 * c2 * dR ^ 2 + 10 * c1 * dR + c0_10 := by
    unfold Psi_inf
    rw [fFun_of_ge_three (by omega), fFun_of_ge_three (by omega), theta_of_ge_seven hs7]
    have hs1 : (((a + 1) + b : ℕ) : ℝ) = sR + 1 := by simp only [sR, s0]; push_cast; ring
    have hd1 : ((a + 1 : ℕ) : ℝ) - (b : ℝ) = dR + 1 := by simp only [dR]; push_cast; ring
    change ((b : ℝ) * (gFun sR * dR ^ 2 - gFun (((a + 1) + b : ℕ) : ℝ) *
      (((a + 1 : ℕ) : ℝ) - (b : ℝ)) ^ 2) + (sR - 1) ^ 2 / (2 * (sR + 1)) +
      (2 - 3 / (2 * sR)) * dR - (47 / 100 * sR - 13 / 5)) *
      (100 * sR * (sR + 1) * (2 * sR + 1) * (2 * sR + 3)) = _
    rw [hs1, hd1, hb_eq]
    unfold gFun
    set M := 100 * sR * (sR + 1) * (2 * sR + 1) * (2 * sR + 3)
    have hS0 : sR ≠ 0 := by linarith only [hsR7]
    have hS1 : sR + 1 ≠ 0 := by linarith only [hsR7]
    have h2S1 : 2 * sR + 1 ≠ 0 := by linarith only [hsR7]
    have h2S3 : 2 * sR + 3 ≠ 0 := by linarith only [hsR7]
    have h1 : (sR - dR) / 2 * (16 * (sR - 2) / (5 * sR * (2 * sR + 1)) * dR ^ 2) * M =
        160 * (sR - dR) * (sR - 2) * (sR + 1) * (2 * sR + 3) * dR ^ 2 := by
      have hd : 5 * sR * (2 * sR + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hS0) h2S1
      rw [show (sR - dR) / 2 * (16 * (sR - 2) / (5 * sR * (2 * sR + 1)) * dR ^ 2) * M =
        (160 * (sR - dR) * (sR - 2) * (sR + 1) * (2 * sR + 3) * dR ^ 2) *
        ((5 * sR * (2 * sR + 1)) / (5 * sR * (2 * sR + 1))) by simp only [M]; ring, div_self hd, mul_one]
    have h2 : (sR - dR) / 2 * (16 * (sR + 1 - 2) / (5 * (sR + 1) * (2 * (sR + 1) + 1)) * (dR + 1) ^ 2) * M =
        160 * (sR - dR) * (sR - 1) * sR * (2 * sR + 1) * (dR + 1) ^ 2 := by
      have hd : 5 * (sR + 1) * (2 * sR + 3) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hS1) h2S3
      rw [show 2 * (sR + 1) + 1 = 2 * sR + 3 by ring, show sR + 1 - 2 = sR - 1 by ring,
        show (sR - dR) / 2 * (16 * (sR - 1) / (5 * (sR + 1) * (2 * sR + 3)) * (dR + 1) ^ 2) * M =
        (160 * (sR - dR) * (sR - 1) * sR * (2 * sR + 1) * (dR + 1) ^ 2) *
        ((5 * (sR + 1) * (2 * sR + 3)) / (5 * (sR + 1) * (2 * sR + 3))) by simp only [M]; ring,
        div_self hd, mul_one]
    have h3 : (sR - 1) ^ 2 / (2 * (sR + 1)) * M =
        50 * sR * (2 * sR + 1) * (2 * sR + 3) * (sR - 1) ^ 2 := by
      have hd : 2 * (sR + 1) ≠ 0 := mul_ne_zero (by norm_num) hS1
      rw [show (sR - 1) ^ 2 / (2 * (sR + 1)) * M =
        (50 * sR * (2 * sR + 1) * (2 * sR + 3) * (sR - 1) ^ 2) *
        ((2 * (sR + 1)) / (2 * (sR + 1))) by simp only [M]; ring, div_self hd, mul_one]
    have h4 : (2 - 3 / (2 * sR)) * dR * M =
        50 * (4 * sR - 3) * (sR + 1) * (2 * sR + 1) * (2 * sR + 3) * dR := by
      have hd : 2 * sR ≠ 0 := mul_ne_zero (by norm_num) hS0
      rw [sub_mul, sub_mul,
        show 3 / (2 * sR) * dR * M =
        (150 * (sR + 1) * (2 * sR + 1) * (2 * sR + 3) * dR) * ((2 * sR) / (2 * sR)) by
          simp only [M]; ring, div_self hd, mul_one]
      simp only [M]; ring
    have h5 : (47 / 100 * sR - 13 / 5) * M =
        (47 * sR - 260) * sR * (sR + 1) * (2 * sR + 1) * (2 * sR + 3) := by
      simp only [M]; ring
    rw [sub_mul, add_mul, add_mul, mul_sub, sub_mul, h1, h2, h3, h4, h5]
    simp only [c3, c2, c1, c0_10]
    ring
  rw [hclear]
  let u : ℝ := sR - 7
  have hu : 0 ≤ u := by linarith
  have hs_u : sR = u + 7 := by simp [u]
  have hc3_neg : c3 < 0 := by
    have : -c3 = 32 * u ^ 2 + 352 * u + 800 := by simp only [c3]; rw [hs_u]; ring
    linarith [show 0 < 32 * u ^ 2 + 352 * u + 800 by positivity]
  have hc2_u : c2 = 96 * u ^ 3 + 1888 * u ^ 2 + 12192 * u + 25760 := by
    simp only [c2]; rw [hs_u]; ring
  have hc2_pos : 0 < c2 := by rw [hc2_u]; positivity
  have hc1_u : c1 = 16 * u ^ 4 + 692 * u ^ 3 + 9884 * u ^ 2 + 58483 * u + 123960 := by
    simp only [c1]; rw [hs_u]; ring
  have hc1_nonneg : 0 ≤ c1 := by rw [hc1_u]; (repeat (first | with_reducible assumption | with_reducible apply add_nonneg_real | with_reducible exact sq_nonneg_real _ | with_reducible apply pow_nonneg_real | with_reducible apply mul_nonneg_real | with_reducible exact ofNat_nonneg_real _))
  have hc0_u : c0_10 = 12 * u ^ 5 + 576 * u ^ 4 + 12561 * u ^ 3 + 138576 * u ^ 2 +
      740739 * u + 1522080 := by simp only [c0_10]; rw [hs_u]; ring
  have hc0_nonneg : 0 ≤ c0_10 := by rw [hc0_u]; (repeat (first | with_reducible assumption | with_reducible apply add_nonneg_real | with_reducible exact sq_nonneg_real _ | with_reducible apply pow_nonneg_real | with_reducible apply mul_nonneg_real | with_reducible exact ofNat_nonneg_real _))
  by_cases hd_nonneg : 0 ≤ dR
  · have hcomb_nonneg : 0 ≤ c3 * (sR - 2) + c2 := by
      have : c3 * (sR - 2) + c2 = 64 * u ^ 3 + 1376 * u ^ 2 + 9632 * u + 21760 := by
        simp only [c3, c2]; rw [hs_u]; ring
      rw [this]; (repeat (first | with_reducible assumption | with_reducible apply add_nonneg_real | with_reducible exact sq_nonneg_real _ | with_reducible apply pow_nonneg_real | with_reducible apply mul_nonneg_real | with_reducible exact ofNat_nonneg_real _))
    have h1 : 10 * (c3 * (sR - 2) + c2) * dR ^ 2 ≤ 10 * c3 * dR ^ 3 + 10 * c2 * dR ^ 2 := by
      have hsub : 10 * c3 * dR ^ 3 + 10 * c2 * dR ^ 2 - 10 * (c3 * (sR - 2) + c2) * dR ^ 2 =
          10 * (-c3) * ((sR - 2) - dR) * dR ^ 2 := by ring
      have hpos : 0 ≤ 10 * (-c3) * ((sR - 2) - dR) * dR ^ 2 := by
        have h1' : 0 ≤ -c3 := by linarith only [hc3_neg]
        have h2' : 0 ≤ (sR - 2) - dR := by linarith only [hd_le]
        (repeat (first | with_reducible assumption | with_reducible exact sq_nonneg_real _ | with_reducible apply mul_nonneg_real | with_reducible exact ofNat_nonneg_real _))
      linarith only [hsub, hpos]
    have h2 : 0 ≤ 10 * (c3 * (sR - 2) + c2) * dR ^ 2 := by (repeat (first | with_reducible assumption | with_reducible exact sq_nonneg_real _ | with_reducible apply mul_nonneg_real | with_reducible exact ofNat_nonneg_real _))
    have h3 : 0 ≤ 10 * c1 * dR := by (repeat (first | with_reducible assumption | with_reducible apply mul_nonneg_real | with_reducible exact ofNat_nonneg_real _))
    linarith only [h1, h2, h3, hc0_nonneg]
  · push Not at hd_nonneg
    have hcub : 0 ≤ 10 * c3 * dR ^ 3 := by
      have hd3 : dR ^ 3 ≤ 0 := by
        rw [show dR ^ 3 = dR ^ 2 * dR by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hd_nonneg.le
      nlinarith only [hc3_neg, hd3]
    have hdisc : 0 ≤ 4 * c2 * c0_10 - 10 * c1 ^ 2 := by
      have : 4 * c2 * c0_10 - 10 * c1 ^ 2 =
          2048 * u ^ 8 + 90368 * u ^ 7 + 1807072 * u ^ 6 + 21891584 * u ^ 5 +
          176889136 * u ^ 4 + 954373616 * u ^ 3 + 3190953062 * u ^ 2 +
          5563490400 * u + 3174307200 := by
        rw [hc2_u, hc1_u, hc0_u]; ring
      rw [this]; (repeat (first | with_reducible assumption | with_reducible apply add_nonneg_real | with_reducible exact sq_nonneg_real _ | with_reducible apply pow_nonneg_real | with_reducible apply mul_nonneg_real | with_reducible exact ofNat_nonneg_real _))
    have hquad : 0 ≤ 10 * c2 * dR ^ 2 + 10 * c1 * dR + c0_10 := by
      have hid : 40 * c2 * (10 * c2 * dR ^ 2 + 10 * c1 * dR + c0_10) =
          (20 * c2 * dR + 10 * c1) ^ 2 + 10 * (4 * c2 * c0_10 - 10 * c1 ^ 2) := by ring
      have hrhs : 0 ≤ (20 * c2 * dR + 10 * c1) ^ 2 + 10 * (4 * c2 * c0_10 - 10 * c1 ^ 2) := by
        have := sq_nonneg (20 * c2 * dR + 10 * c1); linarith
      exact nonneg_of_mul_nonneg_right (by linarith) (by linarith : 0 < 40 * c2)
    linarith

private lemma nat_pair_3_to_6 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h3 : 3 ≤ a + b) (h6 : a + b ≤ 6) :
    (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨
    (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
    (a = 4 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨
    (a = 5 ∧ b = 1) ∨ (a = 4 ∧ b = 2) ∨ (a = 3 ∧ b = 3) ∨ (a = 2 ∧ b = 4) ∨ (a = 1 ∧ b = 5) := by
  have ha5 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases ha5 with rfl | rfl | rfl | rfl | rfl
  · have hb5 : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
    rcases hb5 with rfl | rfl | rfl | rfl <;> simp
  · have hb4 : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases hb4 with rfl | rfl | rfl | rfl <;> simp
  · have hb3 : b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases hb3 with rfl | rfl | rfl <;> simp
  · have hb2 : b = 1 ∨ b = 2 := by omega
    rcases hb2 with rfl | rfl <;> simp
  · have hb1 : b = 1 := by omega
    subst hb1; simp

private lemma lemma4_lin_ok {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {n : ℕ} (hn : 17 ≤ n)
    (h0 : 0 ≤ Psi_inf a b - (((a + b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - 1) -
      ((a : ℝ) - (b : ℝ)) ^ 2) / 68) :
    0 ≤ Psi_pp a b n := by
  have hnR : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h1 : 0 ≤ ((a + b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - 1) - ((a : ℝ) - (b : ℝ)) ^ 2 := by
    push_cast; nlinarith only [ha1, hb1]
  unfold Psi_pp gammaB
  have hinv : (((a + b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - 1) - ((a : ℝ) - (b : ℝ)) ^ 2) / (4 * (n : ℝ)) ≤
      (((a + b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - 1) - ((a : ℝ) - (b : ℝ)) ^ 2) / 68 :=
    div_le_div_of_nonneg_left h1 (by norm_num) (by linarith only [hnR])
  have h2 : 0 ≤ (17 / 20 : ℝ) * ((a : ℝ) * (b : ℝ)) / (n : ℝ) ^ 2 := by positivity
  linarith only [h0, hinv, h2]

private lemma lemma4_shift17_ok {c0 c1 c2 n : ℝ} (hn : 17 ≤ n)
    (ha : 0 ≤ c0) (hb : 0 ≤ 34 * c0 - c1 / 4) (hc : 0 ≤ 289 * c0 - 17 * c1 / 4 + c2) :
    0 ≤ c0 - c1 / (4 * n) + c2 / n ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by linarith only [hn]
  have hpos : (0 : ℝ) < n ^ 2 := by positivity
  suffices h : 0 ≤ (c0 - c1 / (4 * n) + c2 / n ^ 2) * n ^ 2 from nonneg_of_mul_nonneg_left h hpos
  have hid : (c0 - c1 / (4 * n) + c2 / n ^ 2) * n ^ 2 =
      c0 * (n - 17) ^ 2 + (34 * c0 - c1 / 4) * (n - 17) + (289 * c0 - 17 * c1 / 4 + c2) := by
    have h1 : (c1 / (4 * n)) * n ^ 2 = (c1 / 4) * n * (n / n) := by ring
    have h2 : (c2 / n ^ 2) * n ^ 2 = c2 * (n ^ 2 / n ^ 2) := by ring
    rw [add_mul, sub_mul, h1, h2, div_self hn_pos.ne', div_self hpos.ne']; ring
  rw [hid]
  have hu : 0 ≤ n - 17 := by linarith only [hn]
  positivity

/-- **Lemma 4**: `Ψ_{++}(a, b, n) ≥ 0` for all `n ≥ 17` and bipartite-valid `(a, b)` with
`3 ≤ a + b ≤ 3 n / 2`. -/
theorem lemma4_psi_pp_nonneg {n a b : ℕ} (hn : 17 ≤ n) (hs3 : 3 ≤ a + b)
    (hs_ub : 2 * (a + b) ≤ 3 * n) (hv : 1 ≤ a ∧ 1 ≤ b) :
    0 ≤ Psi_pp a b n := by
  have hnR17 : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  by_cases hs7 : 7 ≤ a + b
  · have hinf := lemma4_psi_inf_ge7 hs7 hv
    set sR : ℝ := ((a + b : ℕ) : ℝ)
    have hsR7 : (7 : ℝ) ≤ sR := by change (7 : ℝ) ≤ ((a + b : ℕ) : ℝ); exact_mod_cast hs7
    have hsRub : sR ≤ (3 / 2 : ℝ) * (n : ℝ) := by
      have hcast : (2 : ℝ) * sR ≤ 3 * (n : ℝ) := by
        change (2 : ℝ) * ((a + b : ℕ) : ℝ) ≤ 3 * (n : ℝ); exact_mod_cast hs_ub
      linarith
    have hQ47 : 0 ≤ (47 / 100 : ℝ) * sR - 13 / 5 - sR * (sR - 1) / (4 * (n : ℝ)) := by
      have hconc : (47 / 100 : ℝ) * sR - 13 / 5 - sR * (sR - 1) / (4 * (n : ℝ)) =
          ((3 / 2 * (n : ℝ) - sR) * (69 / 100 - 21 / (2 * (n : ℝ))) +
            (sR - 7) * (57 / 400 * (n : ℝ) - 89 / 40)) / (3 / 2 * (n : ℝ) - 7) +
          (sR - 7) * (3 / 2 * (n : ℝ) - sR) / (4 * (n : ℝ)) := by
        have hden1 : (3 / 2 : ℝ) * (n : ℝ) - 7 ≠ 0 := by linarith
        have hden2 : (4 : ℝ) * (n : ℝ) ≠ 0 := by linarith
        have h2n : (2 : ℝ) * (n : ℝ) ≠ 0 := by linarith
        apply mul_right_cancel₀ (mul_ne_zero hden1 hden2)
        have h1 : (sR * (sR - 1) / (4 * (n : ℝ))) * (((3 / 2 : ℝ) * (n : ℝ) - 7) * (4 * (n : ℝ))) =
            sR * (sR - 1) * ((3 / 2 : ℝ) * (n : ℝ) - 7) := by
          rw [show sR * (sR - 1) / (4 * (n : ℝ)) * (((3 / 2 : ℝ) * (n : ℝ) - 7) * (4 * (n : ℝ))) =
            sR * (sR - 1) * ((3 / 2 : ℝ) * (n : ℝ) - 7) * ((4 * (n : ℝ)) / (4 * (n : ℝ))) by ring,
            div_self hden2]; ring
        have h2 : (((3 / 2 * (n : ℝ) - sR) * (69 / 100 - 21 / (2 * (n : ℝ))) +
            (sR - 7) * (57 / 400 * (n : ℝ) - 89 / 40)) / (3 / 2 * (n : ℝ) - 7)) *
            (((3 / 2 : ℝ) * (n : ℝ) - 7) * (4 * (n : ℝ))) =
            (3 / 2 * (n : ℝ) - sR) * (69 / 100 * (4 * (n : ℝ)) - 42) +
            (sR - 7) * (57 / 400 * (n : ℝ) - 89 / 40) * (4 * (n : ℝ)) := by
          have hinner : (69 / 100 - 21 / (2 * (n : ℝ))) * (4 * (n : ℝ)) =
              69 / 100 * (4 * (n : ℝ)) - 42 := by
            rw [sub_mul, show (21 / (2 * (n : ℝ))) * (4 * (n : ℝ)) =
              42 * ((2 * (n : ℝ)) / (2 * (n : ℝ))) by ring, div_self h2n]; ring
          rw [show (((3 / 2 * (n : ℝ) - sR) * (69 / 100 - 21 / (2 * (n : ℝ))) +
            (sR - 7) * (57 / 400 * (n : ℝ) - 89 / 40)) / (3 / 2 * (n : ℝ) - 7)) *
            (((3 / 2 : ℝ) * (n : ℝ) - 7) * (4 * (n : ℝ))) =
            (((3 / 2 * (n : ℝ) - sR) * (69 / 100 - 21 / (2 * (n : ℝ))) +
            (sR - 7) * (57 / 400 * (n : ℝ) - 89 / 40)) * (4 * (n : ℝ))) *
            ((3 / 2 * (n : ℝ) - 7) / (3 / 2 * (n : ℝ) - 7)) by ring, div_self hden1, mul_one,
            add_mul, mul_assoc, hinner]
        have h3 : ((sR - 7) * (3 / 2 * (n : ℝ) - sR) / (4 * (n : ℝ))) *
            (((3 / 2 : ℝ) * (n : ℝ) - 7) * (4 * (n : ℝ))) =
            (sR - 7) * (3 / 2 * (n : ℝ) - sR) * ((3 / 2 : ℝ) * (n : ℝ) - 7) := by
          rw [show ((sR - 7) * (3 / 2 * (n : ℝ) - sR) / (4 * (n : ℝ))) *
            (((3 / 2 : ℝ) * (n : ℝ) - 7) * (4 * (n : ℝ))) =
            (sR - 7) * (3 / 2 * (n : ℝ) - sR) * ((3 / 2 : ℝ) * (n : ℝ) - 7) *
            ((4 * (n : ℝ)) / (4 * (n : ℝ))) by ring, div_self hden2]; ring
        rw [sub_mul, add_mul, h1, h2, h3]; ring
      rw [hconc]
      have h1 : 0 ≤ 3 / 2 * (n : ℝ) - sR := by linarith
      have h2 : 0 ≤ sR - 7 := by linarith
      have h3 : 0 < 3 / 2 * (n : ℝ) - 7 := by linarith
      have h4 : 0 ≤ 69 / 100 - 21 / (2 * (n : ℝ)) := by
        rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith
      have h5 : 0 ≤ 57 / 400 * (n : ℝ) - 89 / 40 := by linarith
      positivity
    unfold Psi_pp gammaB
    have hrem : 0 ≤ ((a : ℝ) - (b : ℝ)) ^ 2 / (4 * (n : ℝ)) +
        (17 / 20 : ℝ) * ((a : ℝ) * (b : ℝ)) / (n : ℝ) ^ 2 := by positivity
    have hsplit : Psi_inf a b - (sR * (sR - 1) - ((a : ℝ) - (b : ℝ)) ^ 2) / (4 * (n : ℝ)) +
        (17 / 20 : ℝ) * ((a : ℝ) * (b : ℝ)) / (n : ℝ) ^ 2 =
        (Psi_inf a b - sR * (sR - 1) / (4 * (n : ℝ))) +
        (((a : ℝ) - (b : ℝ)) ^ 2 / (4 * (n : ℝ)) +
          (17 / 20 : ℝ) * ((a : ℝ) * (b : ℝ)) / (n : ℝ) ^ 2) := by ring
    change 0 ≤ Psi_inf a b - (sR * (sR - 1) - ((a : ℝ) - (b : ℝ)) ^ 2) / (4 * (n : ℝ)) +
        (17 / 20 : ℝ) * ((a : ℝ) * (b : ℝ)) / (n : ℝ) ^ 2
    rw [hsplit]
    linarith
  · -- Exhaustive 14 bipartite-valid cases for `3 ≤ a + b ≤ 6`
    have hcases := nat_pair_3_to_6 hv.1 hv.2 hs3 (by omega)
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lemma4_lin_ok hv.1 hv.2 hn (by unfold Psi_inf fFun gFun theta; norm_num)
    · exact lemma4_lin_ok hv.1 hv.2 hn (by unfold Psi_inf fFun gFun theta; norm_num)
    · exact lemma4_lin_ok hv.1 hv.2 hn (by unfold Psi_inf fFun gFun theta; norm_num)
    · exact lemma4_lin_ok hv.1 hv.2 hn (by unfold Psi_inf fFun gFun theta; norm_num)
    · unfold Psi_pp Psi_inf fFun gFun theta gammaB
      exact lemma4_shift17_ok hnR17 (by norm_num) (by norm_num) (by norm_num)
    · exact lemma4_lin_ok hv.1 hv.2 hn (by unfold Psi_inf fFun gFun theta; norm_num)
    · exact lemma4_lin_ok hv.1 hv.2 hn (by unfold Psi_inf fFun gFun theta; norm_num)
    · exact lemma4_lin_ok hv.1 hv.2 hn (by unfold Psi_inf fFun gFun theta; norm_num)
    · exact lemma4_lin_ok hv.1 hv.2 hn (by unfold Psi_inf fFun gFun theta; norm_num)
    · exact lemma4_lin_ok hv.1 hv.2 hn (by unfold Psi_inf fFun gFun theta; norm_num)
    · exact lemma4_lin_ok hv.1 hv.2 hn (by unfold Psi_inf fFun gFun theta; norm_num)
    · exact lemma4_lin_ok hv.1 hv.2 hn (by unfold Psi_inf fFun gFun theta; norm_num)
    · exact lemma4_lin_ok hv.1 hv.2 hn (by unfold Psi_inf fFun gFun theta; norm_num)
    · exact lemma4_lin_ok hv.1 hv.2 hn (by unfold Psi_inf fFun gFun theta; norm_num)

/-! ### Lemma 5 (`C_star S + D_star S ≥ 0` for all `n ≥ 17`, Cases 1 & 2) -/

/-- Inequalities (12) on all 17 bipartite-valid types `(a, b)` with `1 ≤ a + b ≤ 6`. -/
lemma small_component_bounds {a b : ℕ} (hpos : 1 ≤ a + b) (hle : a + b ≤ 6)
    (hvalid : 2 ≤ a + b → 1 ≤ a ∧ 1 ≤ b) :
    let sR : ℝ := ((a + b : ℕ) : ℝ)
    let dR : ℝ := (a : ℝ) - (b : ℝ)
    (a : ℝ) * (b : ℝ) ≤ (3 / 2 : ℝ) * sR ∧
    cCost (a + b) dR ≤ (17 / 40 : ℝ) * sR ∧
    (a : ℝ) * (b : ℝ) + 2 * cCost (a + b) dR ≤ (49 / 30 : ℝ) * sR ∧
    (3 ≤ a + b → cCost (a + b) dR ≤ (17 / 20 : ℝ) * (sR - 2)) := by
  dsimp only
  set s0 := a + b
  set sR : ℝ := (s0 : ℝ)
  set dR : ℝ := (a : ℝ) - (b : ℝ)
  have hab_id : (a : ℝ) * (b : ℝ) = (sR ^ 2 - dR ^ 2) / 4 := by
    simp only [sR, s0, dR]; push_cast; ring
  have hs_le6 : sR ≤ 6 := by change ((a + b : ℕ) : ℝ) ≤ 6; exact_mod_cast hle
  have hs_ge1 : (1 : ℝ) ≤ sR := by change (1 : ℝ) ≤ ((a + b : ℕ) : ℝ); exact_mod_cast hpos
  have hab_bound : (a : ℝ) * (b : ℝ) ≤ (3 / 2 : ℝ) * sR := by
    rw [hab_id]; nlinarith only [hs_le6, hs_ge1, sq_nonneg dR]
  by_cases h3 : 3 ≤ s0
  · have hv := hvalid (by omega)
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hv.1
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hv.2
    have hd_sq_le : dR ^ 2 ≤ (sR - 2) ^ 2 := by
      have h1 : -(sR - 2) ≤ dR := by simp only [sR, s0, dR]; push_cast; linarith only [ha1]
      have h2 : dR ≤ sR - 2 := by simp only [sR, s0, dR]; push_cast; linarith only [hb1]
      nlinarith only [h1, h2]
    have hs_cases : s0 = 3 ∨ s0 = 4 ∨ s0 = 5 ∨ s0 = 6 := by omega
    rcases hs_cases with hs | hs | hs | hs
    · have hsR : sR = 3 := by change ((s0 : ℕ) : ℝ) = 3; exact_mod_cast hs
      have hdb : dR ^ 2 ≤ 1 := by
        rw [hsR] at hd_sq_le; linarith only [hd_sq_le, show ((3 : ℝ) - 2) ^ 2 = 1 by norm_num]
      rw [hsR] at hab_id hab_bound ⊢; rw [hs]; unfold cCost theta
      refine ⟨hab_bound, by norm_num; linarith only [hdb, sq_nonneg dR],
        by rw [hab_id]; norm_num; linarith only [hdb, sq_nonneg dR],
        fun _ => by norm_num; linarith only [hdb, sq_nonneg dR]⟩
    · have hsR : sR = 4 := by change ((s0 : ℕ) : ℝ) = 4; exact_mod_cast hs
      have hdb : dR ^ 2 ≤ 4 := by
        rw [hsR] at hd_sq_le; linarith only [hd_sq_le, show ((4 : ℝ) - 2) ^ 2 = 4 by norm_num]
      rw [hsR] at hab_id hab_bound ⊢; rw [hs]; unfold cCost theta
      refine ⟨hab_bound, by norm_num; linarith only [hdb, sq_nonneg dR],
        by rw [hab_id]; norm_num; linarith only [hdb, sq_nonneg dR],
        fun _ => by norm_num; linarith only [hdb, sq_nonneg dR]⟩
    · have hsR : sR = 5 := by change ((s0 : ℕ) : ℝ) = 5; exact_mod_cast hs
      have hdb : dR ^ 2 ≤ 9 := by
        rw [hsR] at hd_sq_le; linarith only [hd_sq_le, show ((5 : ℝ) - 2) ^ 2 = 9 by norm_num]
      rw [hsR] at hab_id hab_bound ⊢; rw [hs]; unfold cCost theta
      refine ⟨hab_bound, by norm_num; linarith only [hdb, sq_nonneg dR],
        by rw [hab_id]; norm_num; linarith only [hdb, sq_nonneg dR],
        fun _ => by norm_num; linarith only [hdb, sq_nonneg dR]⟩
    · have hsR : sR = 6 := by change ((s0 : ℕ) : ℝ) = 6; exact_mod_cast hs
      have hdb : dR ^ 2 ≤ 16 := by
        rw [hsR] at hd_sq_le; linarith only [hd_sq_le, show ((6 : ℝ) - 2) ^ 2 = 16 by norm_num]
      rw [hsR] at hab_id hab_bound ⊢; rw [hs]; unfold cCost theta
      refine ⟨hab_bound, by norm_num; linarith only [hdb, sq_nonneg dR],
        by rw [hab_id]; norm_num; linarith only [hdb, sq_nonneg dR],
        fun _ => by norm_num; linarith only [hdb, sq_nonneg dR]⟩
  · have hc0 : cCost s0 dR = 0 := by unfold cCost; simp only [show s0 ≤ 2 by omega, ↓reduceIte]
    rw [hc0]
    refine ⟨hab_bound, by linarith only [hs_ge1], by linarith only [hab_bound, hs_ge1],
      fun h => by omega⟩

private lemma lemma5_case1_Z_ge_38 {n : ℕ} (hn1 : 1 ≤ n) (S : BipState n n)
    (hno_giant : ∀ i : Fin S.k, 2 * s S i ≤ 3 * n) :
    (3 / 8 : ℝ) ≤ Z S / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_s2 : ∑ i : Fin S.k, (s S i : ℝ) ^ 2 ≤ (5 / 2 : ℝ) * (n : ℝ) ^ 2 := by
    by_cases hle_n : ∀ i : Fin S.k, s S i ≤ n
    · calc ∑ i : Fin S.k, (s S i : ℝ) ^ 2
          ≤ ∑ i : Fin S.k, (n : ℝ) * (s S i : ℝ) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have hi : (s S i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_n i
            nlinarith only [hi, s_pos_real S i]
        _ = (n : ℝ) * ∑ i : Fin S.k, (s S i : ℝ) := by rw [← Finset.mul_sum]
        _ = (n : ℝ) * (2 * (n : ℝ)) := by rw [sum_s_real]; ring
        _ ≤ (5 / 2 : ℝ) * (n : ℝ) ^ 2 := by nlinarith only [hn_pos]
    · push Not at hle_n
      rcases hle_n with ⟨i₀, hi₀⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest_sum : ∑ i ∈ Finset.univ.erase i₀, (s S i : ℝ) = 2 * (n : ℝ) - (s S i₀ : ℝ) := by
        have h := sum_s_real S
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h
        linarith only [h]
      have hrest_sq : ∑ i ∈ Finset.univ.erase i₀, (s S i : ℝ) ^ 2 ≤
          (2 * (n : ℝ) - (s S i₀ : ℝ)) ^ 2 := by
        calc ∑ i ∈ Finset.univ.erase i₀, (s S i : ℝ) ^ 2
            ≤ ∑ i ∈ Finset.univ.erase i₀, (2 * (n : ℝ) - (s S i₀ : ℝ)) * (s S i : ℝ) := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              have hle_rem : (s S i : ℝ) ≤ 2 * (n : ℝ) - (s S i₀ : ℝ) := by
                rw [← hrest_sum]
                exact Finset.single_le_sum (fun j _ => Nat.cast_nonneg _) hi
              nlinarith only [hle_rem, s_pos_real S i]
          _ = (2 * (n : ℝ) - (s S i₀ : ℝ)) * ∑ i ∈ Finset.univ.erase i₀, (s S i : ℝ) := by
              rw [← Finset.mul_sum]
          _ = (2 * (n : ℝ) - (s S i₀ : ℝ)) ^ 2 := by rw [hrest_sum]; ring
      have hM_lo : (n : ℝ) ≤ (s S i₀ : ℝ) := by exact_mod_cast hi₀.le
      have hM_hi : (s S i₀ : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) := by
        have h2 : (2 : ℝ) * (s S i₀ : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hno_giant i₀
        linarith only [h2]
      have hquad : (s S i₀ : ℝ) ^ 2 + (2 * (n : ℝ) - (s S i₀ : ℝ)) ^ 2 ≤ (5 / 2 : ℝ) * (n : ℝ) ^ 2 := by
        nlinarith only [hM_lo, hM_hi, hn_pos]
      linarith only [hrest_sq, hquad]
  have hab_le_s2 : ∀ i : Fin S.k, (S.a i : ℝ) * (S.b i : ℝ) ≤ (s S i : ℝ) ^ 2 / 4 := by
    intro i; simp only [s, Nat.cast_add]; nlinarith only [sq_nonneg ((S.a i : ℝ) - S.b i)]
  have hsum_ab : ∑ i : Fin S.k, (S.a i : ℝ) * (S.b i : ℝ) ≤ (5 / 8 : ℝ) * (n : ℝ) ^ 2 := by
    calc ∑ i : Fin S.k, (S.a i : ℝ) * (S.b i : ℝ)
        ≤ ∑ i : Fin S.k, (s S i : ℝ) ^ 2 / 4 := Finset.sum_le_sum (fun i _ => hab_le_s2 i)
      _ = (∑ i : Fin S.k, (s S i : ℝ) ^ 2) / 4 := by rw [← Finset.sum_div]
      _ ≤ ((5 / 2 : ℝ) * (n : ℝ) ^ 2) / 4 := by linarith only [hsum_s2]
      _ = (5 / 8 : ℝ) * (n : ℝ) ^ 2 := by ring
  rw [Z_eq, le_div_iff₀ (sq_pos_of_pos hn_pos)]
  linarith only [hsum_ab]

private lemma lemma5_case1_C_bounds {n : ℕ} (S : BipState n n) :
    let S3456 := (S3 S).filter (fun j => s S j ≤ 6)
    C3456 S = ∑ j ∈ S3456, cCost (s S j) (d S j) ∧
    0 ≤ C3456 S ∧
    C3456 S ≤ (17 / 20 : ℝ) * (∑ j ∈ S3456, ((s S j : ℝ) - 2)) ∧
    C3456 S ≤ (17 / 40 : ℝ) * (∑ j ∈ S3456, (s S j : ℝ)) := by
  dsimp only
  let S3456 := (S3 S).filter (fun j => s S j ≤ 6)
  let Sge7 := (S3 S).filter (fun j => 7 ≤ s S j)
  have hdisj_3 : Disjoint S3456 Sge7 := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  have hu_3 : S3456 ∪ Sge7 = S3 S := by
    ext j; simp only [Finset.mem_union, S3456, Sge7, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases h6 : s S j ≤ 6
      · exact Or.inl ⟨h, h6⟩
      · exact Or.inr ⟨h, by omega⟩
  have hC_eq : C3456 S = ∑ j ∈ S3456, cCost (s S j) (d S j) := by
    unfold C3456
    rw [← hu_3, Finset.sum_union hdisj_3]
    have h0 : ∑ r ∈ Sge7, cCost (s S r) (d S r) = 0 :=
      Finset.sum_eq_zero (fun r hr => cCost_of_ge_seven (Finset.mem_filter.mp hr).2 _)
    rw [h0, add_zero]
  have hC_nonneg : 0 ≤ C3456 S := by
    rw [hC_eq]
    refine Finset.sum_nonneg (fun j hj => ?_)
    have hs3 : 3 ≤ s S j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hs6 : s S j ≤ 6 := (Finset.mem_filter.mp hj).2
    unfold cCost
    simp only [show ¬ (s S j ≤ 2) by omega, ↓reduceIte]
    have hcases : s S j = 3 ∨ s S j = 4 ∨ s S j = 5 ∨ s S j = 6 := by omega
    refine mul_nonneg ?_ (sq_nonneg _)
    rcases hcases with h | h | h | h <;> rw [h] <;> simp [theta] <;> norm_num
  have hC_le_M : C3456 S ≤ (17 / 20 : ℝ) * (∑ j ∈ S3456, ((s S j : ℝ) - 2)) := by
    rw [hC_eq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hs3 : 3 ≤ s S j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hs6 : s S j ≤ 6 := (Finset.mem_filter.mp hj).2
    exact (small_component_bounds (S.pos_size j) hs6 (S.bip_valid j)).2.2.2 hs3
  have hC_le_W : C3456 S ≤ (17 / 40 : ℝ) * ∑ j ∈ S3456, (s S j : ℝ) := by
    rw [hC_eq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hs6 : s S j ≤ 6 := (Finset.mem_filter.mp hj).2
    exact (small_component_bounds (S.pos_size j) hs6 (S.bip_valid j)).2.1
  exact ⟨hC_eq, hC_nonneg, hC_le_M, hC_le_W⟩

private lemma lemma5_case1_ge7_abs {n : ℕ} (hn1 : 1 ≤ n) (S : BipState n n)
    (hZ : 0 < Z S) (hZ_ge_38 : (3 / 8 : ℝ) ≤ Z S / (n : ℝ) ^ 2)
    (hC_nonneg : 0 ≤ C3456 S)
    (hC_le_W : C3456 S ≤ (17 / 40 : ℝ) * ∑ j ∈ (S3 S).filter (fun j => s S j ≤ 6), (s S j : ℝ)) :
    0 ≤ (17 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2) *
          (∑ r ∈ (S3 S).filter (fun j => 7 ≤ s S j), ((s S r : ℝ) - 2)) -
        ((∑ r ∈ (S3 S).filter (fun j => 7 ≤ s S j), (S.a r : ℝ) * (S.b r : ℝ)) / (n : ℝ) ^ 2) *
          C3456 S := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let S3456 := (S3 S).filter (fun j => s S j ≤ 6)
  let Sge7 := (S3 S).filter (fun j => 7 ≤ s S j)
  have hrew : (17 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2) * (∑ r ∈ Sge7, ((s S r : ℝ) - 2)) -
      ((∑ r ∈ Sge7, (S.a r : ℝ) * (S.b r : ℝ)) / (n : ℝ) ^ 2) * C3456 S =
      ∑ r ∈ Sge7, ((17 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2) * ((s S r : ℝ) - 2) -
        ((S.a r : ℝ) * (S.b r : ℝ) / (n : ℝ) ^ 2) * C3456 S) := by
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [hrew]
  refine Finset.sum_nonneg (fun r hr => ?_)
  have hr7 : 7 ≤ s S r := (Finset.mem_filter.mp hr).2
  have hr7R : (7 : ℝ) ≤ (s S r : ℝ) := by exact_mod_cast hr7
  have hsm2 : (5 / 7 : ℝ) * (s S r : ℝ) ≤ (s S r : ℝ) - 2 := by linarith only [hr7R]
  have hr_not_3456 : r ∉ S3456 := by
    intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
  have hsum3456_le : ∑ j ∈ S3456, (s S j : ℝ) ≤ 2 * (n : ℝ) - (s S r : ℝ) := by
    have hsub : insert r S3456 ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (s S i : ℝ)) hsub
      (fun i _ _ => Nat.cast_nonneg _)
    rw [Finset.sum_insert hr_not_3456, sum_s_real] at hle
    linarith only [hle]
  have hC_r : C3456 S ≤ (17 / 40 : ℝ) * (2 * (n : ℝ) - (s S r : ℝ)) := by
    linarith only [hC_le_W, hsum3456_le]
  have hab_r : (S.a r : ℝ) * (S.b r : ℝ) ≤ (s S r : ℝ) ^ 2 / 4 := by
    simp only [s, Nat.cast_add]; nlinarith only [sq_nonneg ((S.a r : ℝ) - S.b r)]
  have hamgm : (s S r : ℝ) * (2 * (n : ℝ) - (s S r : ℝ)) ≤ (n : ℝ) ^ 2 := by
    nlinarith only [sq_nonneg ((s S r : ℝ) - (n : ℝ))]
  have hterm1 : (17 / 20 : ℝ) * (3 / 8 : ℝ) * ((5 / 7 : ℝ) * (s S r : ℝ)) ≤
      (17 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2) * ((s S r : ℝ) - 2) := by
    have hstep1 : (17 / 20 : ℝ) * (3 / 8 : ℝ) * ((5 / 7 : ℝ) * (s S r : ℝ)) ≤
        (17 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2) * ((5 / 7 : ℝ) * (s S r : ℝ)) := by
      nlinarith only [hZ_ge_38, s_pos_real S r]
    have hstep2 : (17 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2) * ((5 / 7 : ℝ) * (s S r : ℝ)) ≤
        (17 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2) * ((s S r : ℝ) - 2) :=
      mul_le_mul_of_nonneg_left hsm2 (mul_nonneg (by norm_num) (div_nonneg hZ.le (sq_nonneg _)))
    linarith only [hstep1, hstep2]
  have hterm2 : ((S.a r : ℝ) * (S.b r : ℝ) / (n : ℝ) ^ 2) * C3456 S ≤
      (17 / 160 : ℝ) * (s S r : ℝ) := by
    have h1 : (S.a r : ℝ) * (S.b r : ℝ) * C3456 S ≤
        ((s S r : ℝ) ^ 2 / 4) * ((17 / 40 : ℝ) * (2 * (n : ℝ) - (s S r : ℝ))) :=
      mul_le_mul hab_r hC_r hC_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
    have h2 : ((s S r : ℝ) ^ 2 / 4) * ((17 / 40 : ℝ) * (2 * (n : ℝ) - (s S r : ℝ))) =
        (17 / 160 : ℝ) * (s S r : ℝ) * ((s S r : ℝ) * (2 * (n : ℝ) - (s S r : ℝ))) := by ring
    have h3 : (17 / 160 : ℝ) * (s S r : ℝ) * ((s S r : ℝ) * (2 * (n : ℝ) - (s S r : ℝ))) ≤
        (17 / 160 : ℝ) * (s S r : ℝ) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hamgm (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hn_pos)]
    linarith only [h1, h2, h3]
  linarith only [hterm1, hterm2, s_pos_real S r]

private lemma lemma5_case1_simplex {n : ℕ} (hn : 17 ≤ n) (S : BipState n n)
    (hno_giant : ∀ i : Fin S.k, 2 * s S i ≤ 3 * n)
    (hC_eq : C3456 S = ∑ j ∈ (S3 S).filter (fun j => s S j ≤ 6), cCost (s S j) (d S j))
    (hC_nonneg : 0 ≤ C3456 S)
    (hC_le_W : C3456 S ≤ (17 / 40 : ℝ) * ∑ j ∈ (S3 S).filter (fun j => s S j ≤ 6), (s S j : ℝ)) :
    ((∑ i ∈ Finset.univ.filter (fun i : Fin S.k => s S i ≤ 6), (S.a i : ℝ) * (S.b i : ℝ)) /
        (n : ℝ) ^ 2) * C3456 S -
      (N1 S : ℝ) * (N2 S : ℝ) * (1 / 70 - 1 / (2 * (n : ℝ)) + 17 / (20 * (n : ℝ) ^ 2)) ≤
    (51 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2) := by
  have hnR17 : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR17]
  let S3456 := (S3 S).filter (fun j => s S j ≤ 6)
  let Sge7 := (S3 S).filter (fun j => 7 ≤ s S j)
  let Sle6 := Finset.univ.filter (fun i : Fin S.k => s S i ≤ 6)
  have hdisj_3 : Disjoint S3456 Sge7 := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  have hu_3 : S3456 ∪ Sge7 = S3 S := by
    ext j; simp only [Finset.mem_union, S3456, Sge7, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases h6 : s S j ≤ 6
      · exact Or.inl ⟨h, h6⟩
      · exact Or.inr ⟨h, by omega⟩
  have hdisj_67 : Disjoint Sle6 Sge7 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Sle6, Sge7, S3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hu_67 : Sle6 ∪ Sge7 = Finset.univ := by
    ext i; simp only [Finset.mem_union, Sle6, Sge7, S3, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; omega
  let y : ℝ := (N1 S : ℝ) / (2 * (n : ℝ))
  let z : ℝ := (N2 S : ℝ) / (n : ℝ)
  let wv : ℝ := (∑ j ∈ S3456, (s S j : ℝ)) / (2 * (n : ℝ))
  let xv : ℝ := (∑ r ∈ Sge7, (s S r : ℝ)) / (2 * (n : ℝ))
  have hy : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) (by linarith only [hn_pos])
  have hz : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hwv : 0 ≤ wv := div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by linarith only [hn_pos])
  have hxv : 0 ≤ xv := div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by linarith only [hn_pos])
  have hsum_xyzw : y + z + wv + xv = 1 := by
    have hsplit : ∑ i : Fin S.k, (s S i : ℝ) =
        (N1 S : ℝ) + 2 * (N2 S : ℝ) + (∑ j ∈ S3456, (s S j : ℝ)) + (∑ r ∈ Sge7, (s S r : ℝ)) := by
      rw [sum_split_S123 S (fun i => (s S i : ℝ)), ← hu_3, Finset.sum_union hdisj_3]
      have h1 : ∑ i ∈ S1 S, (s S i : ℝ) = (N1 S : ℝ) := by
        have ht : ∀ i ∈ S1 S, (s S i : ℝ) = 1 := fun i hi => by
          have : s S i = 1 := (Finset.mem_filter.mp hi).2; simp [this]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, S1_card, nsmul_eq_mul, mul_one]
      have h2 : ∑ i ∈ S2 S, (s S i : ℝ) = 2 * (N2 S : ℝ) := by
        have ht : ∀ i ∈ S2 S, (s S i : ℝ) = 2 := fun i hi => by
          have : s S i = 2 := (Finset.mem_filter.mp hi).2; simp [this]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]; unfold N2; ring
      rw [h1, h2]; ring
    have h2n := sum_s_real S
    apply mul_right_cancel₀ (show (2 * (n : ℝ)) ≠ 0 by linarith only [hn_pos])
    have h2z : z * (2 * (n : ℝ)) = 2 * (N2 S : ℝ) := by
      simp only [z]; rw [show (N2 S : ℝ) / (n : ℝ) * (2 * (n : ℝ)) = 2 * (N2 S : ℝ) * ((n : ℝ) / (n : ℝ)) by ring,
        div_self hn_pos.ne', mul_one]
    simp only [add_mul, y, wv, xv]
    rw [div_mul_cancel₀ _ (show (2 * (n : ℝ)) ≠ 0 by linarith only [hn_pos]),
      div_mul_cancel₀ _ (show (2 * (n : ℝ)) ≠ 0 by linarith only [hn_pos]),
      div_mul_cancel₀ _ (show (2 * (n : ℝ)) ≠ 0 by linarith only [hn_pos]), h2z, one_mul]
    linarith only [hsplit, h2n]
  let A3456 : ℝ := ∑ j ∈ S3456, (S.a j : ℝ) * (S.b j : ℝ)
  have hA_nonneg : 0 ≤ A3456 := Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hSle6_ab : ∑ i ∈ Sle6, (S.a i : ℝ) * (S.b i : ℝ) = (n : ℝ) * z + A3456 := by
    have hSle6_eq : Sle6 = S1 S ∪ S2 S ∪ S3456 := by
      ext i; simp only [Sle6, S1, S2, S3456, S3, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; have := s_pos S i; constructor <;> omega
    have hd12 : Disjoint (S1 S) (S2 S) := by
      unfold S1 S2; rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hd12_3 : Disjoint (S1 S ∪ S2 S) S3456 := by
      rw [Finset.disjoint_left]; intro i h12 h3
      simp only [Finset.mem_union, S1, S2, S3456, S3, Finset.mem_filter, Finset.mem_univ, true_and] at h12 h3
      omega
    rw [hSle6_eq, Finset.sum_union hd12_3, Finset.sum_union hd12]
    have h1 : ∑ i ∈ S1 S, (S.a i : ℝ) * (S.b i : ℝ) = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        rcases S1_mem_cases S hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
    have h2 : ∑ i ∈ S2 S, (S.a i : ℝ) * (S.b i : ℝ) = (N2 S : ℝ) := by
      have ht : ∀ i ∈ S2 S, (S.a i : ℝ) * (S.b i : ℝ) = 1 := fun i hi => by
        have h := S2_mem_eq S hi; simp [h.1, h.2]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    rw [h1, h2, zero_add]
    have hnz : (n : ℝ) * z = (N2 S : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
    rw [hnz]
  have hAC_sum : A3456 + 2 * C3456 S ≤ (49 / 15 : ℝ) * (n : ℝ) * wv := by
    rw [hC_eq, Finset.mul_sum]
    change (∑ j ∈ S3456, (S.a j : ℝ) * (S.b j : ℝ)) +
        (∑ j ∈ S3456, 2 * cCost (s S j) (d S j)) ≤ _
    rw [← Finset.sum_add_distrib]
    calc ∑ j ∈ S3456, ((S.a j : ℝ) * (S.b j : ℝ) + 2 * cCost (s S j) (d S j))
        ≤ ∑ j ∈ S3456, (49 / 30 : ℝ) * (s S j : ℝ) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          exact (small_component_bounds (S.pos_size j) (Finset.mem_filter.mp hj).2
            (S.bip_valid j)).2.2.1
      _ = (49 / 30 : ℝ) * ∑ j ∈ S3456, (s S j : ℝ) := by rw [← Finset.mul_sum]
      _ = (49 / 15 : ℝ) * (n : ℝ) * wv := by
          have hw_eq : (∑ j ∈ S3456, (s S j : ℝ)) = 2 * (n : ℝ) * wv := by
            simp only [wv]; rw [mul_div_cancel₀ _ (show (2 * (n : ℝ)) ≠ 0 by linarith only [hn_pos])]
          rw [hw_eq]; ring
  have hAC_prod : A3456 * C3456 S ≤ (2401 / 1800 : ℝ) * (n : ℝ) ^ 2 * wv ^ 2 := by
    have ham : 8 * (A3456 * C3456 S) ≤ (A3456 + 2 * C3456 S) ^ 2 := by
      nlinarith only [sq_nonneg (A3456 - 2 * C3456 S)]
    have hsq : (A3456 + 2 * C3456 S) ^ 2 ≤ ((49 / 15 : ℝ) * (n : ℝ) * wv) ^ 2 := by
      have h0 : 0 ≤ A3456 + 2 * C3456 S := by linarith only [hA_nonneg, hC_nonneg]
      nlinarith only [h0, hAC_sum]
    nlinarith only [ham, hsq]
  have hdef1 : ((∑ i ∈ Sle6, (S.a i : ℝ) * (S.b i : ℝ)) / (n : ℝ) ^ 2) * C3456 S ≤
      (17 / 20 : ℝ) * z * wv + (2401 / 1800 : ℝ) * wv ^ 2 := by
    rw [hSle6_ab, add_div, add_mul]
    have h1 : (n : ℝ) * z / (n : ℝ) ^ 2 * C3456 S ≤ (17 / 20 : ℝ) * z * wv := by
      have hC_w : C3456 S ≤ (17 / 20 : ℝ) * (n : ℝ) * wv := by
        have hw_eq : (∑ j ∈ S3456, (s S j : ℝ)) = 2 * (n : ℝ) * wv := by
          simp only [wv]; rw [mul_div_cancel₀ _ (show (2 * (n : ℝ)) ≠ 0 by linarith only [hn_pos])]
        linarith only [hC_le_W, hw_eq]
      have hred : (n : ℝ) * z / (n : ℝ) ^ 2 * C3456 S = (z / (n : ℝ)) * C3456 S := by
        rw [show (n : ℝ) * z / (n : ℝ) ^ 2 = (z / (n : ℝ)) * ((n : ℝ) / (n : ℝ)) by ring,
          div_self hn_pos.ne', mul_one]
      rw [hred]
      calc (z / (n : ℝ)) * C3456 S
          ≤ (z / (n : ℝ)) * ((17 / 20 : ℝ) * (n : ℝ) * wv) :=
            mul_le_mul_of_nonneg_left hC_w (div_nonneg hz hn_pos.le)
        _ = (17 / 20 : ℝ) * z * wv := by
            rw [show (z / (n : ℝ)) * ((17 / 20 : ℝ) * (n : ℝ) * wv) =
              ((17 / 20 : ℝ) * z * wv) * ((n : ℝ) / (n : ℝ)) by ring, div_self hn_pos.ne', mul_one]
    have h2 : A3456 / (n : ℝ) ^ 2 * C3456 S ≤ (2401 / 1800 : ℝ) * wv ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hn_pos)]
      linarith only [hAC_prod]
    linarith only [h1, h2]
  have hdef2 : -(141 / 80 : ℝ) * (y + z) ^ 2 ≤
      (N1 S : ℝ) * (N2 S : ℝ) * (1 / 70 - 1 / (2 * (n : ℝ)) + 17 / (20 * (n : ℝ) ^ 2)) := by
    have hN1N2 : (N1 S : ℝ) * (N2 S : ℝ) = 2 * (n : ℝ) ^ 2 * y * z := by
      have h1 : 2 * (n : ℝ) * y = (N1 S : ℝ) := mul_div_cancel₀ _ (show (2 * (n : ℝ)) ≠ 0 by linarith only [hn_pos])
      have h2 : (n : ℝ) * z = (N2 S : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
      rw [← h1, ← h2]; ring
    rw [hN1N2]
    have hfac : 2 * (n : ℝ) ^ 2 * y * z * (1 / 70 - 1 / (2 * (n : ℝ)) + 17 / (20 * (n : ℝ) ^ 2)) =
        y * z * ((n : ℝ) ^ 2 / 35 - (n : ℝ) + 17 / 10) := by
      have ha : 2 * (n : ℝ) ^ 2 * y * z * (1 / (2 * (n : ℝ))) =
          y * z * (n : ℝ) * ((2 * (n : ℝ)) / (2 * (n : ℝ))) := by ring
      have hb : 2 * (n : ℝ) ^ 2 * y * z * (17 / (20 * (n : ℝ) ^ 2)) =
          y * z * (17 / 10) * ((n : ℝ) ^ 2 / (n : ℝ) ^ 2) := by ring
      rw [mul_add, mul_sub, ha, hb, div_self (show (2 * (n : ℝ)) ≠ 0 by linarith only [hn_pos]),
        div_self (sq_pos_of_pos hn_pos).ne']; ring
    rw [hfac]
    have hmin : -(141 / 20 : ℝ) ≤ (n : ℝ) ^ 2 / 35 - (n : ℝ) + 17 / 10 := by
      have hid : (n : ℝ) ^ 2 / 35 - (n : ℝ) + 17 / 10 + 141 / 20 =
          ((n : ℝ) - 35 / 2) ^ 2 / 35 := by ring
      linarith only [hid, sq_nonneg ((n : ℝ) - 35 / 2)]
    have hyz_le : y * z ≤ (y + z) ^ 2 / 4 := by nlinarith only [sq_nonneg (y - z)]
    have hstep : -(141 / 20 : ℝ) * (y * z) ≤
        y * z * ((n : ℝ) ^ 2 / 35 - (n : ℝ) + 17 / 10) := by
      nlinarith only [hmin, mul_nonneg hy hz]
    linarith only [hyz_le, hstep]
  let uv : ℝ := 1 - xv
  have huv_eq : uv = y + z + wv := by simp only [uv]; linarith only [hsum_xyzw]
  have huv_lo : 0 ≤ uv := by rw [huv_eq]; linarith only [hy, hz, hwv]
  have huv_hi : uv ≤ 1 := by simp only [uv]; linarith only [hxv]
  have hdef_tot : (17 / 20 : ℝ) * z * wv + (2401 / 1800 : ℝ) * wv ^ 2 +
      (141 / 80 : ℝ) * (y + z) ^ 2 ≤ (141 / 80 : ℝ) * uv ^ 2 := by
    rw [huv_eq]
    have hdiff : (141 / 80 : ℝ) * (y + z + wv) ^ 2 -
        ((17 / 20 : ℝ) * z * wv + (2401 / 1800 : ℝ) * wv ^ 2 + (141 / 80 : ℝ) * (y + z) ^ 2) =
        (141 / 40 : ℝ) * y * wv + (107 / 40 : ℝ) * z * wv + (1543 / 3600 : ℝ) * wv ^ 2 := by ring
    have hpos : 0 ≤ (141 / 40 : ℝ) * y * wv + (107 / 40 : ℝ) * z * wv +
        (1543 / 3600 : ℝ) * wv ^ 2 :=
      add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hy) hwv)
        (mul_nonneg (mul_nonneg (by norm_num) hz) hwv))
        (mul_nonneg (by norm_num) (sq_nonneg _))
    linarith only [hdiff, hpos]
  have hZ_simplex : 1 / 4 + (3 / 4 : ℝ) * uv - 3 * uv / (n : ℝ) ≤ Z S / (n : ℝ) ^ 2 := by
    have hab_le_s2 : ∀ i : Fin S.k, (S.a i : ℝ) * (S.b i : ℝ) ≤ (s S i : ℝ) ^ 2 / 4 := by
      intro i; simp only [s, Nat.cast_add]; nlinarith only [sq_nonneg ((S.a i : ℝ) - S.b i)]
    have hab_ge7 : ∑ r ∈ Sge7, (S.a r : ℝ) * (S.b r : ℝ) ≤ (3 / 4 : ℝ) * xv * (n : ℝ) ^ 2 := by
      calc ∑ r ∈ Sge7, (S.a r : ℝ) * (S.b r : ℝ)
          ≤ ∑ r ∈ Sge7, (s S r : ℝ) ^ 2 / 4 := Finset.sum_le_sum (fun r _ => hab_le_s2 r)
        _ ≤ ∑ r ∈ Sge7, ((3 / 2 : ℝ) * (n : ℝ)) * (s S r : ℝ) / 4 := by
            refine Finset.sum_le_sum (fun r _ => ?_)
            have hle : (s S r : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) := by
              have h2 : (2 : ℝ) * (s S r : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hno_giant r
              linarith only [h2]
            nlinarith only [hle, s_pos_real S r]
        _ = (3 / 8 : ℝ) * (n : ℝ) * ∑ r ∈ Sge7, (s S r : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
        _ = (3 / 4 : ℝ) * xv * (n : ℝ) ^ 2 := by
            have hx_eq : ∑ r ∈ Sge7, (s S r : ℝ) = 2 * (n : ℝ) * xv := by
              simp only [xv]; rw [mul_div_cancel₀ _ (show (2 * (n : ℝ)) ≠ 0 by linarith only [hn_pos])]
            rw [hx_eq]; ring
    have hab_le6 : ∑ i ∈ Sle6, (S.a i : ℝ) * (S.b i : ℝ) ≤ 3 * (n : ℝ) * uv := by
      have hsum_le6 : ∑ i ∈ Sle6, (s S i : ℝ) = 2 * (n : ℝ) * uv := by
        have htot := sum_s_real S
        rw [← hu_67, Finset.sum_union hdisj_67] at htot
        have hx_eq : ∑ r ∈ Sge7, (s S r : ℝ) = 2 * (n : ℝ) * xv := by
          simp only [xv]; rw [mul_div_cancel₀ _ (show (2 * (n : ℝ)) ≠ 0 by linarith only [hn_pos])]
        simp only [uv]; linarith only [htot, hx_eq]
      calc ∑ i ∈ Sle6, (S.a i : ℝ) * (S.b i : ℝ)
          ≤ ∑ i ∈ Sle6, (3 / 2 : ℝ) * (s S i : ℝ) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            exact (small_component_bounds (S.pos_size i) (Finset.mem_filter.mp hi).2
              (S.bip_valid i)).1
        _ = (3 / 2 : ℝ) * ∑ i ∈ Sle6, (s S i : ℝ) := by rw [← Finset.mul_sum]
        _ = 3 * (n : ℝ) * uv := by rw [hsum_le6]; ring
    have hsum_ab_split : ∑ i : Fin S.k, (S.a i : ℝ) * (S.b i : ℝ) =
        (∑ i ∈ Sle6, (S.a i : ℝ) * (S.b i : ℝ)) + (∑ r ∈ Sge7, (S.a r : ℝ) * (S.b r : ℝ)) := by
      rw [← hu_67, Finset.sum_union hdisj_67]
    rw [Z_eq, hsum_ab_split, le_div_iff₀ (sq_pos_of_pos hn_pos)]
    have hmul : (1 / 4 + (3 / 4 : ℝ) * uv - 3 * uv / (n : ℝ)) * (n : ℝ) ^ 2 =
        (n : ℝ) ^ 2 - (3 / 4 : ℝ) * xv * (n : ℝ) ^ 2 - 3 * (n : ℝ) * uv := by
      have h3u : (3 * uv / (n : ℝ)) * (n : ℝ) ^ 2 = 3 * (n : ℝ) * uv * ((n : ℝ) / (n : ℝ)) := by ring
      rw [sub_mul, h3u, div_self hn_pos.ne', mul_one]; simp only [uv]; ring
    linarith only [hmul, hab_ge7, hab_le6]
  have hfinal_simp : (141 / 80 : ℝ) * uv ^ 2 ≤ (51 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2) := by
    have h3u : 3 * uv / (n : ℝ) ≤ 3 * uv / 17 :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) huv_lo) (by norm_num) hnR17
    have h1 : (51 / 20 : ℝ) * (1 / 4 + (3 / 4 : ℝ) * uv - 3 * uv / 17) - (141 / 80 : ℝ) * uv ^ 2 =
        51 / 80 - (3 / 10 : ℝ) * uv + (141 / 80 : ℝ) * uv * (1 - uv) := by ring
    have h2 : 0 ≤ 51 / 80 - (3 / 10 : ℝ) * uv + (141 / 80 : ℝ) * uv * (1 - uv) := by
      have h1mu : 0 ≤ 1 - uv := by linarith only [huv_hi]
      have hprod : 0 ≤ (141 / 80 : ℝ) * uv * (1 - uv) :=
        mul_nonneg (mul_nonneg (by norm_num) huv_lo) h1mu
      linarith only [hprod, huv_hi]
    linarith only [hZ_simplex, h3u, h1, h2]
  linarith only [hdef1, hdef2, hdef_tot, hfinal_simp]

/-- Lemma 5, Case 1: No giant component (`2 s_i ≤ 3 n` for all `i`). -/
lemma lemma5_case1 {n : ℕ} (hn : 17 ≤ n) (S : BipState n n) (hk : 2 ≤ S.k)
    (hno_giant : ∀ i : Fin S.k, 2 * s S i ≤ 3 * n) :
    0 ≤ C_star S + D_star S := by
  have hn1 : 1 ≤ n := by omega
  have hZ : 0 < Z S := Z_pos hn1 hn1 S hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_ge_N1 : (N1 S : ℝ) ≤ (S.k : ℝ) := by
    have hnat : N1 S ≤ S.k := by
      unfold N1
      calc (Finset.univ.filter (fun i : Fin S.k => s S i = 1)).card
          ≤ (Finset.univ : Finset (Fin S.k)).card := Finset.card_filter_le _ _
        _ = S.k := by simp
    exact_mod_cast hnat
  have hB_pos := (Z_mul_expectedDecrement_B_pot hn1 S hk hZ).2
  have hPsi_pp_sum : 0 ≤ ∑ j ∈ S3 S,
      ((mL S : ℝ) * Psi_pp (S.a j) (S.b j) n + (mR S : ℝ) * Psi_pp (S.b j) (S.a j) n) := by
    refine Finset.sum_nonneg (fun j hj => ?_)
    have hs3 : 3 ≤ s S j := (Finset.mem_filter.mp hj).2
    have hv := S.bip_valid j (by unfold s at hs3; omega)
    have hub := hno_giant j
    have h1 := lemma4_psi_pp_nonneg hn hs3 hub hv
    have h2 := lemma4_psi_pp_nonneg hn (by unfold s at hs3; omega) (by unfold s at hub; omega) ⟨hv.2, hv.1⟩
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) (mul_nonneg (Nat.cast_nonneg _) h2)
  have hPsi_diff :
      (∑ j ∈ S3 S, ((mL S : ℝ) * Psi (S.a j) (S.b j) n + (mR S : ℝ) * Psi (S.b j) (S.a j) n)) +
      ((N1 S : ℝ) / (4 * (n : ℝ))) * (∑ j ∈ S3 S, (d S j) ^ 2) +
      gammaB * (((N1 S : ℝ) * ∑ j ∈ S3 S, (S.a j : ℝ) * S.b j) / (n : ℝ) ^ 2) =
      ∑ j ∈ S3 S, ((mL S : ℝ) * Psi_pp (S.a j) (S.b j) n + (mR S : ℝ) * Psi_pp (S.b j) (S.a j) n) := by
    have hN1R : (N1 S : ℝ) = (mL S : ℝ) + (mR S : ℝ) := by exact_mod_cast N1_eq_mL_add_mR S
    have hgam : gammaB * (((N1 S : ℝ) * ∑ j ∈ S3 S, (S.a j : ℝ) * S.b j) / (n : ℝ) ^ 2) =
        ∑ j ∈ S3 S, (N1 S : ℝ) * (gammaB * ((S.a j : ℝ) * S.b j) / (n : ℝ) ^ 2) := by
      have hpull : ∑ j ∈ S3 S, (N1 S : ℝ) * (gammaB * ((S.a j : ℝ) * S.b j) / (n : ℝ) ^ 2) =
          ((N1 S : ℝ) * gammaB / (n : ℝ) ^ 2) * ∑ j ∈ S3 S, (S.a j : ℝ) * S.b j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hpull]; ring
    rw [Finset.mul_sum, hgam, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold Psi Psi_pp d
    rw [hN1R, add_comm (S.b j) (S.a j)]
    ring
  have hkd_ge : ((N1 S : ℝ) / (4 * (n : ℝ))) * (∑ j ∈ S3 S, (d S j) ^ 2) ≤
      ((S.k : ℝ) / (4 * (n : ℝ))) * (∑ j ∈ S3 S, (d S j) ^ 2) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hk_ge_N1 (by linarith only [hn_pos]))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  let S3456 := (S3 S).filter (fun j => s S j ≤ 6)
  let Sge7 := (S3 S).filter (fun j => 7 ≤ s S j)
  let Sle6 := Finset.univ.filter (fun i : Fin S.k => s S i ≤ 6)
  have hdisj_3 : Disjoint S3456 Sge7 := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  have hu_3 : S3456 ∪ Sge7 = S3 S := by
    ext j; simp only [Finset.mem_union, S3456, Sge7, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases h6 : s S j ≤ 6
      · exact Or.inl ⟨h, h6⟩
      · exact Or.inr ⟨h, by omega⟩
  have hdisj_67 : Disjoint Sle6 Sge7 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Sle6, Sge7, S3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hu_67 : Sle6 ∪ Sge7 = Finset.univ := by
    ext i; simp only [Finset.mem_union, Sle6, Sge7, S3, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; omega
  let M3456 : ℝ := ∑ j ∈ S3456, ((s S j : ℝ) - 2)
  let Mge7 : ℝ := ∑ r ∈ Sge7, ((s S r : ℝ) - 2)
  have hR1_le :
      (N1 S : ℝ) * (N2 S : ℝ) * (1 / 70 - 1 / (2 * (n : ℝ)) + 17 / (20 * (n : ℝ) ^ 2)) +
      (17 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2) * (3 + M3456 + Mge7) - C3456 S ≤
      C_star S + D_star S := by
    have hMsum : ∑ j ∈ S3 S, ((s S j : ℝ) - 2) = M3456 + Mge7 := by
      rw [← hu_3, Finset.sum_union hdisj_3]
    unfold C_star D_star
    rw [mul_assoc gammaB (Z S), hB_pos, hMsum]
    have hgam_eq : gammaB = (17 / 20 : ℝ) := rfl
    rw [hgam_eq] at hPsi_diff ⊢
    have hmul_eq : (N1 S : ℝ) * (N2 S : ℝ) * (1 / 70 - 1 / (2 * (n : ℝ))) +
        (17 / 20 : ℝ) * ((N1 S : ℝ) * (N2 S : ℝ) / (n : ℝ) ^ 2) =
        (N1 S : ℝ) * (N2 S : ℝ) * (1 / 70 - 1 / (2 * (n : ℝ)) + 17 / (20 * (n : ℝ) ^ 2)) := by ring
    have hmul_Z : (17 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2 * (3 + (M3456 + Mge7))) =
        (17 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2) * (3 + M3456 + Mge7) := by ring
    linarith only [hPsi_pp_sum, hPsi_diff, hkd_ge, hmul_eq, hmul_Z]
  have hZ_ge_38 := lemma5_case1_Z_ge_38 hn1 S hno_giant
  have ⟨hC_eq, hC_nonneg, hC_le_M, hC_le_W⟩ := lemma5_case1_C_bounds S
  have h1mZ : 1 - Z S / (n : ℝ) ^ 2 =
      (∑ i ∈ Sle6, (S.a i : ℝ) * (S.b i : ℝ)) / (n : ℝ) ^ 2 +
      (∑ r ∈ Sge7, (S.a r : ℝ) * (S.b r : ℝ)) / (n : ℝ) ^ 2 := by
    have hsplit : ∑ i : Fin S.k, (S.a i : ℝ) * (S.b i : ℝ) =
        (∑ i ∈ Sle6, (S.a i : ℝ) * (S.b i : ℝ)) + (∑ r ∈ Sge7, (S.a r : ℝ) * (S.b r : ℝ)) := by
      rw [← hu_67, Finset.sum_union hdisj_67]
    rw [Z_eq, hsplit, sub_div, add_div, ← sq, div_self (sq_pos_of_pos hn_pos).ne']; ring
  have hM3456_step : (17 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2) * M3456 - C3456 S ≥
      -((∑ i ∈ Sle6, (S.a i : ℝ) * (S.b i : ℝ)) / (n : ℝ) ^ 2) * C3456 S -
      ((∑ r ∈ Sge7, (S.a r : ℝ) * (S.b r : ℝ)) / (n : ℝ) ^ 2) * C3456 S := by
    have h1 : (Z S / (n : ℝ) ^ 2) * C3456 S ≤ (17 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2) * M3456 := by
      have hz0 : 0 ≤ Z S / (n : ℝ) ^ 2 := div_nonneg hZ.le (sq_nonneg _)
      calc (Z S / (n : ℝ) ^ 2) * C3456 S
          ≤ (Z S / (n : ℝ) ^ 2) * ((17 / 20 : ℝ) * M3456) := mul_le_mul_of_nonneg_left hC_le_M hz0
        _ = (17 / 20 : ℝ) * (Z S / (n : ℝ) ^ 2) * M3456 := by ring
    have h2 : (Z S / (n : ℝ) ^ 2) * C3456 S - C3456 S = -(1 - Z S / (n : ℝ) ^ 2) * C3456 S := by ring
    rw [h1mZ] at h2
    linarith only [h1, h2]
  have hge7_abs := lemma5_case1_ge7_abs hn1 S hZ hZ_ge_38 hC_nonneg hC_le_W
  have hsimplex := lemma5_case1_simplex hn S hno_giant hC_eq hC_nonneg hC_le_W
  linarith only [hR1_le, hM3456_step, hge7_abs, hsimplex]

private lemma psi_giant_clear_den (N U V S D : ℝ) (hS : S ≠ 0) (hS1 : S + 1 ≠ 0)
    (h2S1 : 2 * S + 1 ≠ 0) (h2S3 : 2 * S + 3 ≠ 0) (hN : N ≠ 0) :
    ((N - V) * (16 * (S - 2) / (5 * S * (2 * S + 1)) * D ^ 2) -
     (N - V) * (16 * (S - 1) / (5 * (S + 1) * (2 * S + 3)) * (D + 1) ^ 2) +
     (S - 1) ^ 2 / (2 * (S + 1)) +
     (2 - 3 / (2 * S)) * D -
     S * (S - 1) / (4 * N) +
     (24 - U - V) / 12) * (60 * N * S * (S + 1) * (2 * S + 1) * (2 * S + 3)) =
    192 * N * (S + 1) * (2 * S + 3) * (N - V) * (S - 2) * D ^ 2 -
    192 * N * S * (2 * S + 1) * (N - V) * (S - 1) * (D + 1) ^ 2 +
    30 * N * S * (2 * S + 1) * (2 * S + 3) * (S - 1) ^ 2 +
    30 * N * (4 * S - 3) * (S + 1) * (2 * S + 1) * (2 * S + 3) * D -
    15 * S ^ 2 * (S - 1) * (S + 1) * (2 * S + 1) * (2 * S + 3) +
    5 * (24 - U - V) * N * S * (S + 1) * (2 * S + 1) * (2 * S + 3) := by
  set M := 60 * N * S * (S + 1) * (2 * S + 1) * (2 * S + 3)
  have h1 : (N - V) * (16 * (S - 2) / (5 * S * (2 * S + 1)) * D ^ 2) * M =
      192 * N * (S + 1) * (2 * S + 3) * (N - V) * (S - 2) * D ^ 2 := by
    have hd : 5 * S * (2 * S + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hS) h2S1
    rw [show (N - V) * (16 * (S - 2) / (5 * S * (2 * S + 1)) * D ^ 2) * M =
      (192 * N * (S + 1) * (2 * S + 3) * (N - V) * (S - 2) * D ^ 2) *
      ((5 * S * (2 * S + 1)) / (5 * S * (2 * S + 1))) by simp only [M]; ring, div_self hd, mul_one]
  have h2 : (N - V) * (16 * (S - 1) / (5 * (S + 1) * (2 * S + 3)) * (D + 1) ^ 2) * M =
      192 * N * S * (2 * S + 1) * (N - V) * (S - 1) * (D + 1) ^ 2 := by
    have hd : 5 * (S + 1) * (2 * S + 3) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hS1) h2S3
    rw [show (N - V) * (16 * (S - 1) / (5 * (S + 1) * (2 * S + 3)) * (D + 1) ^ 2) * M =
      (192 * N * S * (2 * S + 1) * (N - V) * (S - 1) * (D + 1) ^ 2) *
      ((5 * (S + 1) * (2 * S + 3)) / (5 * (S + 1) * (2 * S + 3))) by simp only [M]; ring,
      div_self hd, mul_one]
  have h3 : ((S - 1) ^ 2 / (2 * (S + 1))) * M =
      30 * N * S * (2 * S + 1) * (2 * S + 3) * (S - 1) ^ 2 := by
    have hd : 2 * (S + 1) ≠ 0 := mul_ne_zero (by norm_num) hS1
    rw [show ((S - 1) ^ 2 / (2 * (S + 1))) * M =
      (30 * N * S * (2 * S + 1) * (2 * S + 3) * (S - 1) ^ 2) *
      ((2 * (S + 1)) / (2 * (S + 1))) by simp only [M]; ring, div_self hd, mul_one]
  have h4 : ((2 - 3 / (2 * S)) * D) * M =
      30 * N * (4 * S - 3) * (S + 1) * (2 * S + 1) * (2 * S + 3) * D := by
    have hd : 2 * S ≠ 0 := mul_ne_zero (by norm_num) hS
    rw [sub_mul, sub_mul,
      show 3 / (2 * S) * D * M =
      (90 * N * (S + 1) * (2 * S + 1) * (2 * S + 3) * D) * ((2 * S) / (2 * S)) by
        simp only [M]; ring, div_self hd, mul_one]
    simp only [M]; ring
  have h5 : (S * (S - 1) / (4 * N)) * M =
      15 * S ^ 2 * (S - 1) * (S + 1) * (2 * S + 1) * (2 * S + 3) := by
    have hd : 4 * N ≠ 0 := mul_ne_zero (by norm_num) hN
    rw [show (S * (S - 1) / (4 * N)) * M =
      (15 * S ^ 2 * (S - 1) * (S + 1) * (2 * S + 1) * (2 * S + 3)) *
      ((4 * N) / (4 * N)) by simp only [M]; ring, div_self hd, mul_one]
  have h6 : ((24 - U - V) / 12) * M =
      5 * (24 - U - V) * N * S * (S + 1) * (2 * S + 1) * (2 * S + 3) := by
    simp only [M]; ring
  rw [add_mul, sub_mul, add_mul, add_mul, sub_mul, h1, h2, h3, h4, h5, h6]

private lemma psi_giant_poly_nonneg {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let N := 2 * (u + v) + 1 + t
    let S := 2 * N - u - v
    let D := v - u
    0 ≤
      192 * N * (S + 1) * (2 * S + 3) * (N - v) * (S - 2) * D ^ 2 -
      192 * N * S * (2 * S + 1) * (N - v) * (S - 1) * (D + 1) ^ 2 +
      30 * N * S * (2 * S + 1) * (2 * S + 3) * (S - 1) ^ 2 +
      30 * N * (4 * S - 3) * (S + 1) * (2 * S + 1) * (2 * S + 3) * D -
      15 * S ^ 2 * (S - 1) * (S + 1) * (2 * S + 1) * (2 * S + 3) +
      5 * (24 - u - v) * N * S * (S + 1) * (2 * S + 1) * (2 * S + 3) := by
  intro N S D
  have hid :
      192 * N * (S + 1) * (2 * S + 3) * (N - v) * (S - 2) * D ^ 2 -
      192 * N * S * (2 * S + 1) * (N - v) * (S - 1) * (D + 1) ^ 2 +
      30 * N * S * (2 * S + 1) * (2 * S + 3) * (S - 1) ^ 2 +
      30 * N * (4 * S - 3) * (S + 1) * (2 * S + 1) * (2 * S + 3) * D -
      15 * S ^ 2 * (S - 1) * (S + 1) * (2 * S + 1) * (2 * S + 3) +
      5 * (24 - u - v) * N * S * (S + 1) * (2 * S + 1) * (2 * S + 3) =
      ((30348 * u ^ 4 * (u - 1) ^ 2 + 51804 * u ^ 3 * (u - 1) ^ 2 + 11517 * u ^ 2 * (u - 1) ^ 2 +
        35679 * u ^ 3 + 158637 * u ^ 2 + 100866 * u + 19080 +
        u ^ 3 * v * (17010 * (2 * u - 1) ^ 2 + 7164 * u + 105378)) +
        (50868 * u ^ 4 * v ^ 2 + 102384 * u ^ 3 * v ^ 3 + 135720 * u ^ 3 * v ^ 2 +
        227124 * u ^ 2 * v ^ 4 + 660456 * u ^ 2 * v ^ 3 + 891990 * u ^ 2 * v ^ 2 + 622971 * u ^ 2 * v +
        192456 * u * v ^ 5 + 714708 * u * v ^ 4 + 1180596 * u * v ^ 3 + 1077939 * u * v ^ 2 + 519336 * u * v +
        54540 * v ^ 6 + 241956 * v ^ 5 + 472737 * v ^ 4 + 527097 * v ^ 3 + 349182 * v ^ 2 + 126606 * v)) +
      t * ((73188 * u ^ 3 * (u - 1) ^ 2 + 93900 * u ^ 2 * (u - 1) ^ 2 +
        46659 * u ^ 3 + 136057 * u ^ 2 + 255416 * u + 68064 +
        u ^ 2 * v * (28845 * (2 * u - 1) ^ 2 + 48468 * u + 550752)) +
        (116712 * u ^ 3 * v ^ 2 + 339048 * u ^ 2 * v ^ 3 + 637128 * u ^ 2 * v ^ 2 +
        423540 * u * v ^ 4 + 1235904 * u * v ^ 3 + 1571181 * u * v ^ 2 + 1007126 * u * v +
        159012 * v ^ 5 + 584340 * v ^ 4 + 928239 * v ^ 3 + 801745 * v ^ 2 + 366188 * v)) +
      t ^ 2 * (66048 * u ^ 2 * (u - 1) ^ 2 + 60360 * u * (u - 1) ^ 2 +
        79384 * u ^ 2 + 147898 * u + 91560 +
        75264 * u ^ 3 * v + 165888 * u ^ 2 * v ^ 2 + 83832 * u ^ 2 * v +
        339456 * u * v ^ 3 + 694680 * u * v ^ 2 + 599504 * u * v +
        182784 * v ^ 4 + 529896 * v ^ 3 + 642376 * v ^ 2 + 384682 * v) +
      t ^ 3 * (26592 * u * (u - 1) ^ 2 + 18608 * u ^ 2 + 23244 * u + 56016 +
        33696 * u ^ 2 * v + 116640 * u * v ^ 2 + 119968 * u * v +
        103392 * v ^ 3 + 215984 * v ^ 2 + 176940 * v) +
      t ^ 4 * (1040 * (2 * u - 1) ^ 2 + 352 * u + 13168 +
        14464 * u * v + 28736 * v ^ 2 + 34976 * v) +
      t ^ 5 * (64 * u + 3136 * v + 768) := by
    have hfac :
        192 * N * (S + 1) * (2 * S + 3) * (N - v) * (S - 2) * D ^ 2 -
        192 * N * S * (2 * S + 1) * (N - v) * (S - 1) * (D + 1) ^ 2 +
        30 * N * S * (2 * S + 1) * (2 * S + 3) * (S - 1) ^ 2 +
        30 * N * (4 * S - 3) * (S + 1) * (2 * S + 1) * (2 * S + 3) * D -
        15 * S ^ 2 * (S - 1) * (S + 1) * (2 * S + 1) * (2 * S + 3) +
        5 * (24 - u - v) * N * S * (S + 1) * (2 * S + 1) * (2 * S + 3) =
        (192 * N * (N - v)) *
          ((S + 1) * (2 * S + 3) * (S - 2) * D ^ 2 - S * (2 * S + 1) * (S - 1) * (D + 1) ^ 2) +
        (5 * (2 * S + 1) * (2 * S + 3)) *
          (6 * N * S * (S - 1) ^ 2 + 6 * N * (4 * S - 3) * (S + 1) * D -
            3 * S ^ 2 * (S - 1) * (S + 1) + (24 - u - v) * N * S * (S + 1)) := by ring
    rw [hfac]
    let a0 : ℝ := 768 * u ^ 2 + 1152 * u * v + 768 * u + 384 * v ^ 2 + 576 * v + 192
    let a1 : ℝ := 768 * u + 576 * v + 384
    let a2 : ℝ := 192
    let b0 : ℝ := 126 * u ^ 4 + 216 * u ^ 3 * v + 150 * u ^ 3 - 36 * u ^ 2 * v ^ 2 +
      30 * u ^ 2 * v + 5 * u ^ 2 - 216 * u * v ^ 3 - 366 * u * v ^ 2 - 178 * u * v - 37 * u -
      90 * v ^ 4 - 246 * v ^ 3 - 223 * v ^ 2 - 77 * v - 10
    let b1 : ℝ := 240 * u ^ 3 + 192 * u ^ 2 * v + 160 * u ^ 2 - 240 * u * v ^ 2 -
      224 * u * v - 56 * u - 192 * v ^ 3 - 368 * v ^ 2 - 208 * v - 38
    let b2 : ℝ := 152 * u ^ 2 - 16 * u * v + 16 * u - 136 * v ^ 2 - 160 * v - 44
    let b3 : ℝ := 32 * u - 32 * v - 16
    let c0 : ℝ := 180 * u ^ 2 + 360 * u * v + 360 * u + 180 * v ^ 2 + 360 * v + 175
    let c1 : ℝ := 240 * u + 240 * v + 240
    let c2 : ℝ := 80
    let d0 : ℝ := -369 * u ^ 4 - 612 * u ^ 3 * v - 489 * u ^ 3 + 378 * u ^ 2 * v ^ 2 +
      189 * u ^ 2 * v + 198 * u ^ 2 + 1116 * u * v ^ 3 + 1845 * u * v ^ 2 + 1368 * u * v +
      414 * u + 495 * v ^ 4 + 1167 * v ^ 3 + 1170 * v ^ 2 + 594 * v + 120
    let d1 : ℝ := -663 * u ^ 3 - 405 * u ^ 2 * v - 437 * u ^ 2 + 1179 * u * v ^ 2 +
      1130 * u * v + 488 * u + 921 * v ^ 3 + 1567 * v ^ 2 + 1076 * v + 288
    let d2 : ℝ := -392 * u ^ 2 + 176 * u * v - 2 * u + 568 * v ^ 2 + 598 * v + 216
    let d3 : ℝ := -76 * u + 116 * v + 48
    have h1a : 192 * N * (N - v) = a0 + a1 * t + a2 * t ^ 2 := by simp only [N, a0, a1, a2]; ring
    have h1b : (S + 1) * (2 * S + 3) * (S - 2) * D ^ 2 - S * (2 * S + 1) * (S - 1) * (D + 1) ^ 2 =
        b0 + b1 * t + b2 * t ^ 2 + b3 * t ^ 3 := by simp only [S, N, D, b0, b1, b2, b3]; ring
    have h2a : 5 * (2 * S + 1) * (2 * S + 3) = c0 + c1 * t + c2 * t ^ 2 := by
      simp only [S, N, c0, c1, c2]; ring
    have h2b : 6 * N * S * (S - 1) ^ 2 + 6 * N * (4 * S - 3) * (S + 1) * D -
        3 * S ^ 2 * (S - 1) * (S + 1) + (24 - u - v) * N * S * (S + 1) =
        d0 + d1 * t + d2 * t ^ 2 + d3 * t ^ 3 := by simp only [S, N, D, d0, d1, d2, d3]; ring
    rw [h1a, h1b, h2a, h2b]
    have hsym : (a0 + a1 * t + a2 * t ^ 2) * (b0 + b1 * t + b2 * t ^ 2 + b3 * t ^ 3) +
        (c0 + c1 * t + c2 * t ^ 2) * (d0 + d1 * t + d2 * t ^ 2 + d3 * t ^ 3) =
        (a0 * b0 + c0 * d0) +
        t * (a0 * b1 + a1 * b0 + c0 * d1 + c1 * d0) +
        t ^ 2 * (a0 * b2 + a1 * b1 + a2 * b0 + c0 * d2 + c1 * d1 + c2 * d0) +
        t ^ 3 * (a0 * b3 + a1 * b2 + a2 * b1 + c0 * d3 + c1 * d2 + c2 * d1) +
        t ^ 4 * (a1 * b3 + a2 * b2 + c1 * d3 + c2 * d2) +
        t ^ 5 * (a2 * b3 + c2 * d3) := by ring
    rw [hsym]
    have hk0 : a0 * b0 + c0 * d0 =
        (30348 * u ^ 4 * (u - 1) ^ 2 + 51804 * u ^ 3 * (u - 1) ^ 2 + 11517 * u ^ 2 * (u - 1) ^ 2 +
          35679 * u ^ 3 + 158637 * u ^ 2 + 100866 * u + 19080 +
          u ^ 3 * v * (17010 * (2 * u - 1) ^ 2 + 7164 * u + 105378)) +
        (50868 * u ^ 4 * v ^ 2 + 102384 * u ^ 3 * v ^ 3 + 135720 * u ^ 3 * v ^ 2 +
          227124 * u ^ 2 * v ^ 4 + 660456 * u ^ 2 * v ^ 3 + 891990 * u ^ 2 * v ^ 2 + 622971 * u ^ 2 * v +
          192456 * u * v ^ 5 + 714708 * u * v ^ 4 + 1180596 * u * v ^ 3 + 1077939 * u * v ^ 2 + 519336 * u * v +
          54540 * v ^ 6 + 241956 * v ^ 5 + 472737 * v ^ 4 + 527097 * v ^ 3 + 349182 * v ^ 2 + 126606 * v) := by
      simp only [a0, b0, c0, d0]; ring
    have hk1 : a0 * b1 + a1 * b0 + c0 * d1 + c1 * d0 =
        (73188 * u ^ 3 * (u - 1) ^ 2 + 93900 * u ^ 2 * (u - 1) ^ 2 +
          46659 * u ^ 3 + 136057 * u ^ 2 + 255416 * u + 68064 +
          u ^ 2 * v * (28845 * (2 * u - 1) ^ 2 + 48468 * u + 550752)) +
        (116712 * u ^ 3 * v ^ 2 + 339048 * u ^ 2 * v ^ 3 + 637128 * u ^ 2 * v ^ 2 +
          423540 * u * v ^ 4 + 1235904 * u * v ^ 3 + 1571181 * u * v ^ 2 + 1007126 * u * v +
          159012 * v ^ 5 + 584340 * v ^ 4 + 928239 * v ^ 3 + 801745 * v ^ 2 + 366188 * v) := by
      simp only [a0, a1, b0, b1, c0, c1, d0, d1]; ring
    have hk2 : a0 * b2 + a1 * b1 + a2 * b0 + c0 * d2 + c1 * d1 + c2 * d0 =
        66048 * u ^ 2 * (u - 1) ^ 2 + 60360 * u * (u - 1) ^ 2 +
        79384 * u ^ 2 + 147898 * u + 91560 +
        75264 * u ^ 3 * v + 165888 * u ^ 2 * v ^ 2 + 83832 * u ^ 2 * v +
        339456 * u * v ^ 3 + 694680 * u * v ^ 2 + 599504 * u * v +
        182784 * v ^ 4 + 529896 * v ^ 3 + 642376 * v ^ 2 + 384682 * v := by
      simp only [a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2]; ring
    have hk3 : a0 * b3 + a1 * b2 + a2 * b1 + c0 * d3 + c1 * d2 + c2 * d1 =
        26592 * u * (u - 1) ^ 2 + 18608 * u ^ 2 + 23244 * u + 56016 +
        33696 * u ^ 2 * v + 116640 * u * v ^ 2 + 119968 * u * v +
        103392 * v ^ 3 + 215984 * v ^ 2 + 176940 * v := by
      simp only [a0, a1, a2, b1, b2, b3, c0, c1, c2, d1, d2, d3]; ring
    have hk4 : a1 * b3 + a2 * b2 + c1 * d3 + c2 * d2 =
        1040 * (2 * u - 1) ^ 2 + 352 * u + 13168 +
        14464 * u * v + 28736 * v ^ 2 + 34976 * v := by
      simp only [a1, a2, b2, b3, c1, c2, d2, d3]; ring
    have hk5 : a2 * b3 + c2 * d3 = 64 * u + 3136 * v + 768 := by
      simp only [a2, b3, c2, d3]; ring
    rw [hk0, hk1, hk2, hk3, hk4, hk5]
  rw [hid]
  (repeat (first | with_reducible assumption | with_reducible apply add_nonneg_real | with_reducible exact sq_nonneg_real _ | with_reducible apply pow_nonneg_real | with_reducible apply mul_nonneg_real | with_reducible exact ofNat_nonneg_real _))

/-- Giant-component lower bound (13): `Ψ(n - u_s, n - v_s, n) ≥ (u_s + v_s)/12 - 2`
for all `n ≥ 17`, `1 ≤ u_s + v_s`, and `2(u_s + v_s) < n`. -/
private lemma psi_giant_lower_bound {n u_s v_s : ℕ} (hn : 17 ≤ n)
    (hr1 : 1 ≤ u_s + v_s) (hr2 : 2 * (u_s + v_s) < n) :
    ((u_s + v_s : ℕ) : ℝ) / 12 - 2 ≤ Psi (n - u_s) (n - v_s) n := by
  have hu_le : u_s ≤ n := by omega
  have hv_le : v_s ≤ n := by omega
  set a0 := n - u_s
  set b0 := n - v_s
  have hs0_ge7 : 7 ≤ a0 + b0 := by omega
  set nR : ℝ := (n : ℝ)
  set uR : ℝ := (u_s : ℝ)
  set vR : ℝ := (v_s : ℝ)
  have ha0R : (a0 : ℝ) = nR - uR := by
    simp only [a0, nR, uR]; rw [Nat.cast_sub hu_le]
  have hb0R : (b0 : ℝ) = nR - vR := by
    simp only [b0, nR, vR]; rw [Nat.cast_sub hv_le]
  have hs0R : ((a0 + b0 : ℕ) : ℝ) = 2 * nR - uR - vR := by
    push_cast; rw [ha0R, hb0R]; ring
  have h2r_lt : 2 * (uR + vR) < nR := by
    change (2 : ℝ) * ((u_s : ℝ) + (v_s : ℝ)) < (n : ℝ); exact_mod_cast hr2
  have hn17 : (17 : ℝ) ≤ nR := by change (17 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  set S : ℝ := 2 * nR - uR - vR
  set D : ℝ := vR - uR
  have hN_pos : (0 : ℝ) < nR := by linarith only [hn17]
  have hS_pos : (0 : ℝ) < S := by simp only [S]; linarith only [h2r_lt, hn17]
  have hden : (0 : ℝ) < 60 * nR * S * (S + 1) * (2 * S + 1) * (2 * S + 3) := by positivity
  suffices hnum : 0 ≤ (Psi (n - u_s) (n - v_s) n - ((u_s + v_s : ℕ) : ℝ) / 12 + 2) *
      (60 * nR * S * (S + 1) * (2 * S + 1) * (2 * S + 3)) by
    have h := nonneg_of_mul_nonneg_left hnum hden
    linarith only [h]
  have hs1 : (((a0 + 1) + b0 : ℕ) : ℝ) = S + 1 := by
    simp only [S]; push_cast; rw [ha0R, hb0R]; ring
  have hd0 : (a0 : ℝ) - (b0 : ℝ) = D := by simp only [D]; rw [ha0R, hb0R]; ring
  have hd1 : ((a0 + 1 : ℕ) : ℝ) - (b0 : ℝ) = D + 1 := by
    simp only [D]; push_cast; rw [ha0R, hb0R]; ring
  have hPsi_rew : Psi (n - u_s) (n - v_s) n - ((u_s + v_s : ℕ) : ℝ) / 12 + 2 =
      (nR - vR) * (16 * (S - 2) / (5 * S * (2 * S + 1)) * D ^ 2) -
      (nR - vR) * (16 * (S - 1) / (5 * (S + 1) * (2 * S + 3)) * (D + 1) ^ 2) +
      (S - 1) ^ 2 / (2 * (S + 1)) +
      (2 - 3 / (2 * S)) * D -
      S * (S - 1) / (4 * nR) +
      (24 - uR - vR) / 12 := by
    simp only [Psi, Psi_inf]
    change (b0 : ℝ) * (fFun a0 b0 - fFun (a0 + 1) b0) +
        (((a0 + b0 : ℕ) : ℝ) - 1) ^ 2 / (2 * (((a0 + b0 : ℕ) : ℝ) + 1)) +
        theta (a0 + b0) * ((a0 : ℝ) - (b0 : ℝ)) -
        ((a0 + b0 : ℕ) : ℝ) * (((a0 + b0 : ℕ) : ℝ) - 1) / (4 * nR) -
        ((u_s + v_s : ℕ) : ℝ) / 12 + 2 = _
    rw [fFun_of_ge_three (by omega), fFun_of_ge_three (by omega), theta_of_ge_seven hs0_ge7,
      hs0R, hs1, hd0, hd1, hb0R]
    unfold gFun
    have huvR : ((u_s + v_s : ℕ) : ℝ) = uR + vR := by simp only [uR, vR]; push_cast; ring
    rw [huvR, show 2 * (S + 1) + 1 = 2 * S + 3 by ring, show S + 1 - 2 = S - 1 by ring]
    ring
  rw [hPsi_rew, psi_giant_clear_den nR uR vR S D hS_pos.ne' (by linarith only [hS_pos])
    (by linarith only [hS_pos]) (by linarith only [hS_pos]) hN_pos.ne']
  set t : ℝ := nR - (2 * (uR + vR) + 1)
  have ht : 0 ≤ t := by
    have hnat : 2 * (u_s + v_s) + 1 ≤ n := by omega
    have hcast : 2 * ((u_s : ℝ) + (v_s : ℝ)) + 1 ≤ (n : ℝ) := by exact_mod_cast hnat
    simp only [t, nR, uR, vR]; linarith only [hcast]
  have hn_t : nR = 2 * (uR + vR) + 1 + t := by simp only [t]; ring
  have hpoly := psi_giant_poly_nonneg ht (Nat.cast_nonneg u_s) (Nat.cast_nonneg v_s)
  dsimp only at hpoly
  have hS_eq : S = 2 * (2 * (uR + vR) + 1 + t) - uR - vR := by simp only [S, hn_t]
  have hD_eq : D = vR - uR := rfl
  rw [hS_eq, hD_eq, hn_t]
  exact hpoly

private lemma lemma5_case2_affine {nR rR u : ℝ} (hnR17 : 17 ≤ nR) (hr_pos : 0 < rR)
    (hr_lt : 2 * rR < nR) (hu0 : 0 ≤ u) (hu_le : u ≤ rR) :
    let x := rR / nR
    0 ≤ u * (rR / 12 - 2) + (51 / 64 : ℝ) * u +
        (17 / 20 : ℝ) * rR * (1 - x / 2) * (2 - 2 * x) -
        (17 / 40 : ℝ) * (rR - u) - rR / 32 := by
  intro x
  have hn_pos : 0 < nR := by linarith only [hnR17]
  have hx_pos : 0 < x := div_pos hr_pos hn_pos
  have hx_lt : x < 1 / 2 := by rw [div_lt_iff₀ hn_pos]; linarith only [hr_lt]
  let T : ℝ → ℝ := fun v =>
    v * (rR / 12 - 2) + (51 / 64 : ℝ) * v +
      (17 / 20 : ℝ) * rR * (1 - x / 2) * (2 - 2 * x) -
      (17 / 40 : ℝ) * (rR - v) - rR / 32
  change 0 ≤ T u
  have hT0 : 0 ≤ T 0 := by
    have h1 : T 0 = rR * ((17 / 20 : ℝ) * (1 - x / 2) * (2 - 2 * x) - 17 / 40 - 1 / 32) := by
      simp only [T]; ring
    rw [h1]
    have hfac : (29 / 160 : ℝ) ≤ (17 / 20 : ℝ) * (1 - x / 2) * (2 - 2 * x) - 17 / 40 - 1 / 32 := by
      nlinarith only [hx_pos, hx_lt]
    nlinarith only [hfac, hr_pos]
  have hTr : 0 ≤ T rR := by
    have h17x : 17 * x ≤ rR := by
      have hrx : rR = x * nR := (div_mul_cancel₀ rR hn_pos.ne').symm
      nlinarith only [hrx, hnR17, hx_pos]
    have hfac : (17 / 20 : ℝ) * (x - 2 / 3) ^ 2 + 253 / 2880 ≤
        rR / 12 - 2 + 51 / 64 + (17 / 20 : ℝ) * (1 - x / 2) * (2 - 2 * x) - 1 / 32 := by
      have hid : (17 / 12 : ℝ) * x - 2 + 51 / 64 + (17 / 20 : ℝ) * (1 - x / 2) * (2 - 2 * x) - 1 / 32 =
          (17 / 20 : ℝ) * (x - 2 / 3) ^ 2 + 253 / 2880 := by ring
      linarith only [h17x, hid]
    have hT_eq : T rR = rR *
        (rR / 12 - 2 + 51 / 64 + (17 / 20 : ℝ) * (1 - x / 2) * (2 - 2 * x) - 1 / 32) := by
      simp only [T]; ring
    rw [hT_eq]
    have hpos_f : 0 ≤ (17 / 20 : ℝ) * (x - 2 / 3) ^ 2 + 253 / 2880 :=
      add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)
    nlinarith only [hfac, hpos_f, hr_pos]
  have hT_conv : T u = (1 - u / rR) * T 0 + (u / rR) * T rR := by
    have h1 : (u / rR) * rR = u := div_mul_cancel₀ u hr_pos.ne'
    simp only [T]
    have hdiff : (1 - u / rR) * (0 * (rR / 12 - 2) + 51 / 64 * 0 +
          17 / 20 * rR * (1 - x / 2) * (2 - 2 * x) - 17 / 40 * (rR - 0) - rR / 32) +
        u / rR * (rR * (rR / 12 - 2) + 51 / 64 * rR +
          17 / 20 * rR * (1 - x / 2) * (2 - 2 * x) - 17 / 40 * (rR - rR) - rR / 32) -
        (u * (rR / 12 - 2) + 51 / 64 * u +
          17 / 20 * rR * (1 - x / 2) * (2 - 2 * x) - 17 / 40 * (rR - u) - rR / 32) =
        ((u / rR) * rR - u) * (rR / 12 - 2 + 51 / 64 + 17 / 40) := by ring
    rw [h1, sub_self, zero_mul] at hdiff
    linarith only [hdiff]
  rw [hT_conv]
  have h1 : 0 ≤ 1 - u / rR := by rw [sub_nonneg, div_le_one hr_pos]; exact hu_le
  have h2 : 0 ≤ u / rR := div_nonneg hu0 hr_pos.le
  exact add_nonneg (mul_nonneg h1 hT0) (mul_nonneg h2 hTr)

/-- Lemma 5, Case 2: Giant component (`∃ i₀, 3 n < 2 s_{i₀}`). -/
lemma lemma5_case2 {n : ℕ} (hn : 17 ≤ n) (S : BipState n n) (hk : 2 ≤ S.k)
    (i₀ : Fin S.k) (hgiant : 3 * n < 2 * s S i₀) :
    0 ≤ C_star S + D_star S := by
  have hn1 : 1 ≤ n := by omega
  have hZ : 0 < Z S := Z_pos hn1 hn1 S hk
  have hnR17 : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hi₀_S3 : i₀ ∈ S3 S := by
    simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hs0_ge7 : 7 ≤ s S i₀ := by omega
  have ha0_le : S.a i₀ ≤ n := by
    have := Finset.single_le_sum (f := S.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    rw [S.sum_a] at this; exact this
  have hb0_le : S.b i₀ ≤ n := by
    have := Finset.single_le_sum (f := S.b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    rw [S.sum_b] at this; exact this
  let u_s := n - S.a i₀
  let v_s := n - S.b i₀
  let r := u_s + v_s
  have ha0_eq : S.a i₀ = n - u_s := by omega
  have hb0_eq : S.b i₀ = n - v_s := by omega
  have hs0_eq : s S i₀ = 2 * n - r := by unfold s; omega
  have hsum_rest_nat : ∑ j ∈ Finset.univ.erase i₀, s S j = r := by
    have h := sum_s_nat S
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h
    omega
  have hr_pos_nat : 1 ≤ r := by
    have hcard : 1 ≤ (Finset.univ.erase i₀ : Finset (Fin S.k)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.card_pos.mp hcard with ⟨j, hj⟩
    have hle := Finset.single_le_sum (f := s S) (fun _ _ => Nat.zero_le _) hj
    have hpos := s_pos S j
    omega
  have hr_ub_nat : 2 * r < n := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hS3_rest_le : ∀ j ∈ (S3 S).erase i₀, 2 * s S j ≤ 3 * n := by
    intro j hj
    have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    have hle : s S j ≤ r := by
      rw [← hsum_rest_nat]
      exact Finset.single_le_sum (f := s S) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    omega
  -- 1. Non-giant components `j ∈ S₃ \ {i₀}` absorbed via Lemma 4
  have hPsi_pp_rest : 0 ≤ ∑ j ∈ (S3 S).erase i₀,
      ((mL S : ℝ) * Psi_pp (S.a j) (S.b j) n + (mR S : ℝ) * Psi_pp (S.b j) (S.a j) n) := by
    refine Finset.sum_nonneg (fun j hj => ?_)
    have hj3 : j ∈ S3 S := Finset.mem_of_mem_erase hj
    have hs3 : 3 ≤ s S j := (Finset.mem_filter.mp hj3).2
    have hv := S.bip_valid j (by unfold s at hs3; omega)
    have hub := hS3_rest_le j hj
    have h1 := lemma4_psi_pp_nonneg hn hs3 hub hv
    have h2 := lemma4_psi_pp_nonneg hn (by unfold s at hs3; omega) (by unfold s at hub; omega) ⟨hv.2, hv.1⟩
    positivity
  have hN1R : (N1 S : ℝ) = (mL S : ℝ) + (mR S : ℝ) := by exact_mod_cast N1_eq_mL_add_mR S
  have hPsi_rest_eq :
      (∑ j ∈ (S3 S).erase i₀, ((mL S : ℝ) * Psi (S.a j) (S.b j) n + (mR S : ℝ) * Psi (S.b j) (S.a j) n)) +
      ((N1 S : ℝ) / (4 * (n : ℝ))) * (∑ j ∈ (S3 S).erase i₀, (d S j) ^ 2) +
      gammaB * (((N1 S : ℝ) * ∑ j ∈ (S3 S).erase i₀, (S.a j : ℝ) * S.b j) / (n : ℝ) ^ 2) =
      ∑ j ∈ (S3 S).erase i₀,
        ((mL S : ℝ) * Psi_pp (S.a j) (S.b j) n + (mR S : ℝ) * Psi_pp (S.b j) (S.a j) n) := by
    have hgam : gammaB * (((N1 S : ℝ) * ∑ j ∈ (S3 S).erase i₀, (S.a j : ℝ) * S.b j) / (n : ℝ) ^ 2) =
        ∑ j ∈ (S3 S).erase i₀, (N1 S : ℝ) * (gammaB * ((S.a j : ℝ) * S.b j) / (n : ℝ) ^ 2) := by
      have hpull : ∑ j ∈ (S3 S).erase i₀, (N1 S : ℝ) * (gammaB * ((S.a j : ℝ) * S.b j) / (n : ℝ) ^ 2) =
          ((N1 S : ℝ) * gammaB / (n : ℝ) ^ 2) * ∑ j ∈ (S3 S).erase i₀, (S.a j : ℝ) * S.b j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hpull]; ring
    rw [Finset.mul_sum, hgam, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold Psi Psi_pp d
    rw [hN1R, add_comm (S.b j) (S.a j)]
    ring
  have hab_le_s2 : ∀ i : Fin S.k, (S.a i : ℝ) * (S.b i : ℝ) ≤ (s S i : ℝ) ^ 2 / 4 := by
    intro i; simp only [s, Nat.cast_add]; nlinarith only [sq_nonneg ((S.a i : ℝ) - S.b i)]
  have hrest_sq_le : ∑ j ∈ Finset.univ.erase i₀, (s S j : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by
    have hsumR : ∑ j ∈ Finset.univ.erase i₀, (s S j : ℝ) = (r : ℝ) := by exact_mod_cast hsum_rest_nat
    calc ∑ j ∈ Finset.univ.erase i₀, (s S j : ℝ) ^ 2
        ≤ ∑ j ∈ Finset.univ.erase i₀, (r : ℝ) * (s S j : ℝ) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hle : (s S j : ℝ) ≤ (r : ℝ) := by
            rw [← hsumR]; exact Finset.single_le_sum (fun x _ => Nat.cast_nonneg _) hj
          nlinarith only [hle, s_pos_real S j]
      _ = (r : ℝ) * ∑ j ∈ Finset.univ.erase i₀, (s S j : ℝ) := by rw [← Finset.mul_sum]
      _ = (r : ℝ) ^ 2 := by rw [hsumR]; ring
  have hrest_ab_le : ∑ j ∈ Finset.univ.erase i₀, (S.a j : ℝ) * (S.b j : ℝ) ≤ (r : ℝ) ^ 2 / 4 := by
    calc ∑ j ∈ Finset.univ.erase i₀, (S.a j : ℝ) * (S.b j : ℝ)
        ≤ ∑ j ∈ Finset.univ.erase i₀, (s S j : ℝ) ^ 2 / 4 :=
          Finset.sum_le_sum (fun j _ => hab_le_s2 j)
      _ = (∑ j ∈ Finset.univ.erase i₀, (s S j : ℝ) ^ 2) / 4 := by rw [← Finset.sum_div]
      _ ≤ (r : ℝ) ^ 2 / 4 := by linarith only [hrest_sq_le]
  have hS3_ab_le : ∑ j ∈ (S3 S).erase i₀, (S.a j : ℝ) * (S.b j : ℝ) ≤ (n : ℝ) ^ 2 / 16 := by
    have hsub : (S3 S).erase i₀ ⊆ Finset.univ.erase i₀ :=
      Finset.erase_subset_erase i₀ (Finset.subset_univ _)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (S.a j : ℝ) * (S.b j : ℝ))
      hsub (fun j _ _ => by positivity)
    have hrn : 2 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr_ub_nat.le
    nlinarith only [h1, hrest_ab_le, hrn, hr_pos]
  have hN1_rem : (51 / 64 : ℝ) * (N1 S : ℝ) ≤
      gammaB * (N1 S : ℝ) -
        gammaB * (((N1 S : ℝ) * ∑ j ∈ (S3 S).erase i₀, (S.a j : ℝ) * S.b j) / (n : ℝ) ^ 2) := by
    unfold gammaB
    have hmul : (N1 S : ℝ) * (∑ j ∈ (S3 S).erase i₀, (S.a j : ℝ) * (S.b j : ℝ)) / (n : ℝ) ^ 2 ≤
        (1 / 16 : ℝ) * (N1 S : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
      nlinarith only [hS3_ab_le, Nat.cast_nonneg (α := ℝ) (N1 S)]
    linarith only [hmul]
  -- 2. Giant component `Ψ(a₀, b₀, n)` and `Ψ(b₀, a₀, n)` lower bound `(r/12 - 2)`
  have hPsi_g1 : (r : ℝ) / 12 - 2 ≤ Psi (S.a i₀) (S.b i₀) n := by
    rw [ha0_eq, hb0_eq]; exact psi_giant_lower_bound hn hr_pos_nat hr_ub_nat
  have hPsi_g2 : (r : ℝ) / 12 - 2 ≤ Psi (S.b i₀) (S.a i₀) n := by
    rw [ha0_eq, hb0_eq]
    have h := psi_giant_lower_bound hn (by omega : 1 ≤ v_s + u_s) (by omega : 2 * (v_s + u_s) < n)
    have hcomm : ((v_s + u_s : ℕ) : ℝ) = (r : ℝ) := by simp only [r]; push_cast; ring
    rwa [hcomm] at h
  have hPsi_giant_sum : (N1 S : ℝ) * ((r : ℝ) / 12 - 2) ≤
      (mL S : ℝ) * Psi (S.a i₀) (S.b i₀) n + (mR S : ℝ) * Psi (S.b i₀) (S.a i₀) n := by
    rw [hN1R, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hPsi_g1 (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hPsi_g2 (Nat.cast_nonneg _))
  -- 3. Bounds on remaining terms: `C*`, `C_{3456}`, `Z`, `k`
  have hN123_sum : (N1 S : ℝ) + 2 * (N2 S : ℝ) + ∑ j ∈ (S3 S).erase i₀, (s S j : ℝ) = (r : ℝ) := by
    have htot := sum_s_real S
    rw [sum_split_S123 S (fun i => (s S i : ℝ)), ← Finset.add_sum_erase _ _ hi₀_S3] at htot
    have h1 : ∑ i ∈ S1 S, (s S i : ℝ) = (N1 S : ℝ) := by
      have ht : ∀ i ∈ S1 S, (s S i : ℝ) = 1 := fun i hi => by
        have : s S i = 1 := (Finset.mem_filter.mp hi).2; simp [this]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, S1_card, nsmul_eq_mul, mul_one]
    have h2 : ∑ i ∈ S2 S, (s S i : ℝ) = 2 * (N2 S : ℝ) := by
      have ht : ∀ i ∈ S2 S, (s S i : ℝ) = 2 := fun i hi => by
        have : s S i = 2 := (Finset.mem_filter.mp hi).2; simp [this]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]; unfold N2; ring
    have hs0R : (s S i₀ : ℝ) = 2 * (n : ℝ) - (r : ℝ) := by
      rw [hs0_eq, Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, h2, hs0R] at htot; linarith only [htot]
  have hN1_le_r : (N1 S : ℝ) ≤ (r : ℝ) := by
    have h1 : (0 : ℝ) ≤ 2 * (N2 S : ℝ) := by positivity
    have h2 : 0 ≤ ∑ j ∈ (S3 S).erase i₀, (s S j : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    linarith only [hN123_sum, h1, h2]
  have hCstar_lb : -(r : ℝ) / 32 ≤ C_star S := by
    unfold C_star
    have hN12 : (N1 S : ℝ) * (N2 S : ℝ) ≤ (r : ℝ) ^ 2 / 8 := by
      have hsum_le : (N1 S : ℝ) + 2 * (N2 S : ℝ) ≤ (r : ℝ) := by
        have h2 : 0 ≤ ∑ j ∈ (S3 S).erase i₀, (s S j : ℝ) :=
          Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
        linarith only [hN123_sum, h2]
      have h0 : 0 ≤ (N1 S : ℝ) + 2 * (N2 S : ℝ) := by positivity
      nlinarith only [hsum_le, h0, sq_nonneg ((N1 S : ℝ) - 2 * (N2 S : ℝ))]
    have hpos1 : 0 ≤ (N1 S : ℝ) * (N2 S : ℝ) / 70 := by positivity
    have hrn : 2 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr_ub_nat.le
    have hdiv : (N1 S : ℝ) * (N2 S : ℝ) / (2 * (n : ℝ)) ≤ (r : ℝ) / 32 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
      nlinarith only [hN12, hrn, hr_pos]
    rw [mul_sub, mul_one_div, mul_one_div]
    linarith only [hpos1, hdiv]
  have hC3456_ub : C3456 S ≤ (17 / 40 : ℝ) * ((r : ℝ) - (N1 S : ℝ)) := by
    unfold C3456
    rw [← Finset.add_sum_erase _ _ hi₀_S3, cCost_of_ge_seven hs0_ge7, zero_add]
    have h1 : ∑ j ∈ (S3 S).erase i₀, cCost (s S j) (d S j) ≤
        ∑ j ∈ (S3 S).erase i₀, (17 / 40 : ℝ) * (s S j : ℝ) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      by_cases hj7 : 7 ≤ s S j
      · rw [cCost_of_ge_seven hj7]; positivity
      · exact (small_component_bounds (S.pos_size j) (by unfold s at hj7; omega) (S.bip_valid j)).2.1
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ j ∈ (S3 S).erase i₀, (s S j : ℝ) ≤ (r : ℝ) - (N1 S : ℝ) := by
      have hN2 : (0 : ℝ) ≤ 2 * (N2 S : ℝ) := by positivity
      linarith only [hN123_sum, hN2]
    linarith only [h1, h2]
  have hZ_lb : (r : ℝ) * ((n : ℝ) - (r : ℝ) / 2) ≤ Z S := by
    rw [Z_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have ha0b0 := hab_le_s2 i₀
    have hs0R : (s S i₀ : ℝ) = 2 * (n : ℝ) - (r : ℝ) := by
      rw [hs0_eq, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hs0R] at ha0b0
    nlinarith only [ha0b0, hrest_ab_le]
  have hk_le : S.k ≤ 1 + r := by
    have h1 : (Finset.univ.erase i₀ : Finset (Fin S.k)).card ≤
        ∑ j ∈ Finset.univ.erase i₀, s S j := by
      calc (Finset.univ.erase i₀ : Finset (Fin S.k)).card
          = ∑ _j ∈ Finset.univ.erase i₀, 1 := by simp
        _ ≤ ∑ j ∈ Finset.univ.erase i₀, s S j := Finset.sum_le_sum (fun j _ => s_pos S j)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      hsum_rest_nat] at h1
    omega
  have h2nk3 : 2 * ((n : ℝ) - (r : ℝ)) ≤ 2 * ((n : ℝ) - (S.k : ℝ)) + 3 := by
    have hcast : (S.k : ℝ) ≤ 1 + (r : ℝ) := by exact_mod_cast hk_le
    linarith only [hcast]
  -- 4. Combine into affine function `T(N₁)` on `[0, r]`
  let x : ℝ := (r : ℝ) / (n : ℝ)
  have h2r_lt : 2 * (r : ℝ) < (n : ℝ) := by exact_mod_cast hr_ub_nat
  have hB_term_lb : (17 / 20 : ℝ) * (r : ℝ) * (1 - x / 2) * (2 - 2 * x) ≤
      gammaB * ((Z S / (n : ℝ) ^ 2) * (2 * ((n : ℝ) - (S.k : ℝ)) + 3)) := by
    unfold gammaB
    have hnr_pos : 0 < 2 * ((n : ℝ) - (r : ℝ)) := by linarith only [h2r_lt, hr_pos]
    have hZ_div : (r : ℝ) * (1 - x / 2) / (n : ℝ) ≤ Z S / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hn_pos (sq_pos_of_pos hn_pos)]
      have hl : (r : ℝ) * (1 - x / 2) * (n : ℝ) ^ 2 = (n : ℝ) * ((r : ℝ) * ((n : ℝ) - (r : ℝ) / 2)) := by
        have hxn : x * (n : ℝ) = (r : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
        have h1 : (r : ℝ) * (1 - x / 2) * (n : ℝ) ^ 2 =
            (n : ℝ) * ((r : ℝ) * ((n : ℝ) - (x * (n : ℝ)) / 2)) := by ring
        rw [h1, hxn]
      nlinarith only [hl, hZ_lb, hn_pos]
    have hprod : ((r : ℝ) * (1 - x / 2) / (n : ℝ)) * (2 * ((n : ℝ) - (r : ℝ))) ≤
        (Z S / (n : ℝ) ^ 2) * (2 * ((n : ℝ) - (S.k : ℝ)) + 3) :=
      mul_le_mul hZ_div h2nk3 hnr_pos.le (div_nonneg hZ.le (sq_nonneg _))
    have hid : ((r : ℝ) * (1 - x / 2) / (n : ℝ)) * (2 * ((n : ℝ) - (r : ℝ))) =
        (r : ℝ) * (1 - x / 2) * (2 - 2 * x) := by
      have h1 : (2 * ((n : ℝ) - (r : ℝ))) / (n : ℝ) = 2 - 2 * x := by
        simp only [x]; rw [mul_sub, sub_div, mul_div_assoc, div_self hn_pos.ne', mul_one, mul_div_assoc]
      rw [div_mul_eq_mul_div, mul_div_assoc, h1]
    linarith only [hprod, hid]
  have hkd_lb : ((N1 S : ℝ) / (4 * (n : ℝ))) * (∑ j ∈ (S3 S).erase i₀, (d S j) ^ 2) ≤
      ((S.k : ℝ) / (4 * (n : ℝ))) * (∑ j ∈ S3 S, (d S j) ^ 2) := by
    have hk_ge_N1 : (N1 S : ℝ) ≤ (S.k : ℝ) := by
      have hnat : N1 S ≤ S.k := by
        unfold N1
        calc (Finset.univ.filter (fun i : Fin S.k => s S i = 1)).card
            ≤ (Finset.univ : Finset (Fin S.k)).card := Finset.card_filter_le _ _
          _ = S.k := by simp
      exact_mod_cast hnat
    have hsum_ge : ∑ j ∈ (S3 S).erase i₀, (d S j) ^ 2 ≤ ∑ j ∈ S3 S, (d S j) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ hi₀_S3]; linarith only [sq_nonneg (d S i₀)]
    have h1 : ((N1 S : ℝ) / (4 * (n : ℝ))) * (∑ j ∈ (S3 S).erase i₀, (d S j) ^ 2) ≤
        ((S.k : ℝ) / (4 * (n : ℝ))) * (∑ j ∈ (S3 S).erase i₀, (d S j) ^ 2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk_ge_N1 (by linarith only [hn_pos]))
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have h2 : ((S.k : ℝ) / (4 * (n : ℝ))) * (∑ j ∈ (S3 S).erase i₀, (d S j) ^ 2) ≤
        ((S.k : ℝ) / (4 * (n : ℝ))) * (∑ j ∈ S3 S, (d S j) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum_ge (div_nonneg (Nat.cast_nonneg _) (by linarith only [hn_pos]))
    linarith only [h1, h2]
  have hCD_ge_T :
      (N1 S : ℝ) * ((r : ℝ) / 12 - 2) + (51 / 64 : ℝ) * (N1 S : ℝ) +
        (17 / 20 : ℝ) * (r : ℝ) * (1 - x / 2) * (2 - 2 * x) -
        (17 / 40 : ℝ) * ((r : ℝ) - (N1 S : ℝ)) - (r : ℝ) / 32 ≤
      C_star S + D_star S := by
    have hB1 := (Z_mul_expectedDecrement_B_pot hn1 S hk hZ).1
    unfold D_star
    rw [← Finset.add_sum_erase _ _ hi₀_S3, mul_assoc gammaB (Z S), hB1, mul_add]
    linarith only [hPsi_pp_rest, hPsi_rest_eq, hN1_rem, hPsi_giant_sum, hCstar_lb,
      hC3456_ub, hB_term_lb, hkd_lb]
  have hT_nonneg := lemma5_case2_affine hnR17 hr_pos h2r_lt (Nat.cast_nonneg _) hN1_le_r
  dsimp only at hT_nonneg
  linarith only [hCD_ge_T, hT_nonneg]

/-- **Lemma 5**: `C_star S + D_star S ≥ 0` for all `n ≥ 17` and every `S : BipState n n` with `k ≥ 2`. -/
theorem lemma5_C_star_add_D_star_nonneg {n : ℕ} (hn : 17 ≤ n) (S : BipState n n) (hk : 2 ≤ S.k) :
    0 ≤ C_star S + D_star S := by
  by_cases hno_giant : ∀ i : Fin S.k, 2 * s S i ≤ 3 * n
  · exact lemma5_case1 hn S hk hno_giant
  · push Not at hno_giant
    rcases hno_giant with ⟨i₀, hi₀⟩
    exact lemma5_case2 hn S hk i₀ hi₀

/-- **Master Deterministic Statewise Inequality (10)**: `GAP(S) ≥ 0` for every bipartite-valid
state `S : BipState n n` with `k ≥ 2` and all `n ≥ 17`. -/
theorem gap_nonneg (n : ℕ) (hn : 17 ≤ n) (S : BipState n n) (hk : 2 ≤ S.k) :
    0 ≤ GAP S := by
  have hn1 : 1 ≤ n := by omega
  rw [gap_decomp hn1 S (Z_pos hn1 hn1 S hk)]
  have hA := lemma2_A_term_nonneg S
  have hB := lemma3_B_term_nonneg (by omega) S
  have hCD := lemma5_C_star_add_D_star_nonneg hn S hk
  have hG := G_33_nonneg hn1 S
  linarith

/-- **Theorem 4 (Disjoint Part, all `n ≥ 17`)**: Strict disjoint p-NC `pDisj n < (p0 n n)^2`
for every `n ≥ 17`. -/
theorem theorem4_disjoint_pnc_ge17 (n : ℕ) (hn : 17 ≤ n) :
    pDisj n < (p0 n n) ^ 2 := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  rw [(step1_equivalences n hn2).2.2.2.2]
  let S0 := initState n n hn1 hn1
  have hstate : ∀ T : BipState n n, 2 ≤ T.k →
      Q T - (T.k : ℝ) / (n : ℝ) ≤ expectedDecrement V_pot T := by
    intro T hT
    have hZ := Z_pos hn1 hn1 T hT
    have hL1 := lemma1_hilbert_gupta hn1 T hZ
    have hG := gap_nonneg n hn T hT
    have hVdec : expectedDecrement V_pot T =
        expectedDecrement F_pot T + gammaB * expectedDecrement B_pot T := by
      unfold expectedDecrement V_pot
      rw [stepExpect_add, stepExpect_const_mul]; ring
    have hmul : Z T * (Q T - (T.k : ℝ) / (n : ℝ)) ≤ Z T * expectedDecrement V_pot T := by
      rw [hVdec, mul_add]
      unfold GAP at hG
      linarith
    exact le_of_mul_le_mul_left hmul hZ
  have hmono : coalescentExpect (fun T => Q T - (T.k : ℝ) / (n : ℝ)) S0 ≤
      coalescentExpect (expectedDecrement V_pot) S0 :=
    coalescentExpect_mono hn1 hn1 hstate S0
  have htel : coalescentExpect (expectedDecrement V_pot) S0 = V_pot S0 := by
    have h := coalescentExpect_telescope hn1 hn1 V_pot 0 (V_pot_final hn1) S0
    linarith
  have hinit := V_pot_init_lt n (by omega)
  linarith

/-- **Theorem 4 (Combined Strict p-NC for all `n ≥ 17`)**: both adjacent and vertex-disjoint
edge pairs in the random MST of `K_{n,n}` are strictly negatively correlated for all `n ≥ 17`. -/
theorem theorem4_pnc_ge17 (n : ℕ) (hn : 17 ≤ n) :
    pAdj n < (p0 n n) ^ 2 ∧ pDisj n < (p0 n n) ^ 2 :=
  ⟨theorem4_adjacent_pnc n (by omega), theorem4_disjoint_pnc_ge17 n hn⟩

end BipartiteMSTProof
