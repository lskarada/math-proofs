module

public import Alishahi2006SrMajorization.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Alishahi2006SrMajorization

/-- Equivalence between the verbatim diagonal kernel polynomial and the
subset-cardinality expansion `∑ A, p(A) * (X - 1)^|A| * X^|Aᶜ|`. -/
theorem diagKernelPoly_eq_sum_pow {n : ℕ} (p : Finset (Fin n) → ℝ) :
    diagKernelPoly p =
      ∑ A : Finset (Fin n),
        Polynomial.C (p A) * (Polynomial.X - 1) ^ A.card * Polynomial.X ^ Aᶜ.card := by
  have hterm : ∀ A : Finset (Fin n),
      (Polynomial.X - 1 : Polynomial ℝ) ^ A.card * Polynomial.X ^ Aᶜ.card =
        ∑ S ∈ A.powerset, Polynomial.C ((-1 : ℝ) ^ S.card) * Polynomial.X ^ Sᶜ.card := by
    intro A
    have hpow : (Polynomial.X - 1 : Polynomial ℝ) ^ A.card =
        ∏ _i ∈ A, ((-1 : Polynomial ℝ) + Polynomial.X) := by
      rw [Finset.prod_const, add_comm, sub_eq_add_neg]
    rw [hpow, Finset.prod_add, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro S hS
    have hSA : S ⊆ A := Finset.mem_powerset.mp hS
    have hdisj : Disjoint (A \ S) Aᶜ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_compl.mp hx2) (Finset.mem_sdiff.mp hx1).1
    have hunion : (A \ S) ∪ Aᶜ = Sᶜ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
      constructor
      · rintro (⟨_, hxS⟩ | hxA)
        · exact hxS
        · exact fun hxS => hxA (hSA hxS)
      · intro hxS
        by_cases hxA : x ∈ A
        · exact Or.inl ⟨hxA, hxS⟩
        · exact Or.inr hxA
    have hcard : (A \ S).card + Aᶜ.card = Sᶜ.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp only [Finset.prod_const, mul_assoc, ← pow_add, hcard, map_pow, map_neg, map_one]
  calc
    diagKernelPoly p
        = ∑ S : Finset (Fin n),
            (∑ A : Finset (Fin n) with S ⊆ A,
              Polynomial.C (p A) *
                (Polynomial.C ((-1 : ℝ) ^ S.card) * Polynomial.X ^ Sᶜ.card)) := by
          unfold diagKernelPoly
          refine Finset.sum_congr rfl ?_
          intro S _
          rw [← Finset.sum_mul, ← map_sum, ← mul_assoc, ← map_mul, mul_comm (∑ A with S ⊆ A, p A)]
    _ = ∑ S : Finset (Fin n), ∑ A : Finset (Fin n),
          if S ⊆ A then
            Polynomial.C (p A) * (Polynomial.C ((-1 : ℝ) ^ S.card) * Polynomial.X ^ Sᶜ.card)
          else 0 := by
          refine Finset.sum_congr rfl ?_
          intro S _
          rw [Finset.sum_filter]
    _ = ∑ A : Finset (Fin n), ∑ S : Finset (Fin n),
          if S ⊆ A then
            Polynomial.C (p A) * (Polynomial.C ((-1 : ℝ) ^ S.card) * Polynomial.X ^ Sᶜ.card)
          else 0 := Finset.sum_comm
    _ = ∑ A : Finset (Fin n),
          Polynomial.C (p A) *
            ∑ S ∈ A.powerset, Polynomial.C ((-1 : ℝ) ^ S.card) * Polynomial.X ^ Sᶜ.card := by
          refine Finset.sum_congr rfl ?_
          intro A _
          rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_subset_univ]
    _ = ∑ A : Finset (Fin n),
          Polynomial.C (p A) * (Polynomial.X - 1) ^ A.card * Polynomial.X ^ Aᶜ.card := by
          refine Finset.sum_congr rfl ?_
          intro A _
          rw [← hterm A, mul_assoc]

private lemma univ_finset_fin2 :
    (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
  decide

private lemma sum_finset_fin2 {M : Type*} [AddCommMonoid M] (f : Finset (Fin 2) → M) :
    ∑ A : Finset (Fin 2), f A = f ∅ + f {0} + f {1} + f {0, 1} := by
  have h1 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, {0, 1}} : Finset _) := by decide
  have h2 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), {0, 1}} : Finset _) := by decide
  have h3 : ({1} : Finset (Fin 2)) ∉ ({({0, 1} : Finset (Fin 2))} : Finset _) := by decide
  rw [univ_finset_fin2, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton, add_assoc, add_assoc]

private lemma mem_finset_fin2 (A : Finset (Fin 2)) :
    A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {0, 1} := by
  have h : A ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by
    rw [← univ_finset_fin2]
    exact Finset.mem_univ A
  simpa using h

private lemma compl_empty_fin2 : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
private lemma compl_zero_fin2 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
private lemma compl_one_fin2 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
private lemma compl_pair_fin2 : ({0, 1} : Finset (Fin 2))ᶜ = ∅ := by decide

private noncomputable def pPos : Finset (Fin 2) → ℝ := fun A =>
  if A = {0} ∨ A = {1} then (1 / 2 : ℝ) else 0

private def lamPos : Fin 2 → ℝ := ![0, 1]

private lemma pPos_isStronglyRayleigh : IsStronglyRayleigh pPos := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    unfold pPos
    split_ifs <;> norm_num
  · rw [sum_finset_fin2]
    have h0 : (∅ : Finset (Fin 2)) ≠ {0} ∧ (∅ : Finset (Fin 2)) ≠ {1} := by decide
    have h01 : ({0, 1} : Finset (Fin 2)) ≠ {0} ∧ ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
    simp only [pPos, h0.1, h0.2, h01.1, h01.2, or_self, or_true, true_or, ↓reduceIte]
    norm_num
  · intro z hz hzero
    rw [sum_finset_fin2] at hzero
    have h0 : (∅ : Finset (Fin 2)) ≠ {0} ∧ (∅ : Finset (Fin 2)) ≠ {1} := by decide
    have h01 : ({0, 1} : Finset (Fin 2)) ≠ {0} ∧ ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
    simp only [pPos, h0.1, h0.2, h01.1, h01.2, or_self, or_true, true_or, ↓reduceIte,
      Complex.ofReal_zero, zero_mul, zero_add, add_zero, Finset.prod_singleton] at hzero
    have him := congrArg Complex.im hzero
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im] at him
    have hz0 := hz 0
    have hz1 := hz 1
    linarith

private lemma pPos_diagKernelPoly :
    diagKernelPoly pPos = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (lamPos i)) := by
  rw [diagKernelPoly_eq_sum_pow, sum_finset_fin2, Fin.prod_univ_two]
  have h0 : (∅ : Finset (Fin 2)) ≠ {0} ∧ (∅ : Finset (Fin 2)) ≠ {1} := by decide
  have h01 : ({0, 1} : Finset (Fin 2)) ≠ {0} ∧ ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  simp only [pPos, lamPos, h0.1, h0.2, h01.1, h01.2, or_self, or_true, true_or, ↓reduceIte,
    compl_zero_fin2, compl_one_fin2, Finset.card_singleton, pow_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, map_one, zero_mul, zero_add, add_zero]
  have hhalf : Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) = 1 := by
    rw [← map_add]
    norm_num
  calc
    Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1) * Polynomial.X +
        Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1) * Polynomial.X
        = (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ)) *
            ((Polynomial.X - 1) * Polynomial.X) := by ring
    _ = (Polynomial.X - 0) * (Polynomial.X - 1) := by rw [hhalf]; ring

private lemma qPos_eval (A : Finset (Fin 2)) :
    (∏ i ∈ A, lamPos i) * (∏ i ∈ Aᶜ, (1 - lamPos i)) = if A = {1} then 1 else 0 := by
  rcases mem_finset_fin2 A with rfl | rfl | rfl | rfl
  · simp [lamPos, Fin.prod_univ_two]
  · simp [lamPos, compl_zero_fin2]
  · simp [lamPos, compl_one_fin2]
  · have hne : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
    simp [lamPos, hne, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]

private lemma pPos_majorizes :
    Majorizes
      (fun A : Finset (Fin 2) => (∏ i ∈ A, lamPos i) * (∏ i ∈ Aᶜ, (1 - lamPos i))) pPos := by
  let q : Finset (Fin 2) → ℝ :=
    fun A => (∏ i ∈ A, lamPos i) * (∏ i ∈ Aᶜ, (1 - lamPos i))
  have hq_nonneg : ∀ A, 0 ≤ q A := by
    intro A
    dsimp [q]
    rw [qPos_eval]
    split_ifs <;> norm_num
  have hq_one : q {1} = 1 := by
    dsimp [q]
    rw [qPos_eval]
    simp
  have hp_nonneg : ∀ A, 0 ≤ pPos A := pPos_isStronglyRayleigh.1
  have hp_sum : ∑ A : Finset (Fin 2), pPos A = 1 := pPos_isStronglyRayleigh.2.1
  refine ⟨?_, ?_⟩
  · rw [hp_sum, sum_finset_fin2]
    change 1 = q ∅ + q {0} + q {1} + q {0, 1}
    have hne0 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
    have hne1 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
    have hne01 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
    simp only [q, qPos_eval, hne0, hne1, hne01, ↓reduceIte]
    norm_num
  · intro S
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, rfl, by simp⟩
    · by_cases h1 : ({1} : Finset (Fin 2)) ∈ S
      · refine ⟨S, rfl, ?_⟩
        calc
          ∑ A ∈ S, pPos A ≤ ∑ A : Finset (Fin 2), pPos A :=
            Finset.sum_le_univ_sum_of_nonneg hp_nonneg
          _ = 1 := hp_sum
          _ = q {1} := hq_one.symm
          _ ≤ ∑ A ∈ S, q A := Finset.single_le_sum (fun A _ => hq_nonneg A) h1
      · rcases hne with ⟨a, ha⟩
        let T : Finset (Finset (Fin 2)) := insert {1} (S.erase a)
        have h1_not_erase : ({1} : Finset (Fin 2)) ∉ S.erase a :=
          fun hm => h1 (Finset.mem_of_mem_erase hm)
        have hcard : T.card = S.card := by
          dsimp [T]
          rw [Finset.card_insert_of_notMem h1_not_erase, Finset.card_erase_of_mem ha]
          exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, ha⟩)
        refine ⟨T, hcard, ?_⟩
        calc
          ∑ A ∈ S, pPos A ≤ ∑ A : Finset (Fin 2), pPos A :=
            Finset.sum_le_univ_sum_of_nonneg hp_nonneg
          _ = 1 := hp_sum
          _ = q {1} := hq_one.symm
          _ ≤ ∑ A ∈ T, q A :=
            Finset.single_le_sum (fun A _ => hq_nonneg A) (Finset.mem_insert_self _ _)

private lemma pPos_levelwise_majorizes (k : ℕ) :
    Majorizes
      (fun A : {A : Finset (Fin 2) // A.card = k} =>
        (∏ i ∈ A.1, lamPos i) * (∏ i ∈ A.1ᶜ, (1 - lamPos i)))
      (fun A : {A : Finset (Fin 2) // A.card = k} => pPos A.1) := by
  by_cases hk : k = 1
  · subst hk
    let e0 : {A : Finset (Fin 2) // A.card = 1} := ⟨{0}, Finset.card_singleton 0⟩
    let e1 : {A : Finset (Fin 2) // A.card = 1} := ⟨{1}, Finset.card_singleton 1⟩
    have huniv : (Finset.univ : Finset {A : Finset (Fin 2) // A.card = 1}) = {e0, e1} := by
      ext ⟨A, hA⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff, e0, e1]
      rcases mem_finset_fin2 A with rfl | rfl | rfl | rfl
      · simp at hA
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
        omega
    have hne01 : e0 ≠ e1 := by
      intro h
      have := congrArg Subtype.val h
      exact (by decide : ({0} : Finset (Fin 2)) ≠ {1}) this
    have hp_sum : ∑ A : {A : Finset (Fin 2) // A.card = 1}, pPos A.1 = 1 := by
      rw [huniv, Finset.sum_pair hne01]
      simp only [e0, e1, pPos, true_or, or_true, ↓reduceIte]
      norm_num
    have hq_nonneg : ∀ A : {A : Finset (Fin 2) // A.card = 1},
        0 ≤ (∏ i ∈ A.1, lamPos i) * (∏ i ∈ A.1ᶜ, (1 - lamPos i)) := by
      intro A
      rw [qPos_eval]
      split_ifs <;> norm_num
    refine ⟨?_, ?_⟩
    · rw [hp_sum, huniv, Finset.sum_pair hne01]
      simp only [e0, e1, qPos_eval]
      have h0ne1 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
      simp only [h0ne1, ↓reduceIte]
      norm_num
    · intro S
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact ⟨∅, rfl, by simp⟩
      · by_cases h1 : e1 ∈ S
        · refine ⟨S, rfl, ?_⟩
          calc
            ∑ A ∈ S, pPos A.1 ≤ ∑ A : {A : Finset (Fin 2) // A.card = 1}, pPos A.1 :=
              Finset.sum_le_univ_sum_of_nonneg (fun A => pPos_isStronglyRayleigh.1 A.1)
            _ = 1 := hp_sum
            _ = (∏ i ∈ e1.1, lamPos i) * (∏ i ∈ e1.1ᶜ, (1 - lamPos i)) := by
              rw [qPos_eval]; simp [e1]
            _ ≤ ∑ A ∈ S, (∏ i ∈ A.1, lamPos i) * (∏ i ∈ A.1ᶜ, (1 - lamPos i)) :=
              Finset.single_le_sum (fun A _ => hq_nonneg A) h1
        · rcases hne with ⟨a, ha⟩
          let T : Finset {A : Finset (Fin 2) // A.card = 1} := insert e1 (S.erase a)
          have h1_not_erase : e1 ∉ S.erase a := fun hm => h1 (Finset.mem_of_mem_erase hm)
          have hcard : T.card = S.card := by
            dsimp [T]
            rw [Finset.card_insert_of_notMem h1_not_erase, Finset.card_erase_of_mem ha]
            exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, ha⟩)
          refine ⟨T, hcard, ?_⟩
          calc
            ∑ A ∈ S, pPos A.1 ≤ ∑ A : {A : Finset (Fin 2) // A.card = 1}, pPos A.1 :=
              Finset.sum_le_univ_sum_of_nonneg (fun A => pPos_isStronglyRayleigh.1 A.1)
            _ = 1 := hp_sum
            _ = (∏ i ∈ e1.1, lamPos i) * (∏ i ∈ e1.1ᶜ, (1 - lamPos i)) := by
              rw [qPos_eval]; simp [e1]
            _ ≤ ∑ A ∈ T, (∏ i ∈ A.1, lamPos i) * (∏ i ∈ A.1ᶜ, (1 - lamPos i)) :=
              Finset.single_le_sum (fun A _ => hq_nonneg A) (Finset.mem_insert_self _ _)
  · have hzero_p : ∀ A : {A : Finset (Fin 2) // A.card = k}, pPos A.1 = 0 := by
      rintro ⟨A, hA⟩
      have hne0 : A ≠ {0} := by rintro rfl; exact hk (by simpa using hA.symm)
      have hne1 : A ≠ {1} := by rintro rfl; exact hk (by simpa using hA.symm)
      simp [pPos, hne0, hne1]
    have hzero_q : ∀ A : {A : Finset (Fin 2) // A.card = k},
        (∏ i ∈ A.1, lamPos i) * (∏ i ∈ A.1ᶜ, (1 - lamPos i)) = 0 := by
      rintro ⟨A, hA⟩
      have hne1 : A ≠ {1} := by rintro rfl; exact hk (by simpa using hA.symm)
      rw [qPos_eval]
      simp [hne1]
    refine ⟨?_, ?_⟩
    · simp [hzero_p, hzero_q]
    · intro S
      exact ⟨S, rfl, by simp [hzero_p, hzero_q]⟩

/-- Known positive sanity check (`n = 2`, uniform single-element distribution):
strongly Rayleigh, diagonal kernel polynomial splits as `(X - 0)(X - 1)`,
and product-Bernoulli distribution majorizes `p` both globally and level-wise. -/
theorem known_positive_case_n2 :
    let p : Finset (Fin 2) → ℝ := fun A => if A = {0} ∨ A = {1} then (1 / 2 : ℝ) else 0
    let lam : Fin 2 → ℝ := ![0, 1]
    IsStronglyRayleigh p ∧
    diagKernelPoly p = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i)) ∧
    (∀ k : ℕ, Majorizes
      (fun A : {A : Finset (Fin 2) // A.card = k} =>
        (∏ i ∈ A.1, lam i) * (∏ i ∈ A.1ᶜ, (1 - lam i)))
      (fun A : {A : Finset (Fin 2) // A.card = k} => p A.1)) ∧
    Majorizes (fun A : Finset (Fin 2) => (∏ i ∈ A, lam i) * (∏ i ∈ Aᶜ, (1 - lam i))) p :=
  ⟨pPos_isStronglyRayleigh, pPos_diagKernelPoly, pPos_levelwise_majorizes, pPos_majorizes⟩

private noncomputable def pNeg : Finset (Fin 2) → ℝ := fun A =>
  if A = ∅ then (1 / 4 : ℝ)
  else if A = {0} then (1 / 2 : ℝ)
  else if A = {1} then 0
  else (1 / 4 : ℝ)

private noncomputable def lamNeg : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Non-triviality check: dropping `IsStronglyRayleigh` makes the target false,
even for a probability distribution on `Finset (Fin 2)` whose diagonal kernel
polynomial splits completely with roots in `[0, 1]`. -/
theorem target_not_trivial :
    ∃ (p : Finset (Fin 2) → ℝ) (lam : Fin 2 → ℝ),
      (∀ A, 0 ≤ p A) ∧
      (∑ A : Finset (Fin 2), p A = 1) ∧
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) ∧
      diagKernelPoly p = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i)) ∧
      ¬ IsStronglyRayleigh p ∧
      ¬ Majorizes (fun A : Finset (Fin 2) => (∏ i ∈ A, lam i) * (∏ i ∈ Aᶜ, (1 - lam i))) p := by
  refine ⟨pNeg, lamNeg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    unfold pNeg
    split_ifs <;> norm_num
  · rw [sum_finset_fin2]
    have h0ne : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
    have h1ne : ({1} : Finset (Fin 2)) ≠ ∅ ∧ ({1} : Finset (Fin 2)) ≠ {0} := by decide
    have h01ne : ({0, 1} : Finset (Fin 2)) ≠ ∅ ∧ ({0, 1} : Finset (Fin 2)) ≠ {0} ∧
        ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
    simp only [pNeg, h0ne, h1ne.1, h1ne.2, h01ne.1, h01ne.2.1, h01ne.2.2, ↓reduceIte]
    norm_num
  · intro i
    fin_cases i
    · simp only [lamNeg, Fin.zero_eta, Matrix.cons_val_zero]; norm_num
    · simp only [lamNeg, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  · rw [diagKernelPoly_eq_sum_pow, sum_finset_fin2, Fin.prod_univ_two]
    have h0ne : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
    have h1ne : ({1} : Finset (Fin 2)) ≠ ∅ ∧ ({1} : Finset (Fin 2)) ≠ {0} := by decide
    have h01ne : ({0, 1} : Finset (Fin 2)) ≠ ∅ ∧ ({0, 1} : Finset (Fin 2)) ≠ {0} ∧
        ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
    have hcard01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    simp only [pNeg, lamNeg, h0ne, h1ne.1, h1ne.2, h01ne.1, h01ne.2.1, h01ne.2.2, ↓reduceIte,
      compl_empty_fin2, compl_zero_fin2, compl_one_fin2, compl_pair_fin2,
      Finset.card_empty, Finset.card_singleton, hcard01, pow_zero, pow_one, mul_one,
      map_zero, zero_mul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hhalf_sq : Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 2 : ℝ) =
        Polynomial.C (1 / 4 : ℝ) := by
      rw [← map_mul]; norm_num
    have hhalf_add : Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← map_add]; norm_num
    have hquarter_add : Polynomial.C (1 / 4 : ℝ) + Polynomial.C (1 / 4 : ℝ) =
        Polynomial.C (1 / 2 : ℝ) := by
      rw [← map_add]; norm_num
    calc
      Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1) * Polynomial.X +
          Polynomial.C (1 / 4 : ℝ) * (Polynomial.X - 1) ^ 2
          = (Polynomial.C (1 / 4 : ℝ) + Polynomial.C (1 / 4 : ℝ) + Polynomial.C (1 / 2 : ℝ)) *
              Polynomial.X ^ 2 -
            (Polynomial.C (1 / 4 : ℝ) + Polynomial.C (1 / 4 : ℝ) + Polynomial.C (1 / 2 : ℝ)) *
              Polynomial.X +
            Polynomial.C (1 / 4 : ℝ) := by ring
      _ = Polynomial.X ^ 2 -
            (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ)) * Polynomial.X +
            Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 2 : ℝ) := by
            rw [hquarter_add, hhalf_add, hhalf_sq]; ring
      _ = (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) *
            (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) := by ring
  · intro hSR
    let z : Fin 2 → ℂ := ![Complex.I, -2 + Complex.I]
    have hz : ∀ i : Fin 2, 0 < (z i).im := by
      intro i
      fin_cases i <;> simp [z]
    apply hSR.2.2 z hz
    rw [sum_finset_fin2]
    have h0ne : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
    have h1ne : ({1} : Finset (Fin 2)) ≠ ∅ ∧ ({1} : Finset (Fin 2)) ≠ {0} := by decide
    have h01ne : ({0, 1} : Finset (Fin 2)) ≠ ∅ ∧ ({0, 1} : Finset (Fin 2)) ≠ {0} ∧
        ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
    have hprod01 : ∏ i ∈ ({0, 1} : Finset (Fin 2)), z i = z 0 * z 1 := by
      rw [Finset.prod_pair (by decide)]
    simp only [pNeg, h0ne, h1ne.1, h1ne.2, h01ne.1, h01ne.2.1, h01ne.2.2, ↓reduceIte,
      Finset.prod_empty, Finset.prod_singleton, hprod01, Complex.ofReal_zero, zero_mul, add_zero,
      mul_one]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    calc
      (1 / 4 : ℂ) + 1 / 2 * Complex.I + 1 / 4 * (Complex.I * (-2 + Complex.I))
          = 1 / 4 + 1 / 4 * Complex.I ^ 2 := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  · intro hMaj
    obtain ⟨T, hcard, hle⟩ := hMaj.2 {({0} : Finset (Fin 2))}
    rw [Finset.card_singleton] at hcard
    obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp hcard
    simp only [Finset.sum_singleton] at hle
    have hp0 : pNeg {0} = 1 / 2 := by
      have h0ne : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
      simp [pNeg, h0ne]
    have hqB : (∏ i ∈ B, lamNeg i) * (∏ i ∈ Bᶜ, (1 - lamNeg i)) = 1 / 4 := by
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      rcases mem_finset_fin2 B with rfl | rfl | rfl | rfl
      · simp only [Finset.prod_empty, one_mul, compl_empty_fin2, Finset.prod_pair h01,
          lamNeg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
      · simp only [Finset.prod_singleton, compl_zero_fin2, lamNeg, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
      · simp only [Finset.prod_singleton, compl_one_fin2, lamNeg, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
      · simp only [Finset.prod_pair h01, compl_pair_fin2, Finset.prod_empty, mul_one,
          lamNeg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
    linarith

end Alishahi2006SrMajorization
