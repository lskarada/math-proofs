module

public import Alishahi2006SrMajorization.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

namespace Alishahi2006SrMajorization

/-! ### Diagonal Kernel Polynomial & Möbius Real Stability -/

lemma diagKernelPoly_eq_sum_pow {n : ℕ} (p : Finset (Fin n) → ℝ) :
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
    refine Finset.sum_congr rfl fun S hS => ?_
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
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_mul, ← map_sum, ← mul_assoc, ← map_mul, mul_comm (∑ A with S ⊆ A, p A)]
    _ = ∑ S : Finset (Fin n), ∑ A : Finset (Fin n),
          if S ⊆ A then
            Polynomial.C (p A) * (Polynomial.C ((-1 : ℝ) ^ S.card) * Polynomial.X ^ Sᶜ.card)
          else 0 := by
          refine Finset.sum_congr rfl fun S _ => Finset.sum_filter _ _
    _ = ∑ A : Finset (Fin n), ∑ S : Finset (Fin n),
          if S ⊆ A then
            Polynomial.C (p A) * (Polynomial.C ((-1 : ℝ) ^ S.card) * Polynomial.X ^ Sᶜ.card)
          else 0 := Finset.sum_comm
    _ = ∑ A : Finset (Fin n),
          Polynomial.C (p A) *
            ∑ S ∈ A.powerset, Polynomial.C ((-1 : ℝ) ^ S.card) * Polynomial.X ^ Sᶜ.card := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_subset_univ]
    _ = ∑ A : Finset (Fin n),
          Polynomial.C (p A) * (Polynomial.X - 1) ^ A.card * Polynomial.X ^ Aᶜ.card := by
          refine Finset.sum_congr rfl fun A _ => by rw [← hterm A, mul_assoc]

lemma card_add_card_compl_fin {n : ℕ} (A : Finset (Fin n)) : A.card + Aᶜ.card = n := by
  rw [← Finset.card_union_of_disjoint disjoint_compl_right, Finset.union_compl, Finset.card_univ,
    Fintype.card_fin]

lemma diagKernelPoly_coeff_eq_zero_of_gt {n : ℕ} (p : Finset (Fin n) → ℝ) {m : ℕ} (hm : n < m) :
    (diagKernelPoly p).coeff m = 0 := by
  rw [diagKernelPoly_eq_sum_pow, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun A _ => ?_
  have hdeg : (Polynomial.C (p A) * (Polynomial.X - 1) ^ A.card * Polynomial.X ^ Aᶜ.card).natDegree
      ≤ n := by
    calc
      (Polynomial.C (p A) * (Polynomial.X - 1) ^ A.card * Polynomial.X ^ Aᶜ.card).natDegree
          ≤ (Polynomial.C (p A) * (Polynomial.X - 1) ^ A.card).natDegree +
              (Polynomial.X ^ Aᶜ.card : Polynomial ℝ).natDegree := Polynomial.natDegree_mul_le
      _ ≤ ((Polynomial.C (p A)).natDegree + ((Polynomial.X - 1 : Polynomial ℝ) ^ A.card).natDegree)
            + Aᶜ.card := by
            gcongr
            · exact Polynomial.natDegree_mul_le
            · simp
      _ ≤ (0 + A.card * (Polynomial.X - 1 : Polynomial ℝ).natDegree) + Aᶜ.card := by
            gcongr
            · simp
            · exact Polynomial.natDegree_pow_le
      _ = A.card + Aᶜ.card := by
            have h1 : (Polynomial.X - 1 : Polynomial ℝ).natDegree = 1 := by
              rw [← map_one Polynomial.C, Polynomial.natDegree_X_sub_C]
            simp [h1]
      _ = n := card_add_card_compl_fin A
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hm)

lemma diagKernelPoly_coeff_n {n : ℕ} (p : Finset (Fin n) → ℝ) :
    (diagKernelPoly p).coeff n = ∑ A : Finset (Fin n), p A := by
  rw [diagKernelPoly_eq_sum_pow, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hX1 : (Polynomial.X - 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C 1 := by simp
  have hmon : (((Polynomial.X - 1 : Polynomial ℝ) ^ A.card) * Polynomial.X ^ Aᶜ.card).Monic := by
    rw [hX1]
    exact ((Polynomial.monic_X_sub_C 1).pow A.card).mul (Polynomial.monic_X_pow Aᶜ.card)
  have hdeg : (((Polynomial.X - 1 : Polynomial ℝ) ^ A.card) * Polynomial.X ^ Aᶜ.card).natDegree = n := by
    rw [hX1,
        Polynomial.Monic.natDegree_mul' ((Polynomial.monic_X_sub_C 1).pow A.card)
          (Polynomial.monic_X_pow Aᶜ.card).ne_zero,
        Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C 1),
        Polynomial.natDegree_X_sub_C, mul_one, Polynomial.natDegree_X_pow]
    exact card_add_card_compl_fin A
  have hcn : (((Polynomial.X - 1 : Polynomial ℝ) ^ A.card) * Polynomial.X ^ Aᶜ.card).coeff n = 1 :=
    (congrArg (fun d => (((Polynomial.X - 1 : Polynomial ℝ) ^ A.card) *
      Polynomial.X ^ Aᶜ.card).coeff d) hdeg.symm).trans hmon.coeff_natDegree
  rw [mul_assoc, Polynomial.coeff_C_mul, hcn, mul_one]

lemma diagKernelPoly_natDegree {n : ℕ} {p : Finset (Fin n) → ℝ}
    (hsum : ∑ A : Finset (Fin n), p A = 1) :
    (diagKernelPoly p).natDegree = n := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun m hm => diagKernelPoly_coeff_eq_zero_of_gt p hm
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [diagKernelPoly_coeff_n, hsum]
    exact one_ne_zero

lemma diagKernelPoly_monic {n : ℕ} {p : Finset (Fin n) → ℝ}
    (hsum : ∑ A : Finset (Fin n), p A = 1) :
    (diagKernelPoly p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, diagKernelPoly_natDegree hsum,
    diagKernelPoly_coeff_n, hsum]

/-- Multivariate generating polynomial `f_p(z) = ∑ A, p(A) ∏ i ∈ A, z i`. -/
def genPoly {n : ℕ} (p : Finset (Fin n) → ℝ) (z : Fin n → ℂ) : ℂ :=
  ∑ A : Finset (Fin n), (p A : ℂ) * ∏ i ∈ A, z i

/-- Multivariate kernel polynomial `g_p(z) = ∑ A, p(A) (∏ i ∈ A, (z i - 1)) (∏ i ∈ Aᶜ, z i)`. -/
def kernelPoly {n : ℕ} (p : Finset (Fin n) → ℝ) (z : Fin n → ℂ) : ℂ :=
  ∑ A : Finset (Fin n), (p A : ℂ) * (∏ i ∈ A, (z i - 1)) * (∏ i ∈ Aᶜ, z i)

lemma kernelPoly_diag {n : ℕ} (p : Finset (Fin n) → ℝ) (t : ℂ) :
    kernelPoly p (fun _ => t) = Polynomial.aeval t (diagKernelPoly p) := by
  rw [diagKernelPoly_eq_sum_pow, map_sum]
  unfold kernelPoly
  refine Finset.sum_congr rfl fun A _ => ?_
  simp [Finset.prod_const]

lemma kernelPoly_eq_prod_mul_genPoly {n : ℕ} (p : Finset (Fin n) → ℝ)
    {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) :
    kernelPoly p z = (∏ i : Fin n, z i) * genPoly p (fun i => (z i - 1) / z i) := by
  unfold kernelPoly genPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hprod : ∏ i : Fin n, z i = (∏ i ∈ A, z i) * (∏ i ∈ Aᶜ, z i) := by
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  have hdiv : (∏ i ∈ A, z i) * (∏ i ∈ A, (z i - 1) / z i) = ∏ i ∈ A, (z i - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => mul_div_cancel₀ (z i - 1) (hz i)
  calc
    (p A : ℂ) * (∏ i ∈ A, (z i - 1)) * (∏ i ∈ Aᶜ, z i)
        = (p A : ℂ) * ((∏ i ∈ A, z i) * (∏ i ∈ A, (z i - 1) / z i)) * (∏ i ∈ Aᶜ, z i) := by
            rw [hdiv]
    _ = ((∏ i ∈ A, z i) * (∏ i ∈ Aᶜ, z i)) * ((p A : ℂ) * ∏ i ∈ A, (z i - 1) / z i) := by ring
    _ = (∏ i : Fin n, z i) * ((p A : ℂ) * ∏ i ∈ A, (z i - 1) / z i) := by rw [← hprod]

lemma im_mobius_pos {w : ℂ} (hw : 0 < w.im) : 0 < ((w - 1) / w).im := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hnorm : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
  have hrew : (w - 1) / w = 1 - w⁻¹ := by
    rw [sub_div, div_self hw0, one_div]
  rw [hrew, Complex.sub_im, Complex.one_im, Complex.inv_im, neg_div]
  have : 0 < w.im / Complex.normSq w := div_pos hw hnorm
  linarith

lemma kernelPoly_ne_zero {n : ℕ} {p : Finset (Fin n) → ℝ} (hp : IsStronglyRayleigh p)
    {z : Fin n → ℂ} (hz : ∀ i, 0 < (z i).im) : kernelPoly p z ≠ 0 := by
  have hz0 : ∀ i, z i ≠ 0 := fun i h => by have := hz i; simp [h] at this
  rw [kernelPoly_eq_prod_mul_genPoly p hz0]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hz0 i) ?_
  exact hp.2.2 (fun i => (z i - 1) / z i) (fun i => im_mobius_pos (hz i))

lemma roots_in_unit_interval_of_diagKernelPoly_eq {n : ℕ} {p : Finset (Fin n) → ℝ}
    (hp_nonneg : ∀ A, 0 ≤ p A) (hp_sum : ∑ A : Finset (Fin n), p A = 1)
    {lam : Fin n → ℝ}
    (hlam : diagKernelPoly p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) :
    ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := by
  intro i
  have heval0 : (diagKernelPoly p).eval (lam i) = 0 := by
    rw [hlam, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hpos_exists : ∃ A₀ : Finset (Fin n), 0 < p A₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ A : Finset (Fin n), p A = 0 :=
      Finset.sum_eq_zero fun A _ => le_antisymm (hall A) (hp_nonneg A)
    linarith
  obtain ⟨A₀, hA₀⟩ := hpos_exists
  rw [diagKernelPoly_eq_sum_pow, Polynomial.eval_finsetSum] at heval0
  constructor
  · by_contra hlt
    push Not at hlt
    have hsum_pos :
        0 < ∑ A : Finset (Fin n),
          p A * (1 - lam i) ^ A.card * (-lam i) ^ Aᶜ.card := by
      refine Finset.sum_pos' (fun A _ => ?_) ⟨A₀, Finset.mem_univ A₀, ?_⟩
      · have h1 : 0 ≤ (1 - lam i) ^ A.card := pow_nonneg (by linarith) _
        have h2 : 0 ≤ (-lam i) ^ Aᶜ.card := pow_nonneg (by linarith) _
        exact mul_nonneg (mul_nonneg (hp_nonneg A) h1) h2
      · have h1 : 0 < (1 - lam i) ^ A₀.card := pow_pos (by linarith) _
        have h2 : 0 < (-lam i) ^ A₀ᶜ.card := pow_pos (by linarith) _
        exact mul_pos (mul_pos hA₀ h1) h2
    have hsign :
        (-1 : ℝ) ^ n * (∑ A : Finset (Fin n),
          (Polynomial.C (p A) * (Polynomial.X - 1) ^ A.card * Polynomial.X ^ Aᶜ.card).eval (lam i))
        = ∑ A : Finset (Fin n), p A * (1 - lam i) ^ A.card * (-lam i) ^ Aᶜ.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one]
      have hn : (-1 : ℝ) ^ n = (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ Aᶜ.card := by
        rw [← pow_add, card_add_card_compl_fin]
      rw [hn]
      have ha : (-1 : ℝ) ^ A.card * (lam i - 1) ^ A.card = (1 - lam i) ^ A.card := by
        rw [← mul_pow]; congr 1; ring
      have hb : (-1 : ℝ) ^ Aᶜ.card * (lam i) ^ Aᶜ.card = (-lam i) ^ Aᶜ.card := by
        rw [← mul_pow]; congr 1; ring
      calc
        (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ Aᶜ.card * (p A * (lam i - 1) ^ A.card * lam i ^ Aᶜ.card)
            = p A * ((-1 : ℝ) ^ A.card * (lam i - 1) ^ A.card) *
                ((-1 : ℝ) ^ Aᶜ.card * lam i ^ Aᶜ.card) := by ring
        _ = p A * (1 - lam i) ^ A.card * (-lam i) ^ Aᶜ.card := by rw [ha, hb]
    rw [heval0, mul_zero] at hsign
    linarith
  · by_contra hgt
    push Not at hgt
    have hsum_pos :
        0 < ∑ A : Finset (Fin n),
          (Polynomial.C (p A) * (Polynomial.X - 1) ^ A.card * Polynomial.X ^ Aᶜ.card).eval (lam i) := by
      refine Finset.sum_pos' (fun A _ => ?_) ⟨A₀, Finset.mem_univ A₀, ?_⟩
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_one]
        exact mul_nonneg (mul_nonneg (hp_nonneg A) (pow_nonneg (by linarith) _))
          (pow_nonneg (by linarith) _)
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_one]
        exact mul_pos (mul_pos hA₀ (pow_pos (by linarith) _)) (pow_pos (by linarith) _)
    linarith

/-- Helper: if a monic real polynomial `P` of degree `n` has no roots in `ℂ` with `im > 0`,
then it splits over `ℝ` into `∏ i : Fin n, (X - C (lam i))`. -/
lemma exists_real_roots_of_no_uhp_roots {n : ℕ} {P : Polynomial ℝ}
    (hmon : P.Monic) (hdeg : P.natDegree = n)
    (hno : ∀ w : ℂ, 0 < w.im → Polynomial.aeval w P ≠ 0) :
    ∃ lam : Fin n → ℝ, P = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) := by
  let Q : Polynomial ℂ := P.map (algebraMap ℝ ℂ)
  have hQmon : Q.Monic := hmon.map (algebraMap ℝ ℂ)
  have hQdeg : Q.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hdeg]
  have hQsplits : Q.Splits := IsAlgClosed.splits Q
  have hQcard : Q.roots.card = n := by
    rw [Polynomial.splits_iff_card_roots.mp hQsplits, hQdeg]
  have hreal : ∀ w ∈ Q.roots, w.im = 0 := by
    intro w hw
    have hQne : Q ≠ 0 := hQmon.ne_zero
    have hweval : Polynomial.aeval w P = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hQne).mp hw
    by_contra him
    rcases lt_or_gt_of_ne him with hlt | hgt
    · have hconj : 0 < (starRingEnd ℂ w).im := by simp; linarith
      apply hno (starRingEnd ℂ w) hconj
      have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
        ext r; simp
      have hmap : Polynomial.aeval (starRingEnd ℂ w) P = starRingEnd ℂ (Polynomial.aeval w P) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def]
        conv_lhs => rw [← hcomp]
        exact (Polynomial.hom_eval₂ P (algebraMap ℝ ℂ) (starRingEnd ℂ) w).symm
      rw [hmap, hweval, map_zero]
    · exact hno w hgt hweval
  let l : List ℂ := Q.roots.toList
  have hl_len : l.length = n := by
    rw [Multiset.length_toList, hQcard]
  let lam : Fin n → ℝ := fun i => (l.get (i.cast hl_len.symm)).re
  refine ⟨lam, ?_⟩
  have hQeq : Q = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i : ℂ)) := by
    have hprod_ms : (Q.roots.map fun a => Polynomial.X - Polynomial.C a).prod = Q :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQmon
        (by rw [hQcard, hQdeg])
    rw [← hprod_ms]
    have hroots_eq : Q.roots = Multiset.map (fun i : Fin n => (lam i : ℂ)) Finset.univ.val := by
      have h1 : Q.roots = (l : Multiset ℂ) := (Multiset.coe_toList Q.roots).symm
      have h2 : l = List.ofFn (fun i : Fin n => (lam i : ℂ)) := by
        refine List.ext_get (by rw [List.length_ofFn, hl_len]) fun k hk1 hk2 => ?_
        rw [List.get_ofFn]
        have hmem : l.get ⟨k, hk1⟩ ∈ Q.roots :=
          Multiset.mem_toList.mp (List.get_mem l ⟨k, hk1⟩)
        have him : (l.get ⟨k, hk1⟩).im = 0 := hreal _ hmem
        apply Complex.ext
        · simp [lam]
        · simpa using him
      calc
        Q.roots = (l : Multiset ℂ) := h1
        _ = (List.ofFn (fun i : Fin n => (lam i : ℂ)) : Multiset ℂ) := congrArg _ h2
        _ = Multiset.map (fun i : Fin n => (lam i : ℂ)) Finset.univ.val := by
            rw [← Fin.univ_val_map]
    rw [hroots_eq, Multiset.map_map]
    rfl
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  change Q = Polynomial.map (algebraMap ℝ ℂ) (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)))
  rw [hQeq, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ => by simp

/-- Theorem 1 (Lemma 1(a)): every strongly Rayleigh distribution has diagonal kernel roots
in `[0, 1]`. -/
theorem alishahi_2006_sr_exists_roots_aux {n : ℕ} (p : Finset (Fin n) → ℝ)
    (hp : IsStronglyRayleigh p) :
    ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) ∧
      diagKernelPoly p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) := by
  obtain ⟨lam, hlam⟩ := exists_real_roots_of_no_uhp_roots
    (diagKernelPoly_monic hp.2.1) (diagKernelPoly_natDegree hp.2.1)
    (fun w hw => by rw [← kernelPoly_diag]; exact kernelPoly_ne_zero hp (fun _ => hw))
  exact ⟨lam, roots_in_unit_interval_of_diagKernelPoly_eq hp.1 hp.2.1 hlam, hlam⟩

/-! ### Elementary Projective Polynomial Root Continuity (Hurwitz & Monic Real Limit) -/

private lemma coeff_prod_linear_tendsto {𝕜 : Type*} [NormedField 𝕜] {d : ℕ}
    {a b : ℕ → Fin d → 𝕜} {a₀ b₀ : Fin d → 𝕜}
    (ha : ∀ j, Filter.Tendsto (fun k => a k j) Filter.atTop (nhds (a₀ j)))
    (hb : ∀ j, Filter.Tendsto (fun k => b k j) Filter.atTop (nhds (b₀ j)))
    (s : Finset (Fin d)) :
    ∀ m, Filter.Tendsto
      (fun k => (∏ j ∈ s, (Polynomial.C (a k j) * Polynomial.X - Polynomial.C (b k j))).coeff m)
      Filter.atTop
      (nhds ((∏ j ∈ s, (Polynomial.C (a₀ j) * Polynomial.X - Polynomial.C (b₀ j))).coeff m)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m
    simp
  | @insert j s hj ih =>
    intro m
    simp_rw [Finset.prod_insert hj]
    have hstep : ∀ (u v : 𝕜) (Q : Polynomial 𝕜),
        ((Polynomial.C u * Polynomial.X - Polynomial.C v) * Q).coeff m =
          match m with
          | 0 => -v * Q.coeff 0
          | m' + 1 => u * Q.coeff m' - v * Q.coeff (m' + 1) := by
      intro u v Q
      cases m with
      | zero =>
        simp [sub_mul]
      | succ m' =>
        simp [sub_mul, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    simp_rw [hstep]
    cases m with
    | zero =>
      exact (hb j).neg.mul (ih 0)
    | succ m' =>
      exact ((ha j).mul (ih m')).sub ((hb j).mul (ih (m' + 1)))

private lemma linear_poly_ne_zero_of_ne {𝕜 : Type*} [CommRing 𝕜] {u v : 𝕜}
    (h : u ≠ 0 ∨ v ≠ 0) :
    Polynomial.C u * Polynomial.X - Polynomial.C v ≠ 0 := by
  intro heq
  rcases h with hu | hv
  · have h1 := congrArg (fun q : Polynomial 𝕜 => q.coeff 1) heq
    simp at h1
    exact hu h1
  · have h0 := congrArg (fun q : Polynomial 𝕜 => q.coeff 0) heq
    simp at h0
    exact hv h0

/-- Elementary univariate polynomial Hurwitz theorem: if `P_k → P₀ ≠ 0` coefficientwise
with uniformly bounded degrees, and each `P_k` has no roots in the open ball `‖s‖ < r` (`r > 0`),
then `P₀.eval 0 ≠ 0`. -/
theorem poly_hurwitz_zero_free {P : ℕ → Polynomial ℂ} {P₀ : Polynomial ℂ} {D : ℕ} {r : ℝ}
    (hP₀ : P₀ ≠ 0) (hr : 0 < r) (hdeg : ∀ k, (P k).natDegree ≤ D)
    (hconv : ∀ m, Filter.Tendsto (fun k => (P k).coeff m) Filter.atTop (nhds (P₀.coeff m)))
    (hfree : ∀ k (s : ℂ), ‖s‖ < r → (P k).eval s ≠ 0) :
    P₀.eval 0 ≠ 0 := by
  classical
  have hlead_ne : P₀.coeff P₀.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀
  have hev_ne : ∀ᶠ k in Filter.atTop, P k ≠ 0 := by
    have ht := (hconv P₀.natDegree).eventually_ne hlead_ne
    refine ht.mono fun k hk hzero => hk ?_
    simp [hzero]
  rw [Filter.eventually_atTop] at hev_ne
  obtain ⟨K₀, hK₀⟩ := hev_ne
  let degIdx : ℕ → Fin (D + 1) := fun k => ⟨(P (k + K₀)).natDegree, Nat.lt_succ_of_le (hdeg _)⟩
  obtain ⟨dFin, hd_inf_coe⟩ := Finite.exists_infinite_fiber degIdx
  have hd_inf : {k : ℕ | degIdx k = dFin}.Infinite := Set.infinite_coe_iff.mp hd_inf_coe
  let d : ℕ := dFin.1
  let ψ : ℕ → ℕ := fun k => Nat.nth (fun m => degIdx m = dFin) k + K₀
  have hψ_mono : StrictMono ψ := fun i j hij =>
    Nat.add_lt_add_right (Nat.nth_strictMono hd_inf hij) K₀
  have hψ_top : Filter.Tendsto ψ Filter.atTop Filter.atTop := hψ_mono.tendsto_atTop
  have hψ_deg : ∀ k, (P (ψ k)).natDegree = d := fun k => by
    have hmem : degIdx (Nat.nth (fun m => degIdx m = dFin) k) = dFin :=
      Nat.nth_mem_of_infinite hd_inf k
    exact congrArg Fin.val hmem
  have hroots_exists : ∀ k, ∃ z : Fin d → ℂ,
      P (ψ k) = Polynomial.C (P (ψ k)).leadingCoeff *
        ∏ j : Fin d, (Polynomial.X - Polynomial.C (z j)) := by
    intro k
    have hsp : (P (ψ k)).Splits := IsAlgClosed.splits (P (ψ k))
    have hcard : (P (ψ k)).roots.card = d := by
      rw [Polynomial.splits_iff_card_roots.mp hsp, hψ_deg k]
    let l : List ℂ := (P (ψ k)).roots.toList
    have hl : l.length = d := by rw [Multiset.length_toList, hcard]
    let zfun : Fin d → ℂ := fun j => l.get (j.cast hl.symm)
    refine ⟨zfun, ?_⟩
    have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (Polynomial.splits_iff_card_roots.mp hsp)
    have hms : (P (ψ k)).roots = Multiset.map zfun Finset.univ.val := by
      have h1 : (P (ψ k)).roots = (l : Multiset ℂ) := (Multiset.coe_toList _).symm
      have h2 : l = List.ofFn zfun := by
        refine List.ext_get (by rw [List.length_ofFn, hl]) fun m hm1 hm2 => ?_
        rw [List.get_ofFn]
        rfl
      calc
        (P (ψ k)).roots = (l : Multiset ℂ) := h1
        _ = (List.ofFn zfun : Multiset ℂ) := congrArg _ h2
        _ = Multiset.map zfun Finset.univ.val := by
            rw [← Fin.univ_val_map]
    calc
      P (ψ k) = Polynomial.C (P (ψ k)).leadingCoeff *
          ((P (ψ k)).roots.map fun a => Polynomial.X - Polynomial.C a).prod := hfac.symm
      _ = Polynomial.C (P (ψ k)).leadingCoeff *
          ∏ j : Fin d, (Polynomial.X - Polynomial.C (zfun j)) := by
          rw [hms, Multiset.map_map]; rfl
  choose z hz_fac using hroots_exists
  let s : ℕ → Fin d → ℝ := fun k j => Real.sqrt (1 + ‖z k j‖ ^ 2)
  have hs_pos : ∀ k j, 0 < s k j := fun k j =>
    Real.sqrt_pos.mpr (by positivity)
  have hs_sq : ∀ k j, (s k j) ^ 2 = 1 + ‖z k j‖ ^ 2 := fun k j =>
    Real.sq_sqrt (by positivity)
  let a : ℕ → Fin d → ℂ := fun k j => ((s k j)⁻¹ : ℝ)
  let b : ℕ → Fin d → ℂ := fun k j => z k j / (s k j : ℂ)
  have hab_norm_sq : ∀ k j, ‖a k j‖ ^ 2 + ‖b k j‖ ^ 2 = 1 := by
    intro k j
    have hsp : 0 < s k j := hs_pos k j
    have ha_norm : ‖a k j‖ = (s k j)⁻¹ := by
      dsimp [a]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsp)]
    have hb_norm : ‖b k j‖ = ‖z k j‖ / s k j := by
      dsimp [b]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsp]
    rw [ha_norm, hb_norm, inv_pow, ← one_div, div_pow, ← add_div, hs_sq k j,
      div_self (by positivity)]
  have hab_le_one : ∀ k j, ‖(a k j, b k j)‖ ≤ 1 := by
    intro k j
    rw [Prod.norm_def, max_le_iff]
    have hsum := hab_norm_sq k j
    have ha2 : ‖a k j‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖b k j‖]
    have hb2 : ‖b k j‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖a k j‖]
    exact ⟨by nlinarith [norm_nonneg (a k j)], by nlinarith [norm_nonneg (b k j)]⟩
  let c : ℕ → ℂ := fun k => (P (ψ k)).leadingCoeff * ∏ j : Fin d, (s k j : ℂ)
  have hproj_fac : ∀ k, P (ψ k) = Polynomial.C (c k) *
      ∏ j : Fin d, (Polynomial.C (a k j) * Polynomial.X - Polynomial.C (b k j)) := by
    intro k
    rw [hz_fac k]
    have hlin : ∀ j : Fin d,
        Polynomial.X - Polynomial.C (z k j) =
          Polynomial.C (s k j : ℂ) *
            (Polynomial.C (a k j) * Polynomial.X - Polynomial.C (b k j)) := by
      intro j
      have hne : (s k j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos k j).ne'
      rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul]
      have h1 : (s k j : ℂ) * a k j = 1 := by
        dsimp [a]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hs_pos k j).ne', Complex.ofReal_one]
      have h2 : (s k j : ℂ) * b k j = z k j := mul_div_cancel₀ _ hne
      rw [h1, h2, map_one, one_mul]
    simp_rw [hlin, Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← map_mul]
    rfl
  let x : ℕ → (Fin d → ℂ × ℂ) := fun k j => (a k j, b k j)
  have hx_mem : ∀ k, x k ∈ Metric.closedBall (0 : Fin d → ℂ × ℂ) 1 := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun j => hab_le_one k j
  obtain ⟨x₀, _, φ, hφ_mono, hφ_tendsto⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hx_mem
  have hφ_top : Filter.Tendsto φ Filter.atTop Filter.atTop := hφ_mono.tendsto_atTop
  let a₀ : Fin d → ℂ := fun j => (x₀ j).1
  let b₀ : Fin d → ℂ := fun j => (x₀ j).2
  have ha_tendsto : ∀ j, Filter.Tendsto (fun k => a (φ k) j) Filter.atTop (nhds (a₀ j)) :=
    fun j => continuous_fst.continuousAt.tendsto.comp
      ((continuous_apply j).continuousAt.tendsto.comp hφ_tendsto)
  have hb_tendsto : ∀ j, Filter.Tendsto (fun k => b (φ k) j) Filter.atTop (nhds (b₀ j)) :=
    fun j => continuous_snd.continuousAt.tendsto.comp
      ((continuous_apply j).continuousAt.tendsto.comp hφ_tendsto)
  have hab₀_sq : ∀ j, ‖a₀ j‖ ^ 2 + ‖b₀ j‖ ^ 2 = 1 := by
    intro j
    have ht : Filter.Tendsto (fun k => ‖a (φ k) j‖ ^ 2 + ‖b (φ k) j‖ ^ 2) Filter.atTop
        (nhds (‖a₀ j‖ ^ 2 + ‖b₀ j‖ ^ 2)) :=
      (((ha_tendsto j).norm.pow 2).add ((hb_tendsto j).norm.pow 2))
    have hconst : (fun k => ‖a (φ k) j‖ ^ 2 + ‖b (φ k) j‖ ^ 2) = fun _ => (1 : ℝ) :=
      funext fun k => hab_norm_sq (φ k) j
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  let R : ℕ → Polynomial ℂ := fun k =>
    ∏ j : Fin d, (Polynomial.C (a k j) * Polynomial.X - Polynomial.C (b k j))
  let R₀ : Polynomial ℂ :=
    ∏ j : Fin d, (Polynomial.C (a₀ j) * Polynomial.X - Polynomial.C (b₀ j))
  have hR₀_ne : R₀ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => linear_poly_ne_zero_of_ne ?_
    by_contra hboth
    push Not at hboth
    have hsq := hab₀_sq j
    simp [hboth.1, hboth.2] at hsq
  have hR_tendsto : ∀ m, Filter.Tendsto (fun k => (R (φ k)).coeff m) Filter.atTop
      (nhds (R₀.coeff m)) :=
    coeff_prod_linear_tendsto ha_tendsto hb_tendsto Finset.univ
  let m₀ : ℕ := R₀.natDegree
  have hRm₀_ne : R₀.coeff m₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR₀_ne
  let c₀ : ℂ := P₀.coeff m₀ / R₀.coeff m₀
  have hc_tendsto : Filter.Tendsto (fun k => c (φ k)) Filter.atTop (nhds c₀) := by
    have hnum : Filter.Tendsto (fun k => (P (ψ (φ k))).coeff m₀) Filter.atTop
        (nhds (P₀.coeff m₀)) :=
      (hconv m₀).comp (hψ_top.comp hφ_top)
    have hdiv := hnum.div (hR_tendsto m₀) hRm₀_ne
    have hev : ∀ᶠ k in Filter.atTop, (P (ψ (φ k))).coeff m₀ / (R (φ k)).coeff m₀ = c (φ k) := by
      refine ((hR_tendsto m₀).eventually_ne hRm₀_ne).mono fun k hk => ?_
      rw [hproj_fac (φ k), Polynomial.coeff_C_mul, mul_div_cancel_right₀ _ hk]
    exact hdiv.congr' hev
  have hP₀_eq : P₀ = Polynomial.C c₀ * R₀ := by
    ext m
    have h1 : Filter.Tendsto (fun k => (P (ψ (φ k))).coeff m) Filter.atTop (nhds (P₀.coeff m)) :=
      (hconv m).comp (hψ_top.comp hφ_top)
    have h2 : Filter.Tendsto (fun k => (P (ψ (φ k))).coeff m) Filter.atTop
        (nhds ((Polynomial.C c₀ * R₀).coeff m)) := by
      have hmul := hc_tendsto.mul (hR_tendsto m)
      simpa [hproj_fac, Polynomial.coeff_C_mul] using hmul
    exact tendsto_nhds_unique h1 h2
  have hc₀_ne : c₀ ≠ 0 := by
    intro hc0
    rw [hc0, map_zero, zero_mul] at hP₀_eq
    exact hP₀ hP₀_eq
  intro hzero0
  rw [hP₀_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hzero0
  have hprod0 : ∏ j : Fin d, (Polynomial.C (a₀ j) * Polynomial.X - Polynomial.C (b₀ j)).eval 0 = 0 :=
    (mul_eq_zero.mp hzero0).resolve_left hc₀_ne
  obtain ⟨j₀, _, hj₀⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hb₀0 : b₀ j₀ = 0 := by simpa using hj₀
  have ha₀_ne : a₀ j₀ ≠ 0 := by
    intro ha0
    have hsq := hab₀_sq j₀
    simp [ha0, hb₀0] at hsq
  have hz_tendsto : Filter.Tendsto (fun k => z (φ k) j₀) Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun k => b (φ k) j₀ / a (φ k) j₀) Filter.atTop
        (nhds (b₀ j₀ / a₀ j₀)) :=
      (hb_tendsto j₀).div (ha_tendsto j₀) ha₀_ne
    rw [hb₀0, zero_div] at hdiv
    refine hdiv.congr fun k => ?_
    dsimp [a, b]
    have hsp : (s (φ k) j₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos (φ k) j₀).ne'
    rw [Complex.ofReal_inv, div_inv_eq_mul, div_mul_cancel₀ _ hsp]
  have hev_small : ∀ᶠ k in Filter.atTop, ‖z (φ k) j₀‖ < r := by
    have hnorm := hz_tendsto.norm
    rw [norm_zero] at hnorm
    exact hnorm.eventually (gt_mem_nhds hr)
  obtain ⟨k, hk⟩ := hev_small.exists
  apply hfree (ψ (φ k)) (z (φ k) j₀) hk
  rw [hz_fac (φ k), Polynomial.eval_mul, Polynomial.eval_prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp))

/-- Elementary real monic polynomial root continuity: if monic degree-`n` real polynomials
with roots `r_seq k : Fin n → ℝ` converge coefficientwise to a monic degree-`n` polynomial `P₀`,
then along a subsequence `r_seq (φ k)` converges pointwise to a root tuple `r₀` of `P₀`. -/
theorem monic_real_roots_tendsto_subseq {n : ℕ}
    {r_seq : ℕ → Fin n → ℝ} {P₀ : Polynomial ℝ}
    (hmon : P₀.Monic) (hdeg : P₀.natDegree = n)
    (hconv : ∀ m, Filter.Tendsto
      (fun k => (∏ j : Fin n, (Polynomial.X - Polynomial.C (r_seq k j))).coeff m)
      Filter.atTop (nhds (P₀.coeff m))) :
    ∃ (r₀ : Fin n → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ j, Filter.Tendsto (fun k => r_seq (φ k) j) Filter.atTop (nhds (r₀ j))) ∧
      P₀ = ∏ j : Fin n, (Polynomial.X - Polynomial.C (r₀ j)) := by
  let P : ℕ → Polynomial ℝ := fun k => ∏ j : Fin n, (Polynomial.X - Polynomial.C (r_seq k j))
  let s : ℕ → Fin n → ℝ := fun k j => Real.sqrt (1 + (r_seq k j) ^ 2)
  have hs_pos : ∀ k j, 0 < s k j := fun k j => Real.sqrt_pos.mpr (by positivity)
  have hs_sq : ∀ k j, (s k j) ^ 2 = 1 + (r_seq k j) ^ 2 := fun k j =>
    Real.sq_sqrt (by positivity)
  let a : ℕ → Fin n → ℝ := fun k j => (s k j)⁻¹
  let b : ℕ → Fin n → ℝ := fun k j => r_seq k j / s k j
  have hab_sq : ∀ k j, (a k j) ^ 2 + (b k j) ^ 2 = 1 := by
    intro k j
    dsimp [a, b]
    rw [inv_pow, ← one_div, div_pow, ← add_div, hs_sq k j, div_self (by positivity)]
  have hab_le_one : ∀ k j, ‖(a k j, b k j)‖ ≤ 1 := by
    intro k j
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsum := hab_sq k j
    have ha2 : |a k j| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [sq_nonneg (b k j)]
    have hb2 : |b k j| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [sq_nonneg (a k j)]
    exact ⟨by nlinarith [abs_nonneg (a k j)], by nlinarith [abs_nonneg (b k j)]⟩
  let c : ℕ → ℝ := fun k => ∏ j : Fin n, s k j
  have hproj_fac : ∀ k, P k = Polynomial.C (c k) *
      ∏ j : Fin n, (Polynomial.C (a k j) * Polynomial.X - Polynomial.C (b k j)) := by
    intro k
    dsimp [P, c]
    have hlin : ∀ j : Fin n,
        Polynomial.X - Polynomial.C (r_seq k j) =
          Polynomial.C (s k j) * (Polynomial.C (a k j) * Polynomial.X - Polynomial.C (b k j)) := by
      intro j
      rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul]
      have h1 : s k j * a k j = 1 := mul_inv_cancel₀ (hs_pos k j).ne'
      have h2 : s k j * b k j = r_seq k j := mul_div_cancel₀ _ (hs_pos k j).ne'
      rw [h1, h2, map_one, one_mul]
    simp_rw [hlin, Finset.prod_mul_distrib, ← map_prod]
  let x : ℕ → (Fin n → ℝ × ℝ) := fun k j => (a k j, b k j)
  have hx_mem : ∀ k, x k ∈ Metric.closedBall (0 : Fin n → ℝ × ℝ) 1 := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun j => hab_le_one k j
  obtain ⟨x₀, _, φ, hφ_mono, hφ_tendsto⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hx_mem
  have hφ_top : Filter.Tendsto φ Filter.atTop Filter.atTop := hφ_mono.tendsto_atTop
  let a₀ : Fin n → ℝ := fun j => (x₀ j).1
  let b₀ : Fin n → ℝ := fun j => (x₀ j).2
  have ha_tendsto : ∀ j, Filter.Tendsto (fun k => a (φ k) j) Filter.atTop (nhds (a₀ j)) :=
    fun j => continuous_fst.continuousAt.tendsto.comp
      ((continuous_apply j).continuousAt.tendsto.comp hφ_tendsto)
  have hb_tendsto : ∀ j, Filter.Tendsto (fun k => b (φ k) j) Filter.atTop (nhds (b₀ j)) :=
    fun j => continuous_snd.continuousAt.tendsto.comp
      ((continuous_apply j).continuousAt.tendsto.comp hφ_tendsto)
  have hab₀_sq : ∀ j, (a₀ j) ^ 2 + (b₀ j) ^ 2 = 1 := by
    intro j
    have ht : Filter.Tendsto (fun k => (a (φ k) j) ^ 2 + (b (φ k) j) ^ 2) Filter.atTop
        (nhds ((a₀ j) ^ 2 + (b₀ j) ^ 2)) :=
      ((ha_tendsto j).pow 2).add ((hb_tendsto j).pow 2)
    have hconst : (fun k => (a (φ k) j) ^ 2 + (b (φ k) j) ^ 2) = fun _ => (1 : ℝ) :=
      funext fun k => hab_sq (φ k) j
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  let R : ℕ → Polynomial ℝ := fun k =>
    ∏ j : Fin n, (Polynomial.C (a k j) * Polynomial.X - Polynomial.C (b k j))
  let R₀ : Polynomial ℝ :=
    ∏ j : Fin n, (Polynomial.C (a₀ j) * Polynomial.X - Polynomial.C (b₀ j))
  have hR₀_ne : R₀ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => linear_poly_ne_zero_of_ne ?_
    by_contra hboth
    push Not at hboth
    have hsq := hab₀_sq j
    simp [hboth.1, hboth.2] at hsq
  have hR_tendsto : ∀ m, Filter.Tendsto (fun k => (R (φ k)).coeff m) Filter.atTop
      (nhds (R₀.coeff m)) :=
    coeff_prod_linear_tendsto ha_tendsto hb_tendsto Finset.univ
  let m₀ : ℕ := R₀.natDegree
  have hRm₀_ne : R₀.coeff m₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR₀_ne
  let c₀ : ℝ := P₀.coeff m₀ / R₀.coeff m₀
  have hc_tendsto : Filter.Tendsto (fun k => c (φ k)) Filter.atTop (nhds c₀) := by
    have hnum : Filter.Tendsto (fun k => (P (φ k)).coeff m₀) Filter.atTop (nhds (P₀.coeff m₀)) :=
      (hconv m₀).comp hφ_top
    have hdiv := hnum.div (hR_tendsto m₀) hRm₀_ne
    have hev : ∀ᶠ k in Filter.atTop, (P (φ k)).coeff m₀ / (R (φ k)).coeff m₀ = c (φ k) := by
      refine ((hR_tendsto m₀).eventually_ne hRm₀_ne).mono fun k hk => ?_
      rw [hproj_fac (φ k), Polynomial.coeff_C_mul, mul_div_cancel_right₀ _ hk]
    exact hdiv.congr' hev
  have hP₀_eq : P₀ = Polynomial.C c₀ * R₀ := by
    ext m
    have h1 : Filter.Tendsto (fun k => (P (φ k)).coeff m) Filter.atTop (nhds (P₀.coeff m)) :=
      (hconv m).comp hφ_top
    have h2 : Filter.Tendsto (fun k => (P (φ k)).coeff m) Filter.atTop
        (nhds ((Polynomial.C c₀ * R₀).coeff m)) := by
      have hmul := hc_tendsto.mul (hR_tendsto m)
      simpa [hproj_fac, Polynomial.coeff_C_mul] using hmul
    exact tendsto_nhds_unique h1 h2
  have ha₀_ne : ∀ j : Fin n, a₀ j ≠ 0 := by
    intro j₀ ha0
    have hdeg_le : R₀.natDegree ≤ n - 1 := by
      have hsplit : R₀ = (Polynomial.C (a₀ j₀) * Polynomial.X - Polynomial.C (b₀ j₀)) *
          ∏ j ∈ Finset.univ.erase j₀, (Polynomial.C (a₀ j) * Polynomial.X - Polynomial.C (b₀ j)) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)).symm
      rw [hsplit]
      have hdeg1 : (Polynomial.C (a₀ j₀) * Polynomial.X - Polynomial.C (b₀ j₀)).natDegree = 0 := by
        rw [ha0, map_zero, zero_mul, zero_sub, Polynomial.natDegree_neg, Polynomial.natDegree_C]
      have hdeg2 : (∏ j ∈ Finset.univ.erase j₀,
          (Polynomial.C (a₀ j) * Polynomial.X - Polynomial.C (b₀ j))).natDegree ≤ n - 1 := by
        calc
          (∏ j ∈ Finset.univ.erase j₀,
              (Polynomial.C (a₀ j) * Polynomial.X - Polynomial.C (b₀ j))).natDegree
              ≤ ∑ j ∈ Finset.univ.erase j₀,
                  (Polynomial.C (a₀ j) * Polynomial.X - Polynomial.C (b₀ j)).natDegree :=
                Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _j ∈ Finset.univ.erase j₀, 1 := by
                refine Finset.sum_le_sum fun j _ => ?_
                exact (Polynomial.natDegree_sub_le _ _).trans
                  (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
          _ = n - 1 := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
      exact (Polynomial.natDegree_mul_le).trans (by omega)
    have hPdeg : P₀.natDegree ≤ n - 1 := by
      rw [hP₀_eq]
      exact (Polynomial.natDegree_C_mul_le _ _).trans hdeg_le
    have hn_pos : 0 < n := Fin.pos j₀
    omega
  let r₀ : Fin n → ℝ := fun j => b₀ j / a₀ j
  refine ⟨r₀, φ, hφ_mono, ?_, ?_⟩
  · intro j
    have hdiv := (hb_tendsto j).div (ha_tendsto j) (ha₀_ne j)
    refine hdiv.congr fun k => ?_
    dsimp [a, b]
    rw [div_inv_eq_mul, div_mul_cancel₀ _ (hs_pos (φ k) j).ne']
  · have hR₀_rew : R₀ = Polynomial.C (∏ j : Fin n, a₀ j) *
        ∏ j : Fin n, (Polynomial.X - Polynomial.C (r₀ j)) := by
      dsimp [R₀, r₀]
      have hfac : ∀ j : Fin n,
          Polynomial.C (a₀ j) * Polynomial.X - Polynomial.C (b₀ j) =
            Polynomial.C (a₀ j) * (Polynomial.X - Polynomial.C (b₀ j / a₀ j)) := by
        intro j
        rw [mul_sub, ← map_mul, mul_div_cancel₀ _ (ha₀_ne j)]
      simp_rw [hfac, Finset.prod_mul_distrib, ← map_prod]
    rw [hR₀_rew, ← mul_assoc, ← map_mul] at hP₀_eq
    have hmon_prod : (∏ j : Fin n, (Polynomial.X - Polynomial.C (r₀ j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hdeg_prod : (∏ j : Fin n, (Polynomial.X - Polynomial.C (r₀ j))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
      simp
    have hP0_c : P₀.coeff n = 1 :=
      (congrArg (fun d => P₀.coeff d) hdeg.symm).trans hmon.coeff_natDegree
    have hprod_c : (∏ j : Fin n, (Polynomial.X - Polynomial.C (r₀ j))).coeff n = 1 :=
      (congrArg (fun d => (∏ j : Fin n, (Polynomial.X - Polynomial.C (r₀ j))).coeff d)
        hdeg_prod.symm).trans hmon_prod.coeff_natDegree
    have hc_one : c₀ * ∏ j : Fin n, a₀ j = 1 := by
      have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff n) hP₀_eq
      rw [hP0_c, Polynomial.coeff_C_mul, hprod_c, mul_one] at hcoeff
      exact hcoeff.symm
    rw [hP₀_eq, hc_one, map_one, one_mul]

/-! ### Conditioning Stability (`X^(0)` and `X^(1)`) and Bivariate Kernel Decomposition -/

/-- Marginal probability `m = P(last ∈ X)` of the last coordinate `Fin.last n`. -/
def marginalLast {n : ℕ} (p : Finset (Fin (n + 1)) → ℝ) : ℝ :=
  ∑ A : Finset (Fin (n + 1)) with Fin.last n ∈ A, p A

/-- Conditional distribution `X^(0) = (X | last ∉ X)` on `Fin n`. -/
noncomputable def cond0 {n : ℕ} (p : Finset (Fin (n + 1)) → ℝ) (B : Finset (Fin n)) : ℝ :=
  p (B.map Fin.castSuccEmb) / (1 - marginalLast p)

/-- Conditional distribution `X^(1) = (X \ {last} | last ∈ X)` on `Fin n`. -/
noncomputable def cond1 {n : ℕ} (p : Finset (Fin (n + 1)) → ℝ) (B : Finset (Fin n)) : ℝ :=
  p (insert (Fin.last n) (B.map Fin.castSuccEmb)) / marginalLast p

/-- Equivalence splitting `Finset (Fin (n + 1))` by membership of `Fin.last n`. -/
def splitFinsetLastEquiv (n : ℕ) :
    Finset (Fin (n + 1)) ≃ Finset (Fin n) ⊕ Finset (Fin n) where
  toFun A :=
    if Fin.last n ∈ A then
      Sum.inr (Finset.univ.filter fun y : Fin n => Fin.castSucc y ∈ A)
    else
      Sum.inl (Finset.univ.filter fun y : Fin n => Fin.castSucc y ∈ A)
  invFun := Sum.elim (fun B => B.map Fin.castSuccEmb)
    (fun B => insert (Fin.last n) (B.map Fin.castSuccEmb))
  left_inv A := by
    by_cases h : Fin.last n ∈ A
    · simp only [h, ↓reduceIte, Sum.elim_inr]
      ext x
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castSuccEmb_apply]
      constructor
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact h
        · exact hy
      · intro hx
        refine Fin.lastCases (fun _ => Or.inl rfl) (fun y hy => Or.inr ⟨y, hy, rfl⟩) x hx
    · simp only [h, ↓reduceIte, Sum.elim_inl]
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        refine Fin.lastCases (fun hlast => (h hlast).elim) (fun y hy => ⟨y, hy, rfl⟩) x hx
  right_inv x := by
    rcases x with B | B
    · have hnot : Fin.last n ∉ B.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        exact fun y _ => Fin.castSucc_ne_last y
      simp only [Sum.elim_inl, hnot, ↓reduceIte, Sum.inl.injEq]
      ext y
      simp
    · have hmem : Fin.last n ∈ insert (Fin.last n) (B.map Fin.castSuccEmb) :=
        Finset.mem_insert_self _ _
      simp only [Sum.elim_inr, hmem, ↓reduceIte, Sum.inr.injEq]
      ext y
      simp [Fin.castSucc_ne_last]

lemma sum_finset_succ_split {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Finset (Fin (n + 1)) → M) :
    ∑ A : Finset (Fin (n + 1)), f A =
      (∑ B : Finset (Fin n), f (B.map Fin.castSuccEmb)) +
      (∑ B : Finset (Fin n), f (insert (Fin.last n) (B.map Fin.castSuccEmb))) := by
  rw [← Fintype.sum_equiv (splitFinsetLastEquiv n).symm _ _ (fun _ => rfl), Fintype.sum_sum_type]
  rfl

lemma sum_insert_last_eq {n : ℕ} (p : Finset (Fin (n + 1)) → ℝ) :
    ∑ B : Finset (Fin n), p (insert (Fin.last n) (B.map Fin.castSuccEmb)) = marginalLast p := by
  unfold marginalLast
  rw [Finset.sum_filter, sum_finset_succ_split]
  have h0 : ∑ B : Finset (Fin n),
      (if Fin.last n ∈ B.map Fin.castSuccEmb then p (B.map Fin.castSuccEmb) else 0) = 0 := by
    refine Finset.sum_eq_zero fun B _ => ?_
    have hnot : Fin.last n ∉ B.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      exact fun y _ => Fin.castSucc_ne_last y
    simp [hnot]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun B _ => by simp

lemma marginalLast_bounds {n : ℕ} {p : Finset (Fin (n + 1)) → ℝ}
    (hp_nonneg : ∀ A, 0 ≤ p A) (hp_sum : ∑ A : Finset (Fin (n + 1)), p A = 1) :
    0 ≤ marginalLast p ∧ marginalLast p ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun A _ => hp_nonneg A
  · calc
      marginalLast p ≤ ∑ A : Finset (Fin (n + 1)), p A :=
        Finset.sum_le_univ_sum_of_nonneg hp_nonneg
      _ = 1 := hp_sum

lemma sum_cond0_num {n : ℕ} {p : Finset (Fin (n + 1)) → ℝ}
    (hp_sum : ∑ A : Finset (Fin (n + 1)), p A = 1) :
    ∑ B : Finset (Fin n), p (B.map Fin.castSuccEmb) = 1 - marginalLast p := by
  have h := sum_finset_succ_split p
  rw [hp_sum, sum_insert_last_eq] at h
  linarith

private lemma prod_castSucc_snoc {n : ℕ} (B : Finset (Fin n)) (u : Fin n → ℂ) (v : ℂ) :
    ∏ i ∈ B.map Fin.castSuccEmb, Fin.snoc u v i = ∏ i ∈ B, u i := by
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => by simp

private lemma prod_insert_last_snoc {n : ℕ} (B : Finset (Fin n)) (u : Fin n → ℂ) (v : ℂ) :
    ∏ i ∈ insert (Fin.last n) (B.map Fin.castSuccEmb), Fin.snoc u v i =
      v * ∏ i ∈ B, u i := by
  have hnot : Fin.last n ∉ B.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun y _ => Fin.castSucc_ne_last y
  rw [Finset.prod_insert hnot, Fin.snoc_last, prod_castSucc_snoc]

private lemma sum_weighted_shift_poly_ne_zero {n : ℕ} {q : Finset (Fin n) → ℝ}
    (hq_nonneg : ∀ B, 0 ≤ q B) (hq_sum : 0 < ∑ B : Finset (Fin n), q B)
    (w : Fin n → ℂ) :
    (∑ B : Finset (Fin n), Polynomial.C (q B : ℂ) * ∏ i ∈ B, (Polynomial.X + Polynomial.C (w i)))
      ≠ 0 := by
  let supp : Finset (Finset (Fin n)) := Finset.univ.filter fun B => 0 < q B
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∑ B : Finset (Fin n), q B = 0 := by
      refine Finset.sum_eq_zero fun B _ => ?_
      have hnot : B ∉ supp := by simp [hemp]
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hq_nonneg B)
    linarith
  obtain ⟨B_max, hB_max_mem, hB_max⟩ := supp.exists_max_image Finset.card hsupp_ne
  let d : ℕ := B_max.card
  intro hzero
  have hcoeff := congrArg (fun P : Polynomial ℂ => (P.coeff d).re) hzero
  simp only [Polynomial.coeff_zero, Complex.zero_re, Polynomial.finsetSum_coeff, Complex.re_sum]
    at hcoeff
  have hterm : ∀ B : Finset (Fin n),
      ((Polynomial.C (q B : ℂ) * ∏ i ∈ B, (Polynomial.X + Polynomial.C (w i))).coeff d).re =
        if B.card = d then q B else 0 := by
    intro B
    by_cases hlt : B.card < d
    · have hne : B.card ≠ d := hlt.ne
      simp only [hne, ↓reduceIte]
      have hdeg : (∏ i ∈ B, (Polynomial.X + Polynomial.C (w i))).natDegree = B.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C _)]
        simp
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hlt),
        mul_zero, Complex.zero_re]
    · by_cases heq : B.card = d
      · simp only [heq, ↓reduceIte]
        have hmon : (∏ i ∈ B, (Polynomial.X + Polynomial.C (w i))).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _
        have hdeg : (∏ i ∈ B, (Polynomial.X + Polynomial.C (w i))).natDegree = d := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C _)]
          simpa using heq
        rw [Polynomial.coeff_C_mul, ← hdeg, hmon.coeff_natDegree, mul_one, Complex.ofReal_re]
      · have hgt : d < B.card := by omega
        simp only [heq, ↓reduceIte]
        have hq0 : q B = 0 := by
          by_contra hne0
          have hpos : 0 < q B := lt_of_le_of_ne (hq_nonneg B) (Ne.symm hne0)
          have hle := hB_max B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
          omega
        simp [hq0]
  simp_rw [hterm] at hcoeff
  have hpos : 0 < ∑ B : Finset (Fin n), if B.card = d then q B else 0 := by
    refine Finset.sum_pos' (fun B _ => by split_ifs <;> [exact hq_nonneg B; exact le_rfl])
      ⟨B_max, Finset.mem_univ _, ?_⟩
    simp only [d, ↓reduceIte]
    exact (Finset.mem_filter.mp hB_max_mem).2
  linarith

/-- Lemma 1(b), Part 1: conditioning on `last ∉ X` preserves strong Rayleighness. -/
theorem isStronglyRayleigh_cond0 {n : ℕ} {p : Finset (Fin (n + 1)) → ℝ}
    (hp : IsStronglyRayleigh p) (hm : marginalLast p < 1) :
    IsStronglyRayleigh (cond0 p) := by
  have h1m : 0 < 1 - marginalLast p := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro B; exact div_nonneg (hp.1 _) h1m.le
  · simp only [cond0, ← Finset.sum_div, sum_cond0_num hp.2.1, div_self h1m.ne']
  · intro w hw
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hsum : ∑ A : Finset (Fin 0), (cond0 p A : ℂ) * ∏ i ∈ A, w i = 1 := by
        have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
          ext A; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Finset.eq_empty_of_isEmpty A
        rw [huniv, Finset.sum_singleton, Finset.prod_empty, mul_one]
        have h1 : ∑ B : Finset (Fin 0), cond0 p B = 1 := by
          simp only [cond0, ← Finset.sum_div, sum_cond0_num hp.2.1, div_self h1m.ne']
        rw [huniv, Finset.sum_singleton] at h1
        exact_mod_cast h1
      rw [hsum]
      exact one_ne_zero
    · let P₀ : Polynomial ℂ :=
        ∑ B : Finset (Fin n), Polynomial.C (p (B.map Fin.castSuccEmb) : ℂ) *
          ∏ i ∈ B, (Polynomial.X + Polynomial.C (w i))
      let P₁ : Polynomial ℂ :=
        ∑ B : Finset (Fin n), Polynomial.C (p (insert (Fin.last n) (B.map Fin.castSuccEmb)) : ℂ) *
          ∏ i ∈ B, (Polynomial.X + Polynomial.C (w i))
      let Pseq : ℕ → Polynomial ℂ :=
        fun k => P₀ + Polynomial.C (Complex.I / ((k + 1 : ℕ) : ℂ)) * P₁
      have hP₀_ne : P₀ ≠ 0 := sum_weighted_shift_poly_ne_zero (fun B => hp.1 _)
        (by rw [sum_cond0_num hp.2.1]; exact h1m) w
      have hdeg_le : ∀ (q : Finset (Fin n) → ℝ),
          (∑ B : Finset (Fin n), Polynomial.C (q B : ℂ) *
            ∏ i ∈ B, (Polynomial.X + Polynomial.C (w i))).natDegree ≤ n := fun q => by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le n, fun B _ => ?_⟩
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C _)]
        simpa using (B.card_le_univ.trans_eq (Fintype.card_fin n))
      have hPseq_deg : ∀ k, (Pseq k).natDegree ≤ n := fun k =>
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (hdeg_le _) ((Polynomial.natDegree_C_mul_le _ _).trans (hdeg_le _)))
      have hPseq_conv : ∀ m, Filter.Tendsto (fun k => (Pseq k).coeff m) Filter.atTop
          (nhds (P₀.coeff m)) := by
        intro m
        have hzero : Filter.Tendsto (fun k : ℕ => Complex.I / ((k + 1 : ℕ) : ℂ)) Filter.atTop
            (nhds 0) := by
          have hr : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
          have hinv : Filter.Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ) : ℂ)⁻¹) Filter.atTop
              (nhds 0) := by
            have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hr
            simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using hcomp
          have hmul := tendsto_const_nhds (x := Complex.I).mul hinv
          simpa only [div_eq_mul_inv, mul_zero, Complex.ofReal_natCast] using hmul
        have ht := (tendsto_const_nhds (x := P₀.coeff m)).add
          (hzero.mul (tendsto_const_nhds (x := P₁.coeff m)))
        simpa [Pseq, Polynomial.coeff_add, Polynomial.coeff_C_mul] using ht
      have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := (Finset.univ : Finset (Fin n)).exists_min_image (fun i => (w i).im)
        hne_fin
      let r : ℝ := (w i₀).im / 2
      have hr : 0 < r := half_pos (hw i₀)
      have hfree : ∀ k (s : ℂ), ‖s‖ < r → (Pseq k).eval s ≠ 0 := by
        intro k s hs
        have heval : (Pseq k).eval s =
            genPoly p (Fin.snoc (fun i => w i + s) (Complex.I / ((k + 1 : ℕ) : ℂ))) := by
          unfold genPoly
          rw [sum_finset_succ_split]
          simp only [Pseq, P₀, P₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_X,
            prod_castSucc_snoc, prod_insert_last_snoc, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun B _ => ?_
            congr 1; refine Finset.prod_congr rfl fun i _ => add_comm s (w i)
          · refine Finset.sum_congr rfl fun B _ => ?_
            have hp_eq : ∏ i ∈ B, (s + w i) = ∏ i ∈ B, (w i + s) :=
              Finset.prod_congr rfl fun i _ => add_comm s (w i)
            rw [hp_eq]; ring
        rw [heval]
        refine hp.2.2 _ fun j => ?_
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Fin.snoc_last]
          have hrew : Complex.I / ((k + 1 : ℕ) : ℂ) =
              Complex.I * ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
            rw [div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_natCast]
          rw [hrew, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im]
          simp only [zero_mul, one_mul, zero_add]
          positivity
        · rw [Fin.snoc_castSucc, Complex.add_im]
          have habs : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
          have hle : (w i₀).im ≤ (w i).im := hi₀ i (Finset.mem_univ i)
          have hneg : -((w i₀).im / 2) < s.im := by
            have := (abs_le.mp habs).1
            dsimp only [r] at hs
            linarith
          linarith [hw i₀]
      have hP₀_eval : P₀.eval 0 ≠ 0 :=
        poly_hurwitz_zero_free hP₀_ne hr hPseq_deg hPseq_conv hfree
      have hrel : P₀.eval 0 = ((1 - marginalLast p : ℝ) : ℂ) *
          ∑ B : Finset (Fin n), (cond0 p B : ℂ) * ∏ i ∈ B, w i := by
        simp only [P₀, cond0, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Complex.ofReal_div, ← mul_assoc,
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h1m.ne')]
      intro hzero
      rw [hzero, mul_zero] at hrel
      exact hP₀_eval hrel

/-- Lemma 1(b), Part 2: conditioning on `last ∈ X` preserves strong Rayleighness. -/
theorem isStronglyRayleigh_cond1 {n : ℕ} {p : Finset (Fin (n + 1)) → ℝ}
    (hp : IsStronglyRayleigh p) (hm : 0 < marginalLast p) :
    IsStronglyRayleigh (cond1 p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B; exact div_nonneg (hp.1 _) hm.le
  · simp only [cond1, ← Finset.sum_div, sum_insert_last_eq, div_self hm.ne']
  · intro w hw
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hsum : ∑ A : Finset (Fin 0), (cond1 p A : ℂ) * ∏ i ∈ A, w i = 1 := by
        have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
          ext A; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Finset.eq_empty_of_isEmpty A
        rw [huniv, Finset.sum_singleton, Finset.prod_empty, mul_one]
        have h1 : ∑ B : Finset (Fin 0), cond1 p B = 1 := by
          simp only [cond1, ← Finset.sum_div, sum_insert_last_eq, div_self hm.ne']
        rw [huniv, Finset.sum_singleton] at h1
        exact_mod_cast h1
      rw [hsum]
      exact one_ne_zero
    · let P₀ : Polynomial ℂ :=
        ∑ B : Finset (Fin n), Polynomial.C (p (B.map Fin.castSuccEmb) : ℂ) *
          ∏ i ∈ B, (Polynomial.X + Polynomial.C (w i))
      let P₁ : Polynomial ℂ :=
        ∑ B : Finset (Fin n), Polynomial.C (p (insert (Fin.last n) (B.map Fin.castSuccEmb)) : ℂ) *
          ∏ i ∈ B, (Polynomial.X + Polynomial.C (w i))
      let Q₀ : Polynomial ℂ := Polynomial.C Complex.I * P₁
      let Qseq : ℕ → Polynomial ℂ :=
        fun k => Q₀ + Polynomial.C ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * P₀
      have hP₁_ne : P₁ ≠ 0 := sum_weighted_shift_poly_ne_zero (fun B => hp.1 _)
        (by rw [sum_insert_last_eq]; exact hm) w
      have hQ₀_ne : Q₀ ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr Complex.I_ne_zero) hP₁_ne
      have hdeg_le : ∀ (q : Finset (Fin n) → ℝ),
          (∑ B : Finset (Fin n), Polynomial.C (q B : ℂ) *
            ∏ i ∈ B, (Polynomial.X + Polynomial.C (w i))).natDegree ≤ n := fun q => by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le n, fun B _ => ?_⟩
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C _)]
        simpa using (B.card_le_univ.trans_eq (Fintype.card_fin n))
      have hQseq_deg : ∀ k, (Qseq k).natDegree ≤ n := fun k =>
        (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (hdeg_le _))
            ((Polynomial.natDegree_C_mul_le _ _).trans (hdeg_le _)))
      have hQseq_conv : ∀ m, Filter.Tendsto (fun k => (Qseq k).coeff m) Filter.atTop
          (nhds (Q₀.coeff m)) := by
        intro m
        have hinv : Filter.Tendsto (fun k : ℕ => ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) Filter.atTop
            (nhds 0) := by
          have hr : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
          exact (Complex.continuous_ofReal.tendsto 0).comp hr
        have ht := (tendsto_const_nhds (x := Q₀.coeff m)).add
          (hinv.mul (tendsto_const_nhds (x := P₀.coeff m)))
        simpa [Qseq, Polynomial.coeff_add, Polynomial.coeff_C_mul] using ht
      have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := (Finset.univ : Finset (Fin n)).exists_min_image (fun i => (w i).im)
        hne_fin
      let r : ℝ := (w i₀).im / 2
      have hr : 0 < r := half_pos (hw i₀)
      have hfree : ∀ k (s : ℂ), ‖s‖ < r → (Qseq k).eval s ≠ 0 := by
        intro k s hs
        have hpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        have hinv_ne : ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (inv_pos.mpr hpos).ne'
        have heval : (Qseq k).eval s =
            ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
              genPoly p (Fin.snoc (fun i => w i + s) (((k + 1 : ℕ) : ℂ) * Complex.I)) := by
          unfold genPoly
          rw [sum_finset_succ_split, mul_add]
          simp only [Qseq, Q₀, P₀, P₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_X,
            prod_castSucc_snoc, prod_insert_last_snoc, Finset.mul_sum]
          rw [add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun B _ => ?_
            have hp_eq : ∏ i ∈ B, (s + w i) = ∏ i ∈ B, (w i + s) :=
              Finset.prod_congr rfl fun i _ => add_comm s (w i)
            rw [hp_eq]
          · refine Finset.sum_congr rfl fun B _ => ?_
            have hp_eq : ∏ i ∈ B, (s + w i) = ∏ i ∈ B, (w i + s) :=
              Finset.prod_congr rfl fun i _ => add_comm s (w i)
            have hcancel : ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) = 1 := by
              rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
                Complex.ofReal_one]
            rw [hp_eq]
            calc
              Complex.I * ((p (insert (Fin.last n) (B.map Fin.castSuccEmb)) : ℂ) *
                  ∏ i ∈ B, (w i + s))
                  = ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) *
                      (Complex.I * ((p (insert (Fin.last n) (B.map Fin.castSuccEmb)) : ℂ) *
                        ∏ i ∈ B, (w i + s))) := by rw [hcancel, one_mul]
              _ = ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
                    ((p (insert (Fin.last n) (B.map Fin.castSuccEmb)) : ℂ) *
                      (((k + 1 : ℕ) : ℂ) * Complex.I * ∏ i ∈ B, (w i + s))) := by ring
        rw [heval]
        refine mul_ne_zero hinv_ne (hp.2.2 _ fun j => ?_)
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Fin.snoc_last, ← Complex.ofReal_natCast, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]
          simp only [mul_one, zero_mul, add_zero]
          exact hpos
        · rw [Fin.snoc_castSucc, Complex.add_im]
          have habs : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
          have hle : (w i₀).im ≤ (w i).im := hi₀ i (Finset.mem_univ i)
          have hneg : -((w i₀).im / 2) < s.im := by
            have := (abs_le.mp habs).1
            dsimp only [r] at hs
            linarith
          linarith [hw i₀]
      have hQ₀_eval : Q₀.eval 0 ≠ 0 :=
        poly_hurwitz_zero_free hQ₀_ne hr hQseq_deg hQseq_conv hfree
      have hrel : Q₀.eval 0 = (Complex.I * (marginalLast p : ℂ)) *
          ∑ B : Finset (Fin n), (cond1 p B : ℂ) * ∏ i ∈ B, w i := by
        simp only [Q₀, P₁, cond1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
          Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Complex.ofReal_div]
        have hm_ne : (marginalLast p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
        calc
          Complex.I * ((p (insert (Fin.last n) (B.map Fin.castSuccEmb)) : ℂ) * ∏ i ∈ B, w i)
              = Complex.I * (((marginalLast p : ℂ) *
                  ((p (insert (Fin.last n) (B.map Fin.castSuccEmb)) : ℂ) / (marginalLast p : ℂ))) *
                  ∏ i ∈ B, w i) := by rw [mul_div_cancel₀ _ hm_ne]
          _ = Complex.I * (marginalLast p : ℂ) *
                ((p (insert (Fin.last n) (B.map Fin.castSuccEmb)) : ℂ) / (marginalLast p : ℂ) *
                  ∏ i ∈ B, w i) := by ring
      intro hzero
      rw [hzero, mul_zero] at hrel
      exact hQ₀_eval hrel

/-! ### Diagonal & Bivariate Splitting Formulas for `diagKernelPoly` and `kernelPoly` -/

lemma compl_map_castSucc {n : ℕ} (B : Finset (Fin n)) :
    (B.map Fin.castSuccEmb)ᶜ = insert (Fin.last n) (Bᶜ.map Fin.castSuccEmb) := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_map, Finset.mem_insert, Fin.castSuccEmb_apply]
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [Fin.castSucc_ne_last]
  · simp [Fin.castSucc_ne_last]

lemma compl_insert_last_map_castSucc {n : ℕ} (B : Finset (Fin n)) :
    (insert (Fin.last n) (B.map Fin.castSuccEmb))ᶜ = Bᶜ.map Fin.castSuccEmb := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [Fin.castSucc_ne_last]
  · simp [Fin.castSucc_ne_last]

lemma diagKernelPoly_split {n : ℕ} {p : Finset (Fin (n + 1)) → ℝ}
    (hm0 : 0 < marginalLast p) (hm1 : marginalLast p < 1) :
    diagKernelPoly p =
      Polynomial.X * (Polynomial.C (1 - marginalLast p) * diagKernelPoly (cond0 p)) +
      (Polynomial.X - 1) * (Polynomial.C (marginalLast p) * diagKernelPoly (cond1 p)) := by
  have h1m : 1 - marginalLast p ≠ 0 := by linarith
  rw [diagKernelPoly_eq_sum_pow, diagKernelPoly_eq_sum_pow, diagKernelPoly_eq_sum_pow,
    sum_finset_succ_split, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun B _ => ?_
    have hnot : Fin.last n ∉ Bᶜ.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      exact fun y _ => Fin.castSucc_ne_last y
    have hC : Polynomial.C (1 - marginalLast p) *
        Polynomial.C (p (B.map Fin.castSuccEmb) / (1 - marginalLast p)) =
        Polynomial.C (p (B.map Fin.castSuccEmb)) := by
      rw [← map_mul, mul_div_cancel₀ _ h1m]
    rw [compl_map_castSucc, Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_map,
      pow_succ', cond0]
    calc
      Polynomial.C (p (B.map Fin.castSuccEmb)) * (Polynomial.X - 1) ^ B.card *
          (Polynomial.X * Polynomial.X ^ Bᶜ.card)
          = (Polynomial.C (1 - marginalLast p) *
              Polynomial.C (p (B.map Fin.castSuccEmb) / (1 - marginalLast p))) *
              (Polynomial.X - 1) ^ B.card * (Polynomial.X * Polynomial.X ^ Bᶜ.card) := by rw [hC]
      _ = Polynomial.X * (Polynomial.C (1 - marginalLast p) *
            (Polynomial.C (p (B.map Fin.castSuccEmb) / (1 - marginalLast p)) *
              (Polynomial.X - 1) ^ B.card * Polynomial.X ^ Bᶜ.card)) := by ring
  · refine Finset.sum_congr rfl fun B _ => ?_
    have hnot : Fin.last n ∉ B.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      exact fun y _ => Fin.castSucc_ne_last y
    have hC : Polynomial.C (marginalLast p) *
        Polynomial.C (p (insert (Fin.last n) (B.map Fin.castSuccEmb)) / marginalLast p) =
        Polynomial.C (p (insert (Fin.last n) (B.map Fin.castSuccEmb))) := by
      rw [← map_mul, mul_div_cancel₀ _ hm0.ne']
    rw [compl_insert_last_map_castSucc, Finset.card_insert_of_notMem hnot, Finset.card_map,
      Finset.card_map, pow_succ', cond1]
    calc
      Polynomial.C (p (insert (Fin.last n) (B.map Fin.castSuccEmb))) *
          ((Polynomial.X - 1) * (Polynomial.X - 1) ^ B.card) * Polynomial.X ^ Bᶜ.card
          = (Polynomial.C (marginalLast p) *
              Polynomial.C (p (insert (Fin.last n) (B.map Fin.castSuccEmb)) / marginalLast p)) *
              ((Polynomial.X - 1) * (Polynomial.X - 1) ^ B.card) * Polynomial.X ^ Bᶜ.card := by
            rw [hC]
      _ = (Polynomial.X - 1) * (Polynomial.C (marginalLast p) *
            (Polynomial.C (p (insert (Fin.last n) (B.map Fin.castSuccEmb)) / marginalLast p) *
              (Polynomial.X - 1) ^ B.card * Polynomial.X ^ Bᶜ.card)) := by ring

lemma diagKernelPoly_eq_X_mul_cond0 {n : ℕ} {p : Finset (Fin (n + 1)) → ℝ}
    (hp_nonneg : ∀ A, 0 ≤ p A) (hm : marginalLast p = 0) :
    diagKernelPoly p = Polynomial.X * diagKernelPoly (cond0 p) := by
  have hzero : ∀ B : Finset (Fin n), p (insert (Fin.last n) (B.map Fin.castSuccEmb)) = 0 := by
    have hsum : ∑ B : Finset (Fin n), p (insert (Fin.last n) (B.map Fin.castSuccEmb)) = 0 := by
      rw [sum_insert_last_eq, hm]
    intro B
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun B _ => hp_nonneg _)).mp hsum B (Finset.mem_univ B)
  rw [diagKernelPoly_eq_sum_pow, diagKernelPoly_eq_sum_pow, sum_finset_succ_split, Finset.mul_sum]
  have hsecond : ∑ B : Finset (Fin n),
      Polynomial.C (p (insert (Fin.last n) (B.map Fin.castSuccEmb))) *
        (Polynomial.X - 1) ^ (insert (Fin.last n) (B.map Fin.castSuccEmb)).card *
        Polynomial.X ^ (insert (Fin.last n) (B.map Fin.castSuccEmb))ᶜ.card = 0 :=
    Finset.sum_eq_zero fun B _ => by simp [hzero B]
  rw [hsecond, add_zero]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hnot : Fin.last n ∉ Bᶜ.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun y _ => Fin.castSucc_ne_last y
  rw [compl_map_castSucc, Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_map,
    pow_succ', cond0, hm, sub_zero, div_one]
  ring

lemma diagKernelPoly_eq_X_sub_one_mul_cond1 {n : ℕ} {p : Finset (Fin (n + 1)) → ℝ}
    (hp_nonneg : ∀ A, 0 ≤ p A) (hp_sum : ∑ A : Finset (Fin (n + 1)), p A = 1)
    (hm : marginalLast p = 1) :
    diagKernelPoly p = (Polynomial.X - 1) * diagKernelPoly (cond1 p) := by
  have hzero : ∀ B : Finset (Fin n), p (B.map Fin.castSuccEmb) = 0 := by
    have hsum : ∑ B : Finset (Fin n), p (B.map Fin.castSuccEmb) = 0 := by
      rw [sum_cond0_num hp_sum, hm, sub_self]
    intro B
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun B _ => hp_nonneg _)).mp hsum B (Finset.mem_univ B)
  rw [diagKernelPoly_eq_sum_pow, diagKernelPoly_eq_sum_pow, sum_finset_succ_split, Finset.mul_sum]
  have hfirst : ∑ B : Finset (Fin n),
      Polynomial.C (p (B.map Fin.castSuccEmb)) *
        (Polynomial.X - 1) ^ (B.map Fin.castSuccEmb).card *
        Polynomial.X ^ (B.map Fin.castSuccEmb)ᶜ.card = 0 :=
    Finset.sum_eq_zero fun B _ => by simp [hzero B]
  rw [hfirst, zero_add]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hnot : Fin.last n ∉ B.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun y _ => Fin.castSucc_ne_last y
  rw [compl_insert_last_map_castSucc, Finset.card_insert_of_notMem hnot, Finset.card_map,
    Finset.card_map, pow_succ', cond1, hm, div_one]
  ring

lemma kernelPoly_snoc_diag {n : ℕ} {p : Finset (Fin (n + 1)) → ℝ}
    (hm0 : 0 < marginalLast p) (hm1 : marginalLast p < 1) (t z : ℂ) :
    kernelPoly p (Fin.snoc (fun _ : Fin n => t) z) =
      z * Polynomial.aeval t (Polynomial.C (1 - marginalLast p) * diagKernelPoly (cond0 p)) +
      (z - 1) * Polynomial.aeval t (Polynomial.C (marginalLast p) * diagKernelPoly (cond1 p)) := by
  have h1m : 1 - marginalLast p ≠ 0 := by linarith
  unfold kernelPoly
  rw [sum_finset_succ_split]
  simp only [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul,
    mul_one, ← kernelPoly_diag]
  unfold kernelPoly
  simp only [Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun B _ => ?_
    have hnot : Fin.last n ∉ Bᶜ.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      exact fun y _ => Fin.castSucc_ne_last y
    rw [compl_map_castSucc, Finset.prod_map, Finset.prod_insert hnot, Finset.prod_map]
    simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc, Fin.snoc_last, cond0, Complex.ofReal_div]
    have h1mC : ((1 - marginalLast p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1m
    calc
      (p (B.map Fin.castSuccEmb) : ℂ) * (∏ _i ∈ B, (t - 1)) * (z * ∏ _i ∈ Bᶜ, t)
          = z * (((1 - marginalLast p : ℝ) : ℂ) *
              ((p (B.map Fin.castSuccEmb) : ℂ) / ((1 - marginalLast p : ℝ) : ℂ)) *
              (∏ _i ∈ B, (t - 1)) * (∏ _i ∈ Bᶜ, t)) := by
            rw [mul_div_cancel₀ _ h1mC]; ring
      _ = z * (((1 - marginalLast p : ℝ) : ℂ) *
            ((p (B.map Fin.castSuccEmb) : ℂ) / ((1 - marginalLast p : ℝ) : ℂ) *
              (∏ _i ∈ B, (t - 1)) * (∏ _i ∈ Bᶜ, t))) := by ring
  · refine Finset.sum_congr rfl fun B _ => ?_
    have hnot : Fin.last n ∉ B.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      exact fun y _ => Fin.castSucc_ne_last y
    rw [compl_insert_last_map_castSucc, Finset.prod_insert hnot, Finset.prod_map, Finset.prod_map]
    simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc, Fin.snoc_last, cond1, Complex.ofReal_div]
    have hmC : (marginalLast p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm0.ne'
    calc
      (p (insert (Fin.last n) (B.map Fin.castSuccEmb)) : ℂ) *
          ((z - 1) * ∏ _i ∈ B, (t - 1)) * (∏ _i ∈ Bᶜ, t)
          = (z - 1) * ((marginalLast p : ℂ) *
              ((p (insert (Fin.last n) (B.map Fin.castSuccEmb)) : ℂ) / (marginalLast p : ℂ)) *
              (∏ _i ∈ B, (t - 1)) * (∏ _i ∈ Bᶜ, t)) := by
            rw [mul_div_cancel₀ _ hmC]; ring
      _ = (z - 1) * ((marginalLast p : ℂ) *
            ((p (insert (Fin.last n) (B.map Fin.castSuccEmb)) : ℂ) / (marginalLast p : ℂ) *
              (∏ _i ∈ B, (t - 1)) * (∏ _i ∈ Bᶜ, t))) := by ring

end Alishahi2006SrMajorization
