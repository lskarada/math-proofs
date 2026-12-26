module

public import Alishahi2006SrMajorization.Arrowhead
public import Alishahi2006SrMajorization.Majorization
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Monoid

@[expose] public section

open scoped Matrix

namespace Alishahi2006SrMajorization

private lemma charpoly_eq_real {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) :
    M.charpoly = ∏ i : α, (Polynomial.X - Polynomial.C (hM.eigenvalues i)) := by
  simpa using hM.charpoly_eq

lemma isHermitian_add_smul_vecMulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (c : ℝ) (u : Fin n → ℝ) :
    (A + c • Matrix.vecMulVec u u).IsHermitian := by
  ext i j
  have hAt : A j i = A i j := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, hAt, mul_comm]

lemma isHermitian_sub_smul_vecMulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (c : ℝ) (u : Fin n → ℝ) :
    (A - c • Matrix.vecMulVec u u).IsHermitian := by
  ext i j
  have hAt : A j i = A i j := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, hAt, mul_comm]

private lemma fin_castAdd_one_ne_natAdd_zero {n : ℕ} (i : Fin n) :
    Fin.castAdd 1 i ≠ Fin.natAdd n 0 := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, add_zero] at this
  omega

/-! ### `k`-th Compound Matrix & Cauchy-Binet Formula -/

/-- The `k`-th compound matrix `C_k(A)` of an `N × N` real matrix `A`, indexed by
`k`-element subsets of `Fin N` using their canonical increasing enumeration. -/
noncomputable def compound {N : ℕ} (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix {I : Finset (Fin N) // I.card = k} {I : Finset (Fin N) // I.card = k} ℝ :=
  Matrix.of fun I J => (A.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det

lemma compound_transpose {N : ℕ} (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    compound k Aᵀ = (compound k A)ᵀ := by
  ext I J
  simp only [compound, Matrix.transpose_apply, Matrix.of_apply]
  rw [← Matrix.det_transpose]
  rfl

lemma compound_diagonal {N : ℕ} (k : ℕ) (r : Fin N → ℝ) :
    compound k (Matrix.diagonal r) =
      Matrix.diagonal (fun I : {I : Finset (Fin N) // I.card = k} => ∏ i ∈ I.1, r i) := by
  ext I J
  simp only [compound, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hIJ : I = J
  · subst hIJ
    simp only [↓reduceIte]
    have hsub : (Matrix.diagonal r).submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) =
        Matrix.diagonal (fun t : Fin k => r (I.1.orderEmbOfFin I.2 t)) := by
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : I.1.orderEmbOfFin I.2 a ≠ I.1.orderEmbOfFin I.2 b :=
          fun h => hab ((I.1.orderEmbOfFin I.2).injective h)
        simp [hab, hne]
    rw [hsub, Matrix.det_diagonal]
    have himg : Finset.univ.image (I.1.orderEmbOfFin I.2) = I.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hr := Finset.range_orderEmbOfFin I.1 I.2
      rw [← Finset.mem_coe, ← hr, Set.mem_range]
    conv_rhs => rw [← himg]
    rw [Finset.prod_image (fun a _ b _ h => (I.1.orderEmbOfFin I.2).injective h)]
  · simp only [hIJ, ↓reduceIte]
    have hnot_sub : ¬ I.1 ⊆ J.1 := by
      intro hsub
      apply hIJ
      apply Subtype.ext
      exact Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2])
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨x, hxI, hxJ⟩ := hnot_sub
    have hmem_range : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hxI
    obtain ⟨t, ht⟩ := hmem_range
    refine Matrix.det_eq_zero_of_row_eq_zero t fun c => ?_
    simp only [Matrix.submatrix_apply, ht]
    have hne : x ≠ J.1.orderEmbOfFin J.2 c := by
      intro heq
      exact hxJ (heq ▸ Finset.orderEmbOfFin_mem J.1 J.2 c)
    exact Matrix.diagonal_apply_ne r hne

lemma compound_one {N : ℕ} (k : ℕ) :
    compound k (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal (fun _ => 1) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [h1, compound_diagonal]
  ext I J
  simp [Matrix.one_apply, Matrix.diagonal_apply]

/-- Cauchy-Binet formula: `C_k(A * B) = C_k(A) * C_k(B)`. -/
theorem compound_mul {N : ℕ} (k : ℕ) (A B : Matrix (Fin N) (Fin N) ℝ) :
    compound k (A * B) = compound k A * compound k B := by
  classical
  ext I J
  simp only [compound, Matrix.of_apply, Matrix.mul_apply]
  let eI : Fin k ↪o Fin N := I.1.orderEmbOfFin I.2
  let eJ : Fin k ↪o Fin N := J.1.orderEmbOfFin J.2
  have hmat : (A * B).submatrix eI eJ =
      fun r : Fin k => ∑ t : Fin N, A (eI r) t • (fun c : Fin k => B t (eJ c)) := by
    ext r c
    simp [Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hdet_exp : ((A * B).submatrix eI eJ).det =
      ∑ f : Fin k → Fin N,
        (∏ r : Fin k, A (eI r) (f r)) *
          (Matrix.of fun r c : Fin k => B (f r) (eJ c)).det := by
    change Matrix.detRowAlternating ((A * B).submatrix eI eJ) = _
    rw [hmat]
    change Matrix.detRowAlternating.toMultilinearMap
        (fun r : Fin k => ∑ t : Fin N, A (eI r) t • (fun c : Fin k => B t (eJ c))) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ]
    rfl
  rw [hdet_exp]
  let injSet : Finset (Fin k → Fin N) := Finset.univ.filter Function.Injective
  have hzero_noninj : ∀ f : Fin k → Fin N, f ∉ injSet →
      (∏ r : Fin k, A (eI r) (f r)) *
        (Matrix.of fun r c : Fin k => B (f r) (eJ c)).det = 0 := by
    intro f hnot
    have hni : ¬ Function.Injective f := by simpa [injSet] using hnot
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨r₁, r₂, hfeq, hrne⟩ := hni
    have hdet0 : (Matrix.of fun r c : Fin k => B (f r) (eJ c)).det = 0 :=
      Matrix.det_zero_of_row_eq hrne (by ext c; simp [hfeq])
    rw [hdet0, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ injSet) (fun f _ hnot => hzero_noninj f hnot)]
  let φ : {K : Finset (Fin N) // K.card = k} × Equiv.Perm (Fin k) → (Fin k → Fin N) :=
    fun p => (p.1.1.orderEmbOfFin p.1.2) ∘ p.2
  have hφ_mem : ∀ p ∈ (Finset.univ : Finset ({K : Finset (Fin N) // K.card = k} × Equiv.Perm (Fin k))),
      φ p ∈ injSet := by
    intro p _
    simp only [injSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (p.1.1.orderEmbOfFin p.1.2).injective.comp p.2.injective
  have hφ_inj : ∀ p₁ ∈ Finset.univ, ∀ p₂ ∈ Finset.univ, φ p₁ = φ p₂ → p₁ = p₂ := by
    intro ⟨K₁, σ₁⟩ _ ⟨K₂, σ₂⟩ _ heq
    have hK_eq : K₁ = K₂ := by
      apply Subtype.ext
      have hrange : Set.range (φ (K₁, σ₁)) = Set.range (φ (K₂, σ₂)) := congrArg Set.range heq
      have hr : ∀ (K : {S : Finset (Fin N) // S.card = k}) (σ : Equiv.Perm (Fin k)),
          Set.range (φ (K, σ)) = (K.1 : Set (Fin N)) := by
        intro K σ
        rw [← Finset.range_orderEmbOfFin K.1 K.2]
        ext y
        simp only [Set.mem_range, φ, Function.comp_apply]
        exact ⟨fun ⟨r, h⟩ => ⟨σ r, h⟩, fun ⟨r, h⟩ => ⟨σ.symm r, by simpa using h⟩⟩
      rw [hr, hr, Finset.coe_inj] at hrange
      exact hrange
    subst hK_eq
    have hσ_eq : σ₁ = σ₂ := by
      ext r
      exact congrArg Fin.val ((K₁.1.orderEmbOfFin K₁.2).injective (congrFun heq r))
    subst hσ_eq
    rfl
  have hφ_surj : ∀ f ∈ injSet, ∃ p, ∃ (_ : p ∈ Finset.univ), φ p = f := by
    intro f hf
    have hfinj : Function.Injective f := by simpa [injSet] using hf
    let K_set : Finset (Fin N) := Finset.univ.image f
    have hK_card : K_set.card = k := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    let K : {S : Finset (Fin N) // S.card = k} := ⟨K_set, hK_card⟩
    let g1 : Fin k → K.1 := fun r => ⟨f r, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩
    have hg1_bij : Function.Bijective g1 := by
      refine ⟨fun a b h => hfinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hy
      exact ⟨r, Subtype.ext hr⟩
    let g2 : Fin k → K.1 := fun r => ⟨K.1.orderEmbOfFin K.2 r, Finset.orderEmbOfFin_mem K.1 K.2 r⟩
    have hg2_bij : Function.Bijective g2 := by
      refine ⟨fun a b h => (K.1.orderEmbOfFin K.2).injective (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩
      have hmem : y ∈ Set.range (K.1.orderEmbOfFin K.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      obtain ⟨r, hr⟩ := hmem
      exact ⟨r, Subtype.ext hr⟩
    let σ : Equiv.Perm (Fin k) :=
      (Equiv.ofBijective g1 hg1_bij).trans (Equiv.ofBijective g2 hg2_bij).symm
    refine ⟨(K, σ), Finset.mem_univ _, ?_⟩
    funext r
    have h2 : g2 (σ r) = g1 r := (Equiv.ofBijective g2 hg2_bij).apply_symm_apply (g1 r)
    exact congrArg Subtype.val h2
  have hbij := Finset.sum_bij (s := Finset.univ) (t := injSet)
    (f := fun p : {K : Finset (Fin N) // K.card = k} × Equiv.Perm (Fin k) =>
      (∏ r : Fin k, A (eI r) (φ p r)) *
        (Matrix.of fun r c : Fin k => B (φ p r) (eJ c)).det)
    (g := fun f : Fin k → Fin N =>
      (∏ r : Fin k, A (eI r) (f r)) *
        (Matrix.of fun r c : Fin k => B (f r) (eJ c)).det)
    (i := fun p _ => φ p) hφ_mem hφ_inj hφ_surj (fun _ _ => rfl)
  rw [← hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hBdet : ∀ σ : Equiv.Perm (Fin k),
      (Matrix.of fun r c : Fin k => B (K.1.orderEmbOfFin K.2 (σ r)) (eJ c)).det =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (B.submatrix (K.1.orderEmbOfFin K.2) eJ).det := by
    intro σ
    have hsub : (Matrix.of fun r c : Fin k => B (K.1.orderEmbOfFin K.2 (σ r)) (eJ c)) =
        (B.submatrix (K.1.orderEmbOfFin K.2) eJ).submatrix σ id := by
      ext r c; rfl
    rw [hsub, Matrix.det_permute]
  simp_rw [φ, Function.comp_apply, hBdet]
  have hpull :
      ∑ σ : Equiv.Perm (Fin k),
        (∏ r : Fin k, A (eI r) (K.1.orderEmbOfFin K.2 (σ r))) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * (B.submatrix (K.1.orderEmbOfFin K.2) eJ).det) =
      (∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ r : Fin k, A (eI r) (K.1.orderEmbOfFin K.2 (σ r))) *
        (B.submatrix (K.1.orderEmbOfFin K.2) eJ).det := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hpull]
  congr 1
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- Characteristic polynomial of `c • C_k(A)` when `A = U * diagonal r * Uᵀ` with `U` orthogonal. -/
lemma charpoly_smul_compound_of_diag {N : ℕ} (k : ℕ) (c : ℝ)
    {A U : Matrix (Fin N) (Fin N) ℝ} {r : Fin N → ℝ}
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hA : A = U * Matrix.diagonal r * Uᵀ) :
    (c • compound k A).IsHermitian ∧
    (c • compound k A).charpoly =
      ∏ I : {I : Finset (Fin N) // I.card = k},
        (Polynomial.X - Polynomial.C (c * ∏ i ∈ I.1, r i)) := by
  let Q := compound k U
  have hQ1 : Q * Qᵀ = 1 := by
    dsimp [Q]; rw [← compound_transpose, ← compound_mul, hU1, compound_one]
  have hQ2 : Qᵀ * Q = 1 := by
    dsimp [Q]; rw [← compound_transpose, ← compound_mul, hU2, compound_one]
  have hC : c • compound k A =
      Q * Matrix.diagonal (fun I : {I : Finset (Fin N) // I.card = k} => c * ∏ i ∈ I.1, r i) * Qᵀ := by
    have hcomp : compound k A =
        Q * Matrix.diagonal (fun I : {I : Finset (Fin N) // I.card = k} => ∏ i ∈ I.1, r i) * Qᵀ := by
      rw [hA, compound_mul, compound_mul, compound_diagonal, compound_transpose]
    rw [hcomp, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext I J
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hC]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · calc
      (c • compound k A).charpoly
          = (Q * (Matrix.diagonal (fun I : {I : Finset (Fin N) // I.card = k} => c * ∏ i ∈ I.1, r i) * Qᵀ)).charpoly := by
              rw [hC, Matrix.mul_assoc]
      _ = ((Matrix.diagonal (fun I : {I : Finset (Fin N) // I.card = k} => c * ∏ i ∈ I.1, r i) * Qᵀ) * Q).charpoly :=
            Matrix.charpoly_mul_comm _ _
      _ = (Matrix.diagonal (fun I : {I : Finset (Fin N) // I.card = k} => c * ∏ i ∈ I.1, r i)).charpoly := by
            rw [Matrix.mul_assoc, hQ2, Matrix.mul_one]
      _ = ∏ I : {I : Finset (Fin N) // I.card = k},
            (Polynomial.X - Polynomial.C (c * ∏ i ∈ I.1, r i)) := Matrix.charpoly_diagonal _

/-! ### Level Splitting Equivalence & Order-Embedding Identifications -/

/-- Equivalence splitting `k`-element subsets of `Fin (n + 1)` into those excluding `Fin.last n`
and those containing `Fin.last n`. -/
def splitLevelEquiv (n k : ℕ) :
    {A : Finset (Fin (n + 1)) // A.card = k} ≃
      {B : Finset (Fin n) // B.card = k} ⊕ {B : Finset (Fin n) // B.card + 1 = k} where
  toFun A :=
    if h : Fin.last n ∈ A.1 then
      Sum.inr ⟨Finset.univ.filter fun y : Fin n => y.castSucc ∈ A.1, by
        have hrec : A.1 = insert (Fin.last n)
            ((Finset.univ.filter fun y : Fin n => y.castSucc ∈ A.1).map Fin.castSuccEmb) := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.castSuccEmb_apply]
          constructor
          · intro hx
            exact Fin.lastCases (fun _ => Or.inl rfl) (fun y hy => Or.inr ⟨y, hy, rfl⟩) x hx
          · rintro (rfl | ⟨y, hy, rfl⟩)
            · exact h
            · exact hy
        have hnot : Fin.last n ∉
            (Finset.univ.filter fun y : Fin n => y.castSucc ∈ A.1).map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          exact fun y _ => Fin.castSucc_ne_last y
        have hc := congrArg Finset.card hrec
        rw [A.2, Finset.card_insert_of_notMem hnot, Finset.card_map] at hc
        exact hc.symm⟩
    else
      Sum.inl ⟨Finset.univ.filter fun y : Fin n => y.castSucc ∈ A.1, by
        have hrec : A.1 =
            (Finset.univ.filter fun y : Fin n => y.castSucc ∈ A.1).map Fin.castSuccEmb := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.castSuccEmb_apply]
          constructor
          · intro hx
            exact Fin.lastCases (fun hlast => (h hlast).elim) (fun y hy => ⟨y, hy, rfl⟩) x hx
          · rintro ⟨y, hy, rfl⟩; exact hy
        have hc := congrArg Finset.card hrec
        rw [A.2, Finset.card_map] at hc
        exact hc.symm⟩
  invFun := Sum.elim
    (fun B => ⟨B.1.map Fin.castSuccEmb, by rw [Finset.card_map, B.2]⟩)
    (fun B => ⟨insert (Fin.last n) (B.1.map Fin.castSuccEmb), by
      have hnot : Fin.last n ∉ B.1.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        exact fun y _ => Fin.castSucc_ne_last y
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, B.2]⟩)
  left_inv A := by
    apply Subtype.ext
    by_cases h : Fin.last n ∈ A.1
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      ext x
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castSuccEmb_apply]
      constructor
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact h
        · exact hy
      · intro hx
        exact Fin.lastCases (fun _ => Or.inl rfl) (fun y hy => Or.inr ⟨y, hy, rfl⟩) x hx
    · simp only [h, ↓reduceDIte, Sum.elim_inl]
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        exact Fin.lastCases (fun hlast => (h hlast).elim) (fun y hy => ⟨y, hy, rfl⟩) x hx
  right_inv x := by
    rcases x with B | B
    · have hnot : Fin.last n ∉ B.1.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        exact fun y _ => Fin.castSucc_ne_last y
      simp only [Sum.elim_inl, hnot, ↓reduceDIte, Sum.inl.injEq]
      apply Subtype.ext
      ext y; simp
    · have hmem : Fin.last n ∈ insert (Fin.last n) (B.1.map Fin.castSuccEmb) :=
        Finset.mem_insert_self _ _
      simp only [Sum.elim_inr, hmem, ↓reduceDIte, Sum.inr.injEq]
      apply Subtype.ext
      ext y; simp [Fin.castSucc_ne_last]

private lemma orderEmbOfFin_map_castSucc {n k : ℕ} (B : Finset (Fin n)) (hB : B.card = k)
    (hmap : (B.map Fin.castSuccEmb).card = k) :
    ⇑((B.map Fin.castSuccEmb).orderEmbOfFin hmap) = Fin.castSucc ∘ (B.orderEmbOfFin hB) := by
  symm
  refine Finset.orderEmbOfFin_unique hmap (fun r => ?_) ?_
  · exact Finset.mem_map.mpr ⟨B.orderEmbOfFin hB r, Finset.orderEmbOfFin_mem B hB r, rfl⟩
  · exact Fin.strictMono_castSucc.comp (B.orderEmbOfFin hB).strictMono

private lemma orderEmbOfFin_insert_last {n k' : ℕ} (B : Finset (Fin n)) (hB : B.card = k')
    (hins : (insert (Fin.last n) (B.map Fin.castSuccEmb)).card = k' + 1) :
    ⇑((insert (Fin.last n) (B.map Fin.castSuccEmb)).orderEmbOfFin hins) =
      Fin.snoc (Fin.castSucc ∘ (B.orderEmbOfFin hB)) (Fin.last n) := by
  symm
  refine Finset.orderEmbOfFin_unique hins (fun r => ?_) ?_
  · refine Fin.lastCases ?_ (fun i => ?_) r
    · simp
    · simp only [Fin.snoc_castSucc, Function.comp_apply, Finset.mem_insert, Finset.mem_map,
        Fin.castSuccEmb_apply]
      exact Or.inr ⟨B.orderEmbOfFin hB i, Finset.orderEmbOfFin_mem B hB i, rfl⟩
  · intro a b hab
    revert hab
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
    · intro h; exact (lt_irrefl _ h).elim
    · intro h; exfalso; exact not_lt_of_ge (Fin.le_last b'.castSucc) h
    · intro _
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply]
      exact Fin.castSucc_lt_last _
    · intro h
      simp only [Fin.snoc_castSucc, Function.comp_apply]
      have hlt : a' < b' := Fin.castSucc_lt_castSucc_iff.mp h
      exact Fin.strictMono_castSucc ((B.orderEmbOfFin hB).strictMono hlt)

private lemma compound_block_inr_det {n k' : ℕ}
    (L₁₁ : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) {d : ℝ} (hd : d ≠ 0)
    (B' B : {B : Finset (Fin n) // B.card = k'})
    (hB' : (insert (Fin.last n) (B'.1.map Fin.castSuccEmb)).card = k' + 1)
    (hB : (insert (Fin.last n) (B.1.map Fin.castSuccEmb)).card = k' + 1) :
    ((blockMatrix L₁₁ v d).submatrix
      ((insert (Fin.last n) (B'.1.map Fin.castSuccEmb)).orderEmbOfFin hB')
      ((insert (Fin.last n) (B.1.map Fin.castSuccEmb)).orderEmbOfFin hB)).det =
    d * ((L₁₁ - d⁻¹ • Matrix.vecMulVec v v).submatrix
      (B'.1.orderEmbOfFin B'.2) (B.1.orderEmbOfFin B.2)).det := by
  let eB' := B'.1.orderEmbOfFin B'.2
  let eB := B.1.orderEmbOfFin B.2
  have heq_sub :
      (blockMatrix L₁₁ v d).submatrix
        ((insert (Fin.last n) (B'.1.map Fin.castSuccEmb)).orderEmbOfFin hB')
        ((insert (Fin.last n) (B.1.map Fin.castSuccEmb)).orderEmbOfFin hB) =
      (Matrix.fromBlocks (L₁₁.submatrix eB' eB)
        (Matrix.of fun r (_ : Fin 1) => v (eB' r))
        (Matrix.of fun (_ : Fin 1) c => v (eB c))
        (Matrix.of fun (_ _ : Fin 1) => d)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext r c
    simp only [Matrix.submatrix_apply]
    rw [orderEmbOfFin_insert_last B'.1 B'.2 hB', orderEmbOfFin_insert_last B.1 B.2 hB]
    refine Fin.lastCases ?_ (fun r' => ?_) r <;> refine Fin.lastCases ?_ (fun c' => ?_) c
    · simp
    · simp [eB]
    · simp [eB']
    · simp [eB', eB]
  rw [heq_sub, Matrix.det_submatrix_equiv_self]
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => d
  let Dinv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => d⁻¹
  have hDDinv : D * Dinv = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [D, Dinv, Matrix.mul_apply, mul_inv_cancel₀ hd]
  have hDinvD : Dinv * D = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [D, Dinv, Matrix.mul_apply, inv_mul_cancel₀ hd]
  let _ : Invertible D := ⟨Dinv, hDinvD, hDDinv⟩
  change (Matrix.fromBlocks (L₁₁.submatrix eB' eB)
    (Matrix.of fun r (_ : Fin 1) => v (eB' r))
    (Matrix.of fun (_ : Fin 1) c => v (eB c)) D).det = _
  rw [Matrix.det_fromBlocks₂₂]
  have hDdet : D.det = d := by simp [D]
  rw [hDdet]
  congr 2
  ext r c
  have hinv00 : (⅟D) 0 0 = d⁻¹ := rfl
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, hinv00]
  ring

/-! ### Lemma 3 (Strict Case): `0 ≤ K < I` with `0 < m < 1` -/

private lemma prod_div_one_sub_eq_prodBern {N : ℕ} {r : Fin N → ℝ}
    (hr : ∀ i, 1 - r i ≠ 0) (A : Finset (Fin N)) :
    (∏ i : Fin N, (1 - r i)) * (∏ i ∈ A, (r i / (1 - r i))) = prodBern r A := by
  unfold prodBern
  have hsplit : ∏ i : Fin N, (1 - r i) = (∏ i ∈ A, (1 - r i)) * (∏ i ∈ Aᶜ, (1 - r i)) := by
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  have hcancel : (∏ i ∈ A, (1 - r i)) * (∏ i ∈ A, (r i / (1 - r i))) = ∏ i ∈ A, r i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => mul_div_cancel₀ (r i) (hr i)
  calc
    (∏ i : Fin N, (1 - r i)) * (∏ i ∈ A, (r i / (1 - r i)))
        = ((∏ i ∈ A, (1 - r i)) * (∏ i ∈ A, (r i / (1 - r i)))) * (∏ i ∈ Aᶜ, (1 - r i)) := by
            rw [hsplit]; ring
    _ = (∏ i ∈ A, r i) * (∏ i ∈ Aᶜ, (1 - r i)) := by rw [hcancel]

private lemma inv_from_orthog_diag {N : ℕ} {M U : Matrix (Fin N) (Fin N) ℝ} {r : Fin N → ℝ}
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hM : M = U * Matrix.diagonal r * Uᵀ)
    {B : Matrix (Fin N) (Fin N) ℝ} (hinv : (1 - M) * (1 + B) = 1) :
    (∀ i, 1 - r i ≠ 0) ∧
    (1 - M).det = ∏ i : Fin N, (1 - r i) ∧
    B = U * Matrix.diagonal (fun i => r i / (1 - r i)) * Uᵀ := by
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
  have h1mM : 1 - M = U * Matrix.diagonal (fun i => 1 - r i) * Uᵀ := by
    rw [h1, hM, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  have hdet : (1 - M).det = ∏ i : Fin N, (1 - r i) := by
    have hdetU : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU1, Matrix.det_one]
    rw [h1mM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc
      U.det * (∏ i : Fin N, (1 - r i)) * Uᵀ.det = (U.det * Uᵀ.det) * ∏ i : Fin N, (1 - r i) := by ring
      _ = ∏ i : Fin N, (1 - r i) := by rw [hdetU, one_mul]
  have hdet_ne : (1 - M).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hinv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hr_ne : ∀ i, 1 - r i ≠ 0 := by
    intro i hi
    apply hdet_ne
    rw [hdet]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  let invM := U * Matrix.diagonal (fun i => (1 - r i)⁻¹) * Uᵀ
  have hinv_left : invM * (1 - M) = 1 := by
    calc
      invM * (1 - M)
          = U * Matrix.diagonal (fun i => (1 - r i)⁻¹) * (Uᵀ * U) *
              Matrix.diagonal (fun i => 1 - r i) * Uᵀ := by
              simp [invM, h1mM, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (1 - r i)⁻¹) * Matrix.diagonal (fun i => 1 - r i)) * Uᵀ := by
              rw [hU2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hdiag1 : Matrix.diagonal (fun i => (1 - r i)⁻¹ * (1 - r i)) = 1 := by
                ext i j
                simp only [Matrix.diagonal_apply, Matrix.one_apply, inv_mul_cancel₀ (hr_ne i)]
              rw [hdiag1]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  have h1pB : 1 + B = invM := by
    calc
      1 + B = 1 * (1 + B) := (Matrix.one_mul _).symm
      _ = (invM * (1 - M)) * (1 + B) := by rw [hinv_left]
      _ = invM * ((1 - M) * (1 + B)) := Matrix.mul_assoc _ _ _
      _ = invM := by rw [hinv, Matrix.mul_one]
  refine ⟨hr_ne, hdet, ?_⟩
  have hB : B = invM - 1 := by
    rw [← h1pB, add_sub_cancel_left]
  rw [hB]
  dsimp [invM]
  rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    field_simp [hr_ne i]
    ring
  · simp

/-- Strict case of Lemma 3 (`0 ≤ K < I`, `0 < m < 1`): for every `k : ℕ`,
`q_λ^(k) ≻ ((1 - m) q_α^(k)) ⊕ (m q_β^(k-1))`. -/
theorem compound_block_majorization_strict {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (u : Fin n → ℝ)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hK_bounds : ∀ i, 0 ≤ (blockMatrix_isHermitian hA u m).eigenvalues i ∧
      (blockMatrix_isHermitian hA u m).eigenvalues i < 1) (k : ℕ) :
    have hK := blockMatrix_isHermitian hA u m
    have hK0 : (A + (1 - m)⁻¹ • Matrix.vecMulVec u u).IsHermitian :=
      isHermitian_add_smul_vecMulVec hA (1 - m)⁻¹ u
    have hK1 : (A - m⁻¹ • Matrix.vecMulVec u u).IsHermitian :=
      isHermitian_sub_smul_vecMulVec hA m⁻¹ u
    Majorizes
      (fun I : {I : Finset (Fin (n + 1)) // I.card = k} => prodBern hK.eigenvalues I.1)
      (Sum.elim
        (fun B : {B : Finset (Fin n) // B.card = k} => (1 - m) * prodBern hK0.eigenvalues B.1)
        (fun B : {B : Finset (Fin n) // B.card + 1 = k} => m * prodBern hK1.eigenvalues B.1) ∘
        splitLevelEquiv n k) := by
  let K := blockMatrix A u m
  have hK : K.IsHermitian := blockMatrix_isHermitian hA u m
  let K0 := A + (1 - m)⁻¹ • Matrix.vecMulVec u u
  have hK0 : K0.IsHermitian := isHermitian_add_smul_vecMulVec hA (1 - m)⁻¹ u
  let K1 := A - m⁻¹ • Matrix.vecMulVec u u
  have hK1 : K1.IsHermitian := isHermitian_sub_smul_vecMulVec hA m⁻¹ u
  -- Step 1: Spectral diagonalization of `K` and definition of `L = K (1 - K)⁻¹ ≥ 0`.
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (hK.eigenvectorUnitary : Matrix _ _ ℝ)
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hK.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hK.eigenvectorUnitary
  have hKspec : K = U * Matrix.diagonal hK.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hK.spectral_theorem
  have h1U : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
  let r : Fin (n + 1) → ℝ := fun i => hK.eigenvalues i / (1 - hK.eigenvalues i)
  have h1m_pos : ∀ i, 0 < 1 - hK.eigenvalues i := fun i => by linarith [(hK_bounds i).2]
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i => div_nonneg (hK_bounds i).1 (h1m_pos i).le
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := U * Matrix.diagonal r * Uᵀ
  have h1mK_spec : 1 - K = U * Matrix.diagonal (fun i => 1 - hK.eigenvalues i) * Uᵀ := by
    conv_lhs => rw [h1U, hKspec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> ring
  have h1pL_spec : 1 + L = U * Matrix.diagonal (fun i => (1 - hK.eigenvalues i)⁻¹) * Uᵀ := by
    dsimp [L]
    conv_lhs => rw [h1U]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, r]
    split_ifs with hij
    · subst hij; field_simp [(h1m_pos i).ne']; ring
    · simp
  have h1mK_mul_1pL : (1 - K) * (1 + L) = 1 := by
    calc
      (1 - K) * (1 + L)
          = U * Matrix.diagonal (fun i => 1 - hK.eigenvalues i) * (Uᵀ * U) *
              Matrix.diagonal (fun i => (1 - hK.eigenvalues i)⁻¹) * Uᵀ := by
              rw [h1mK_spec, h1pL_spec]; simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => 1 - hK.eigenvalues i) *
              Matrix.diagonal (fun i => (1 - hK.eigenvalues i)⁻¹)) * Uᵀ := by
              rw [hU2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hdiag1 : Matrix.diagonal (fun i => (1 - hK.eigenvalues i) * (1 - hK.eigenvalues i)⁻¹) = 1 := by
                ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (h1m_pos i).ne']
              rw [hdiag1]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  have h1pL_mul_1mK : (1 + L) * (1 - K) = 1 := by
    calc
      (1 + L) * (1 - K)
          = U * Matrix.diagonal (fun i => (1 - hK.eigenvalues i)⁻¹) * (Uᵀ * U) *
              Matrix.diagonal (fun i => 1 - hK.eigenvalues i) * Uᵀ := by
              rw [h1mK_spec, h1pL_spec]; simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (1 - hK.eigenvalues i)⁻¹) *
              Matrix.diagonal (fun i => 1 - hK.eigenvalues i)) * Uᵀ := by
              rw [hU2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hdiag1 : Matrix.diagonal (fun i => (1 - hK.eigenvalues i)⁻¹ * (1 - hK.eigenvalues i)) = 1 := by
                ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, inv_mul_cancel₀ (h1m_pos i).ne']
              rw [hdiag1]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  have hK_mul_1pL : K * (1 + L) = L := by
    have := h1mK_mul_1pL
    rw [sub_mul, Matrix.one_mul] at this
    calc
      K * (1 + L) = (1 + L) - ((1 + L) - K * (1 + L)) := by abel
      _ = (1 + L) - 1 := by rw [this]
      _ = L := by abel
  have hdet_1mK : (1 - K).det = ∏ i : Fin (n + 1), (1 - hK.eigenvalues i) := by
    have hdetU : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU1, Matrix.det_one]
    rw [h1mK_spec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc
      U.det * (∏ i, (1 - hK.eigenvalues i)) * Uᵀ.det
          = (U.det * Uᵀ.det) * ∏ i, (1 - hK.eigenvalues i) := by ring
      _ = ∏ i, (1 - hK.eigenvalues i) := by rw [hdetU, one_mul]
  -- Step 2: Block decomposition of `L = blockMatrix L₁₁ v d` and positivity `d > 0`.
  have hL_sym : Lᵀ = L := by
    dsimp [L]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  let L₁₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => L i.castSucc j.castSucc
  let v : Fin n → ℝ := fun i => L i.castSucc (Fin.last n)
  let d : ℝ := L (Fin.last n) (Fin.last n)
  have hL_block : L = blockMatrix L₁₁ v d := by
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [d]
    · simp only [blockMatrix_last_castSucc, v]
      exact (congrFun (congrFun hL_sym (Fin.last n)) j'.castSucc).symm
    · simp [v]
    · simp [L₁₁]
  have hL_quad_nonneg : ∀ x : Fin (n + 1) → ℝ, 0 ≤ dotProduct x (L *ᵥ x) := by
    intro x
    have hrew : dotProduct x (L *ᵥ x) = ∑ i : Fin (n + 1), r i * ((Uᵀ *ᵥ x) i) ^ 2 := by
      have h1 : L *ᵥ x = U *ᵥ (Matrix.diagonal r *ᵥ (Uᵀ *ᵥ x)) := by
        dsimp [L]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hr_nonneg i) (sq_nonneg _)
  have hd_pos : 0 < d := by
    have hd_nonneg : 0 ≤ d := by
      have h := hL_quad_nonneg (Pi.single (Fin.last n) 1)
      simpa [d, dotProduct, Matrix.mulVec, Pi.single_apply] using h
    by_contra hd_not
    have hd0 : d = 0 := le_antisymm (not_lt.mp hd_not) hd_nonneg
    have hv0 : ∀ j : Fin n, v j = 0 := by
      intro j
      by_contra hvj
      let t : ℝ := -(L₁₁ j j + 1) / (2 * v j)
      let x : Fin (n + 1) → ℝ := Pi.single j.castSucc 1 + t • Pi.single (Fin.last n) 1
      have hq := hL_quad_nonneg x
      have hcalc : dotProduct x (L *ᵥ x) = L₁₁ j j + 2 * t * v j := by
        simp only [x, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have h11 : dotProduct (Pi.single j.castSucc (1 : ℝ)) (L *ᵥ Pi.single j.castSucc 1) = L₁₁ j j := by
          simp [L₁₁, dotProduct, Matrix.mulVec, Pi.single_apply]
        have h12 : dotProduct (Pi.single j.castSucc (1 : ℝ)) (L *ᵥ Pi.single (Fin.last n) 1) = v j := by
          simp [v, dotProduct, Matrix.mulVec, Pi.single_apply]
        have h21 : dotProduct (Pi.single (Fin.last n) (1 : ℝ)) (L *ᵥ Pi.single j.castSucc 1) = v j := by
          have : L (Fin.last n) j.castSucc = v j := by rw [hL_block]; simp
          simp [dotProduct, Matrix.mulVec, Pi.single_apply, this]
        have h22 : dotProduct (Pi.single (Fin.last n) (1 : ℝ)) (L *ᵥ Pi.single (Fin.last n) 1) = 0 := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply, show L (Fin.last n) (Fin.last n) = 0 from hd0]
        rw [h11, h12, h21, h22]
        ring
      rw [hcalc] at hq
      have hval : L₁₁ j j + 2 * t * v j = -1 := by
        dsimp [t]; field_simp [hvj]; ring
      linarith
    have hlast := congrFun (congrFun h1pL_mul_1mK (Fin.last n)) (Fin.last n)
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      ↓reduceIte, Fin.sum_univ_castSucc] at hlast
    have hsum0 : ∑ i : Fin n, ((if Fin.last n = i.castSucc then (1 : ℝ) else 0) + L (Fin.last n) i.castSucc) *
        ((if i.castSucc = Fin.last n then (1 : ℝ) else 0) - K i.castSucc (Fin.last n)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hLi : L (Fin.last n) i.castSucc = 0 := by rw [hL_block]; simp [hv0 i]
      simp [(Fin.castSucc_ne_last i).symm, hLi]
    rw [hsum0, zero_add, show L (Fin.last n) (Fin.last n) = 0 from hd0,
      show K (Fin.last n) (Fin.last n) = m by simp [K]] at hlast
    linarith
  -- Step 3: Block identities for `L₁₁` and Schur complement `S = L₁₁ - d⁻¹ v vᵀ`.
  have hre_1mK : (1 - K).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (1 - A) (Matrix.of fun i (_ : Fin 1) => -u i)
        (Matrix.of fun (_ : Fin 1) j => -u j) (Matrix.of fun _ _ => 1 - m) := by
    ext (i | i) (j | j)
    · simp [K, blockMatrix, Matrix.one_apply]
    · fin_cases j; simp [K, blockMatrix, fin_castAdd_one_ne_natAdd_zero i]
    · fin_cases i; simp [K, blockMatrix, (fin_castAdd_one_ne_natAdd_zero j).symm]
    · fin_cases i; fin_cases j; simp [K, blockMatrix]
  have hre_1pL : (1 + L).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (1 + L₁₁) (Matrix.of fun i (_ : Fin 1) => v i)
        (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => 1 + d) := by
    ext (i | i) (j | j)
    · simp [hL_block, blockMatrix, Matrix.one_apply]
    · fin_cases j; simp [hL_block, blockMatrix, fin_castAdd_one_ne_natAdd_zero i]
    · fin_cases i; simp [hL_block, blockMatrix, (fin_castAdd_one_ne_natAdd_zero j).symm]
    · fin_cases i; fin_cases j; simp [hL_block, blockMatrix]
  have h1mK_1pL_blocks :
      Matrix.fromBlocks (1 - A) (Matrix.of fun i (_ : Fin 1) => -u i)
        (Matrix.of fun (_ : Fin 1) j => -u j) (Matrix.of fun _ _ => 1 - m) *
      Matrix.fromBlocks (1 + L₁₁) (Matrix.of fun i (_ : Fin 1) => v i)
        (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => 1 + d) = 1 := by
    rw [← hre_1mK, ← hre_1pL,
      Matrix.submatrix_mul_equiv (1 - K) (1 + L) finSumFinEquiv finSumFinEquiv finSumFinEquiv,
      h1mK_mul_1pL]
    ext x y; simp [Matrix.one_apply]
  have hK0_inv : (1 - K0) * (1 + L₁₁) = 1 := by
    rw [Matrix.fromBlocks_multiply] at h1mK_1pL_blocks
    have h11 : (1 - A) * (1 + L₁₁) +
        (Matrix.of fun i (_ : Fin 1) => -u i) * (Matrix.of fun (_ : Fin 1) j => v j) = 1 := by
      ext i j
      simpa [Matrix.one_apply] using
        congrFun (congrFun h1mK_1pL_blocks (Sum.inl i)) (Sum.inl j)
    have h21 : (Matrix.of fun (_ : Fin 1) j => -u j) * (1 + L₁₁) +
        (Matrix.of fun _ _ => 1 - m) * (Matrix.of fun (_ : Fin 1) j => v j) = 0 := by
      ext i j
      simpa [Matrix.one_apply] using
        congrFun (congrFun h1mK_1pL_blocks (Sum.inr i)) (Sum.inl j)
    have hv_eq : ∀ j : Fin n, v j = (1 - m)⁻¹ * ∑ l : Fin n, u l * (1 + L₁₁) l j := by
      intro j
      have h0j := congrFun (congrFun h21 0) j
      rw [Matrix.add_apply] at h0j
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, neg_mul,
        Finset.sum_neg_distrib] at h0j
      have h1m_ne : 1 - m ≠ 0 := by linarith
      have : (1 - m) * v j = ∑ l : Fin n, u l * (1 + L₁₁) l j := by linarith
      rw [← this, inv_mul_cancel_left₀ h1m_ne]
    ext i j
    have hij := congrFun (congrFun h11 i) j
    rw [Matrix.add_apply] at hij
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton] at hij
    rw [Matrix.mul_apply]
    have hterm : ∀ l : Fin n, (1 - K0) i l * (1 + L₁₁) l j =
        (1 - A) i l * (1 + L₁₁) l j - u i * ((1 - m)⁻¹ * (u l * (1 + L₁₁) l j)) := by
      intro l
      simp only [K0, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hv_eq j]
    linarith
  have hdet_1mK_K0 : (1 - K).det = (1 - m) * (1 - K0).det := by
    have hre1 : (1 - K).det =
        (Matrix.fromBlocks (1 - A) (Matrix.of fun i (_ : Fin 1) => -u i)
          (Matrix.of fun (_ : Fin 1) j => -u j) (Matrix.of fun _ _ => 1 - m)).det := by
      rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hre_1mK]
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1 - m
    let Dinv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => (1 - m)⁻¹
    have h1m_ne : 1 - m ≠ 0 := by linarith
    have hDDinv : D * Dinv = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [D, Dinv, Matrix.mul_apply, mul_inv_cancel₀ h1m_ne]
    have hDinvD : Dinv * D = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [D, Dinv, Matrix.mul_apply, inv_mul_cancel₀ h1m_ne]
    let _ : Invertible D := ⟨Dinv, hDinvD, hDDinv⟩
    rw [hre1]
    change (Matrix.fromBlocks (1 - A) (Matrix.of fun i (_ : Fin 1) => -u i)
      (Matrix.of fun (_ : Fin 1) j => -u j) D).det = _
    rw [Matrix.det_fromBlocks₂₂]
    have hDdet : D.det = 1 - m := by simp [D]
    rw [hDdet]
    congr 2
    ext i j
    have hinv00 : (⅟D) 0 0 = (1 - m)⁻¹ := rfl
    simp only [K0, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hinv00]
    ring
  let S : Matrix (Fin n) (Fin n) ℝ := L₁₁ - d⁻¹ • Matrix.vecMulVec v v
  have hK1_inv : (1 - K1) * (1 + S) = 1 := by
    have hK_1pL_blocks :
        Matrix.fromBlocks A (Matrix.of fun i (_ : Fin 1) => u i)
          (Matrix.of fun (_ : Fin 1) j => u j) (Matrix.of fun _ _ => m) *
        Matrix.fromBlocks (1 + L₁₁) (Matrix.of fun i (_ : Fin 1) => v i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => 1 + d) =
        Matrix.fromBlocks L₁₁ (Matrix.of fun i (_ : Fin 1) => v i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => d) := by
      have hreK : K.submatrix finSumFinEquiv finSumFinEquiv =
          Matrix.fromBlocks A (Matrix.of fun i (_ : Fin 1) => u i)
            (Matrix.of fun (_ : Fin 1) j => u j) (Matrix.of fun _ _ => m) := by
        ext (i | i) (j | j) <;> simp [K, blockMatrix]
      have hreL : L.submatrix finSumFinEquiv finSumFinEquiv =
          Matrix.fromBlocks L₁₁ (Matrix.of fun i (_ : Fin 1) => v i)
            (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => d) := by
        ext (i | i) (j | j) <;> simp [hL_block, blockMatrix]
      rw [← hreK, ← hre_1pL, ← hreL,
        Matrix.submatrix_mul_equiv K (1 + L) finSumFinEquiv finSumFinEquiv finSumFinEquiv,
        hK_mul_1pL]
    let E_L : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks 1 (Matrix.of fun i (_ : Fin 1) => -(m⁻¹ * u i)) 0 1
    let E_R : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks 1 0 (Matrix.of fun (_ : Fin 1) j => -(d⁻¹ * v j)) 1
    have hconj := congrArg (fun M => E_L * M * E_R) hK_1pL_blocks
    have hleft_eq : (E_L * Matrix.fromBlocks A (Matrix.of fun i (_ : Fin 1) => u i)
        (Matrix.of fun (_ : Fin 1) j => u j) (Matrix.of fun _ _ => m)) =
        Matrix.fromBlocks K1 0 (Matrix.of fun (_ : Fin 1) j => u j) (Matrix.of fun _ _ => m) := by
      dsimp [E_L]
      rw [Matrix.fromBlocks_multiply]
      congr 1
      · ext i j
        simp only [K1, Matrix.add_apply, Matrix.one_mul, Matrix.mul_apply, Matrix.of_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        ring
      · ext i j; fin_cases j
        simp only [Matrix.add_apply, Matrix.one_mul, Matrix.mul_apply, Matrix.of_apply,
          Matrix.zero_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        field_simp [hm0.ne']; ring
      · simp
      · simp
    have hmid_eq : (Matrix.fromBlocks (1 + L₁₁) (Matrix.of fun i (_ : Fin 1) => v i)
        (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => 1 + d)) * E_R =
        Matrix.fromBlocks (1 + S) (Matrix.of fun i (_ : Fin 1) => v i)
          (Matrix.of fun (_ : Fin 1) j => -(d⁻¹ * v j)) (Matrix.of fun _ _ => 1 + d) := by
      dsimp [E_R]
      rw [Matrix.fromBlocks_multiply]
      congr 1
      · ext i j
        simp only [S, Matrix.add_apply, Matrix.mul_one, Matrix.mul_apply, Matrix.of_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        ring
      · simp
      · ext i j; fin_cases i
        simp only [Matrix.add_apply, Matrix.mul_one, Matrix.mul_apply, Matrix.of_apply,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        field_simp [hd_pos.ne']; ring
      · simp
    have hrhs_eq : E_L * Matrix.fromBlocks L₁₁ (Matrix.of fun i (_ : Fin 1) => v i)
        (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => d) * E_R =
        Matrix.fromBlocks S (Matrix.of fun i (_ : Fin 1) => v i - m⁻¹ * u i * d) 0
          (Matrix.of fun _ _ => d) := by
      dsimp [E_L, E_R]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      congr 1
      · ext i j
        simp only [S, Matrix.add_apply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_apply,
          Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
          smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        field_simp [hd_pos.ne', hm0.ne']
        ring
      · ext i j; fin_cases j
        simp only [Matrix.add_apply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
          Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, zero_add, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        ring
      · ext i j; fin_cases i
        simp only [Matrix.add_apply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
          Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, zero_add, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        field_simp [hd_pos.ne']; ring
      · simp
    have hK1S : K1 * (1 + S) = S := by
      have hstep : (E_L * Matrix.fromBlocks A (Matrix.of fun i (_ : Fin 1) => u i)
          (Matrix.of fun (_ : Fin 1) j => u j) (Matrix.of fun _ _ => m)) *
        ((Matrix.fromBlocks (1 + L₁₁) (Matrix.of fun i (_ : Fin 1) => v i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => 1 + d)) * E_R) =
        E_L * Matrix.fromBlocks L₁₁ (Matrix.of fun i (_ : Fin 1) => v i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => d) * E_R := by
        simpa [Matrix.mul_assoc] using hconj
      rw [hleft_eq, hmid_eq, hrhs_eq, Matrix.fromBlocks_multiply] at hstep
      ext i j
      simpa using congrFun (congrFun hstep (Sum.inl i)) (Sum.inl j)
    rw [sub_mul, Matrix.one_mul, hK1S]
    abel
  have hdet_1mK_d : (1 - K).det * d = m * (1 - K1).det := by
    have hprod_blk :
        Matrix.fromBlocks (1 - A) (Matrix.of fun i (_ : Fin 1) => -u i)
          (Matrix.of fun (_ : Fin 1) j => -u j) (Matrix.of fun _ _ => 1 - m) *
        Matrix.fromBlocks (1 + L₁₁) (Matrix.of fun i (_ : Fin 1) => v i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => d) =
        Matrix.fromBlocks 1 (Matrix.of fun i (_ : Fin 1) => u i) 0 (Matrix.of fun _ _ => m) := by
      have hdiff :
          Matrix.fromBlocks (1 + L₁₁) (Matrix.of fun i (_ : Fin 1) => v i)
            (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => d) =
          Matrix.fromBlocks (1 + L₁₁) (Matrix.of fun i (_ : Fin 1) => v i)
            (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => 1 + d) -
          Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext (i | i) (j | j)
        · simp
        · simp
        · simp
        · fin_cases i; fin_cases j; simp
      rw [hdiff, Matrix.mul_sub, h1mK_1pL_blocks, Matrix.fromBlocks_multiply]
      ext (i | i) (j | j)
      · simp [Matrix.one_apply]
      · fin_cases j; simp
      · fin_cases i; simp
      · fin_cases i; fin_cases j; simp
    have hdet_eq := congrArg Matrix.det hprod_blk
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at hdet_eq
    have hdet1 : (Matrix.fromBlocks (1 - A) (Matrix.of fun i (_ : Fin 1) => -u i)
        (Matrix.of fun (_ : Fin 1) j => -u j) (Matrix.of fun _ _ => 1 - m)).det = (1 - K).det := by
      rw [← hre_1mK, Matrix.det_submatrix_equiv_self]
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => d
    let Dinv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => d⁻¹
    have hDDinv : D * Dinv = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [D, Dinv, Matrix.mul_apply, mul_inv_cancel₀ hd_pos.ne']
    have hDinvD : Dinv * D = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [D, Dinv, Matrix.mul_apply, inv_mul_cancel₀ hd_pos.ne']
    let _ : Invertible D := ⟨Dinv, hDinvD, hDDinv⟩
    have hdet2 : (Matrix.fromBlocks (1 + L₁₁) (Matrix.of fun i (_ : Fin 1) => v i)
        (Matrix.of fun (_ : Fin 1) j => v j) D).det = d * (1 + S).det := by
      rw [Matrix.det_fromBlocks₂₂]
      have hDd : D.det = d := by simp [D]
      rw [hDd]
      congr 2
      ext i j
      have hinv00 : (⅟D) 0 0 = d⁻¹ := rfl
      simp only [S, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, hinv00]
      ring
    have hdetm : (Matrix.of fun (_ _ : Fin 1) => m).det = m := by simp
    rw [hdet1, hdet2, hdetm] at hdet_eq
    have hdet_S : (1 - K1).det * (1 + S).det = 1 := by
      rw [← Matrix.det_mul, hK1_inv, Matrix.det_one]
    calc
      (1 - K).det * d = ((1 - K).det * (d * (1 + S).det)) * (1 - K1).det := by
        calc
          (1 - K).det * d = (1 - K).det * d * ((1 - K1).det * (1 + S).det) := by rw [hdet_S, mul_one]
          _ = ((1 - K).det * (d * (1 + S).det)) * (1 - K1).det := by ring
      _ = m * (1 - K1).det := by rw [hdet_eq]
  -- Step 4: Spectral diagonalizations of `L₁₁` and `S` from `K0` and `K1`.
  let U₀ : Matrix (Fin n) (Fin n) ℝ := (hK0.eigenvectorUnitary : Matrix _ _ ℝ)
  have hU₀1 : U₀ * U₀ᵀ = 1 := by
    simpa [U₀, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hK0.eigenvectorUnitary
  have hU₀2 : U₀ᵀ * U₀ = 1 := by
    simpa [U₀, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hK0.eigenvectorUnitary
  have hK0spec : K0 = U₀ * Matrix.diagonal hK0.eigenvalues * U₀ᵀ := by
    simpa [U₀, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hK0.spectral_theorem
  obtain ⟨hα_ne, hdet_K0, hL₁₁_spec⟩ := inv_from_orthog_diag hU₀1 hU₀2 hK0spec hK0_inv
  let U₁ : Matrix (Fin n) (Fin n) ℝ := (hK1.eigenvectorUnitary : Matrix _ _ ℝ)
  have hU₁1 : U₁ * U₁ᵀ = 1 := by
    simpa [U₁, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hK1.eigenvectorUnitary
  have hU₁2 : U₁ᵀ * U₁ = 1 := by
    simpa [U₁, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hK1.eigenvectorUnitary
  have hK1spec : K1 = U₁ * Matrix.diagonal hK1.eigenvalues * U₁ᵀ := by
    simpa [U₁, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hK1.spectral_theorem
  obtain ⟨hβ_ne, hdet_K1, hS_spec⟩ := inv_from_orthog_diag hU₁1 hU₁2 hK1spec hK1_inv
  -- Step 5: Compound matrix `M = det(1 - K) • C_k(L)` and block-diagonal pinching!
  let M := (1 - K).det • compound k L
  have hM_herm_char := charpoly_smul_compound_of_diag k (1 - K).det hU1 hU2 (rfl : L = U * Matrix.diagonal r * Uᵀ)
  have hM_herm : M.IsHermitian := hM_herm_char.1
  have hM_char : M.charpoly =
      ∏ I : {I : Finset (Fin (n + 1)) // I.card = k},
        (Polynomial.X - Polynomial.C ((1 - K).det * ∏ i ∈ I.1, r i)) := hM_herm_char.2
  let M_blk := M.submatrix (splitLevelEquiv n k).symm (splitLevelEquiv n k).symm
  have hM_blk_herm : M_blk.IsHermitian := by
    ext x y
    simp only [M_blk, Matrix.conjTranspose_apply, Matrix.submatrix_apply, star_trivial]
    have hM_eq := congrFun (congrFun hM_herm ((splitLevelEquiv n k).symm x)) ((splitLevelEquiv n k).symm y)
    simpa only [Matrix.conjTranspose_apply, star_trivial] using hM_eq
  have hM_blk_char : M_blk.charpoly = M.charpoly :=
    Matrix.charpoly_reindex (splitLevelEquiv n k) M
  have hM_blk_eigs_char : M_blk.charpoly =
      ∏ I : {I : Finset (Fin (n + 1)) // I.card = k},
        (Polynomial.X - Polynomial.C (prodBern hK.eigenvalues I.1)) := by
    rw [hM_blk_char, hM_char]
    refine Finset.prod_congr rfl fun I _ => ?_
    congr 2
    rw [hdet_1mK]
    exact prod_div_one_sub_eq_prodBern (fun i => (h1m_pos i).ne') I.1
  -- Identify top-left block `M_blk.toBlocks₁₁ = ((1 - m) * det(1 - K0)) • C_k(L₁₁)`
  have hblk11 : M_blk.toBlocks₁₁ = ((1 - m) * (1 - K0).det) • compound k L₁₁ := by
    ext B' B
    simp only [M_blk, M, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, smul_eq_mul, compound, hdet_1mK_K0]
    congr 1
    simp only [splitLevelEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inl]
    rw [hL_block]
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply]
    rw [orderEmbOfFin_map_castSucc B'.1 B'.2, orderEmbOfFin_map_castSucc B.1 B.2]
    simp
  obtain ⟨_, hblk11_char_raw⟩ :=
    charpoly_smul_compound_of_diag k ((1 - m) * (1 - K0).det) hU₀1 hU₀2 hL₁₁_spec
  have hblk11_char : M_blk.toBlocks₁₁.charpoly =
      ∏ B : {B : Finset (Fin n) // B.card = k},
        (Polynomial.X - Polynomial.C ((1 - m) * prodBern hK0.eigenvalues B.1)) := by
    rw [hblk11, hblk11_char_raw]
    refine Finset.prod_congr rfl fun B _ => ?_
    congr 2
    rw [mul_assoc, hdet_K0, prod_div_one_sub_eq_prodBern hα_ne B.1]
  -- Identify bottom-right block `M_blk.toBlocks₂₂`
  have hblk22_char : M_blk.toBlocks₂₂.charpoly =
      ∏ B : {B : Finset (Fin n) // B.card + 1 = k},
        (Polynomial.X - Polynomial.C (m * prodBern hK1.eigenvalues B.1)) := by
    cases k with
    | zero =>
      have hempty : IsEmpty {B : Finset (Fin n) // B.card + 1 = 0} :=
        ⟨fun B => Nat.succ_ne_zero B.1.card B.2⟩
      simp [Matrix.charpoly, Matrix.det_isEmpty]
    | succ k' =>
      let e_sub : {B : Finset (Fin n) // B.card = k'} ≃ {B : Finset (Fin n) // B.card + 1 = k' + 1} :=
        { toFun := fun B => ⟨B.1, congrArg Nat.succ B.2⟩
          invFun := fun B => ⟨B.1, Nat.succ.inj B.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hblk22_re : M_blk.toBlocks₂₂.submatrix e_sub e_sub =
          (m * (1 - K1).det) • compound k' S := by
        ext B' B
        simp only [M_blk, M, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply,
          Matrix.smul_apply, smul_eq_mul, compound, ← hdet_1mK_d]
        simp only [splitLevelEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inr, e_sub, Equiv.coe_fn_mk]
        rw [hL_block, compound_block_inr_det L₁₁ v hd_pos.ne' B' B]
        ring
      obtain ⟨_, hS_char_raw⟩ :=
        charpoly_smul_compound_of_diag k' (m * (1 - K1).det) hU₁1 hU₁2 hS_spec
      have hre_char : (M_blk.toBlocks₂₂.submatrix e_sub e_sub).charpoly = M_blk.toBlocks₂₂.charpoly :=
        Matrix.charpoly_reindex e_sub.symm M_blk.toBlocks₂₂
      rw [← hre_char, hblk22_re, hS_char_raw]
      rw [← Fintype.prod_equiv e_sub
        (fun B : {B : Finset (Fin n) // B.card = k'} =>
          Polynomial.X - Polynomial.C (m * prodBern hK1.eigenvalues B.1))
        _ (fun _ => rfl)]
      refine Finset.prod_congr rfl fun B _ => ?_
      congr 2
      rw [mul_assoc, hdet_K1, prod_div_one_sub_eq_prodBern hβ_ne B.1]
  -- Apply `block_pinching_majorizes` and transfer eigenvalues via `exists_equiv_of_multiset_map_eq`!
  have hpinch := block_pinching_majorizes hM_blk_herm
  have hM0_herm : M_blk.toBlocks₁₁.IsHermitian := by
    ext i j; simpa [Matrix.toBlocks₁₁] using congrFun (congrFun hM_blk_herm (Sum.inl i)) (Sum.inl j)
  have hM1_herm : M_blk.toBlocks₂₂.IsHermitian := by
    ext i j; simpa [Matrix.toBlocks₂₂] using congrFun (congrFun hM_blk_herm (Sum.inr i)) (Sum.inr j)
  have heig_top : ∃ e_top : {I : Finset (Fin (n + 1)) // I.card = k} ≃
      ({B : Finset (Fin n) // B.card = k} ⊕ {B : Finset (Fin n) // B.card + 1 = k}),
      ∀ I, hM_blk_herm.eigenvalues (e_top I) = prodBern hK.eigenvalues I.1 := by
    have hprod_eq :
        ∏ x : {B : Finset (Fin n) // B.card = k} ⊕ {B : Finset (Fin n) // B.card + 1 = k},
          (Polynomial.X - Polynomial.C (hM_blk_herm.eigenvalues x)) =
        ∏ I : {I : Finset (Fin (n + 1)) // I.card = k},
          (Polynomial.X - Polynomial.C (prodBern hK.eigenvalues I.1)) := by
      rw [← charpoly_eq_real hM_blk_herm, hM_blk_eigs_char]
    have hroots := congrArg Polynomial.roots hprod_eq
    have hne1 : ∏ x : {B : Finset (Fin n) // B.card = k} ⊕ {B : Finset (Fin n) // B.card + 1 = k},
        (Polynomial.X - Polynomial.C (hM_blk_herm.eigenvalues x)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
    have hne2 : ∏ I : {I : Finset (Fin (n + 1)) // I.card = k},
        (Polynomial.X - Polynomial.C (prodBern hK.eigenvalues I.1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_prod _ _ hne1, Polynomial.roots_prod _ _ hne2] at hroots
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hroots
    exact exists_equiv_of_multiset_map_eq hroots.symm
  have heig_bot : ∃ e_bot : {I : Finset (Fin (n + 1)) // I.card = k} ≃
      ({B : Finset (Fin n) // B.card = k} ⊕ {B : Finset (Fin n) // B.card + 1 = k}),
      ∀ I, Sum.elim hM0_herm.eigenvalues hM1_herm.eigenvalues (e_bot I) =
        Sum.elim
          (fun B : {B : Finset (Fin n) // B.card = k} => (1 - m) * prodBern hK0.eigenvalues B.1)
          (fun B : {B : Finset (Fin n) // B.card + 1 = k} => m * prodBern hK1.eigenvalues B.1)
          (splitLevelEquiv n k I) := by
    have hprod0 :
        ∏ B : {B : Finset (Fin n) // B.card = k}, (Polynomial.X - Polynomial.C (hM0_herm.eigenvalues B)) =
        ∏ B : {B : Finset (Fin n) // B.card = k},
          (Polynomial.X - Polynomial.C ((1 - m) * prodBern hK0.eigenvalues B.1)) := by
      rw [← charpoly_eq_real hM0_herm, hblk11_char]
    have hprod1 :
        ∏ B : {B : Finset (Fin n) // B.card + 1 = k}, (Polynomial.X - Polynomial.C (hM1_herm.eigenvalues B)) =
        ∏ B : {B : Finset (Fin n) // B.card + 1 = k},
          (Polynomial.X - Polynomial.C (m * prodBern hK1.eigenvalues B.1)) := by
      rw [← charpoly_eq_real hM1_herm, hblk22_char]
    have hroots0 : Multiset.map (fun B : {B : Finset (Fin n) // B.card = k} =>
        (1 - m) * prodBern hK0.eigenvalues B.1) Finset.univ.val =
        Multiset.map hM0_herm.eigenvalues Finset.univ.val := by
      have hr := congrArg Polynomial.roots hprod0
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _),
          Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)] at hr
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
      exact hr.symm
    have hroots1 : Multiset.map (fun B : {B : Finset (Fin n) // B.card + 1 = k} =>
        m * prodBern hK1.eigenvalues B.1) Finset.univ.val =
        Multiset.map hM1_herm.eigenvalues Finset.univ.val := by
      have hr := congrArg Polynomial.roots hprod1
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _),
          Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)] at hr
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
      exact hr.symm
    obtain ⟨e0, he0⟩ := exists_equiv_of_multiset_map_eq hroots0
    obtain ⟨e1, he1⟩ := exists_equiv_of_multiset_map_eq hroots1
    refine ⟨(splitLevelEquiv n k).trans (Equiv.sumCongr e0 e1), fun I => ?_⟩
    cases hsplit : splitLevelEquiv n k I with
    | inl B => simp [hsplit, he0 B]
    | inr B => simp [hsplit, he1 B]
  obtain ⟨e_top, he_top⟩ := heig_top
  obtain ⟨e_bot, he_bot⟩ := heig_bot
  exact (hpinch.congr_equiv e_top e_bot).congr he_top he_bot

/-! ### Continuity of Characteristic Polynomial & General Lemma 3 (`0 ≤ K ≤ I`) -/

private lemma coeff_prod_charmatrix_tendsto {N : ℕ}
    {M_seq : ℕ → Matrix (Fin N) (Fin N) ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hconv : ∀ i j, Filter.Tendsto (fun t => M_seq t i j) Filter.atTop (nhds (M i j)))
    (σ : Equiv.Perm (Fin N)) (s : Finset (Fin N)) :
    ∀ d, Filter.Tendsto
      (fun t => (∏ i ∈ s, (M_seq t).charmatrix (σ i) i).coeff d)
      Filter.atTop
      (nhds ((∏ i ∈ s, M.charmatrix (σ i) i).coeff d)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d; simp
  | @insert i s hi ih =>
    intro d
    simp_rw [Finset.prod_insert hi]
    have hstep : ∀ (B : Matrix (Fin N) (Fin N) ℝ) (Q : Polynomial ℝ),
        (B.charmatrix (σ i) i * Q).coeff d =
          if σ i = i then
            match d with
            | 0 => -(B (σ i) i) * Q.coeff 0
            | d' + 1 => Q.coeff d' - B (σ i) i * Q.coeff (d' + 1)
          else
            -(B (σ i) i) * Q.coeff d := by
      intro B Q
      by_cases hσi : σ i = i
      · simp only [hσi, ↓reduceIte, Matrix.charmatrix_apply_eq]
        cases d with
        | zero => simp [sub_mul]
        | succ d' => simp [sub_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      · simp only [hσi, ↓reduceIte, Matrix.charmatrix_apply_ne B (σ i) i hσi, neg_mul,
          Polynomial.coeff_neg, Polynomial.coeff_C_mul]
    simp_rw [hstep]
    by_cases hσi : σ i = i
    · simp only [hσi, ↓reduceIte]
      cases d with
      | zero => exact (hconv i i).neg.mul (ih 0)
      | succ d' => exact (ih d').sub ((hconv i i).mul (ih (d' + 1)))
    · simp only [hσi, ↓reduceIte]
      exact (hconv (σ i) i).neg.mul (ih d)

lemma tendsto_charpoly_coeff {N : ℕ}
    {M_seq : ℕ → Matrix (Fin N) (Fin N) ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hconv : ∀ i j, Filter.Tendsto (fun t => M_seq t i j) Filter.atTop (nhds (M i j))) :
    ∀ d, Filter.Tendsto (fun t => (M_seq t).charpoly.coeff d) Filter.atTop
      (nhds (M.charpoly.coeff d)) := by
  intro d
  have hchar_coeff : ∀ B : Matrix (Fin N) (Fin N) ℝ,
      B.charpoly.coeff d = ∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i : Fin N, B.charmatrix (σ i) i).coeff d := by
    intro B
    rw [Matrix.charpoly, Matrix.det_apply', Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show (((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ)) =
      Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) by simp]
    exact Polynomial.coeff_C_mul _
  simp_rw [hchar_coeff]
  exact tendsto_finsetSum Finset.univ fun σ _ =>
    tendsto_const_nhds.mul (coeff_prod_charmatrix_tendsto hconv σ Finset.univ d)

private lemma tendsto_prodBern {N : ℕ} {r_seq : ℕ → Fin N → ℝ} {r : Fin N → ℝ}
    (hr : ∀ i, Filter.Tendsto (fun t => r_seq t i) Filter.atTop (nhds (r i)))
    (A : Finset (Fin N)) :
    Filter.Tendsto (fun t => prodBern (r_seq t) A) Filter.atTop (nhds (prodBern r A)) := by
  unfold prodBern
  exact (tendsto_finsetProd A fun i _ => hr i).mul
    (tendsto_finsetProd Aᶜ fun i _ => tendsto_const_nhds.sub (hr i))

/-- General Lemma 3 (Compound-Matrix Block Majorization): For any real symmetric
`K = blockMatrix A u m` with `0 ≤ eig(K) ≤ 1` and `0 < m < 1`, and for every `k : ℕ`,
`q_λ^(k) ≻ ((1 - m) q_α^(k)) ⊕ (m q_β^(k-1))`. -/
theorem compound_block_majorization {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (u : Fin n → ℝ)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    {lam : Fin (n + 1) → ℝ} {alpha beta : Fin n → ℝ}
    (hlam_bounds : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1)
    (hK_char : (blockMatrix A u m).charpoly =
      ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (lam i)))
    (hK0_char : (A + (1 - m)⁻¹ • Matrix.vecMulVec u u).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (alpha i)))
    (hK1_char : (A - m⁻¹ • Matrix.vecMulVec u u).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (beta i))) (k : ℕ) :
    Majorizes
      (fun I : {I : Finset (Fin (n + 1)) // I.card = k} => prodBern lam I.1)
      (Sum.elim
        (fun B : {B : Finset (Fin n) // B.card = k} => (1 - m) * prodBern alpha B.1)
        (fun B : {B : Finset (Fin n) // B.card + 1 = k} => m * prodBern beta B.1) ∘
        splitLevelEquiv n k) := by
  let K := blockMatrix A u m
  have hK : K.IsHermitian := blockMatrix_isHermitian hA u m
  let K0 := A + (1 - m)⁻¹ • Matrix.vecMulVec u u
  let K1 := A - m⁻¹ • Matrix.vecMulVec u u
  have hK_eig_bounds : ∀ i, 0 ≤ hK.eigenvalues i ∧ hK.eigenvalues i ≤ 1 := by
    have heq : ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (hK.eigenvalues i)) =
        ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (lam i)) := by
      rw [← charpoly_eq_real hK, hK_char]
    obtain ⟨σ, hσ⟩ := exists_perm_of_prod_X_sub_C_eq heq
    intro i
    rw [← hσ i]
    exact hlam_bounds (σ i)
  let δ : ℕ → ℝ := fun t => 1 - ((t + 2 : ℕ) : ℝ)⁻¹
  have hδ_pos : ∀ t, 0 < δ t := fun t => by
    dsimp [δ]
    have hgt : (1 : ℝ) < (t + 2 : ℕ) := by exact_mod_cast (by omega : 1 < t + 2)
    have hlt : ((t + 2 : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    linarith
  have hδ_lt : ∀ t, δ t < 1 := fun t => by
    dsimp [δ]
    have hpos : (0 : ℝ) < ((t + 2 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun t : ℕ => ((t + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
    simpa [δ] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  let A_t : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => δ t • A
  let u_t : ℕ → Fin n → ℝ := fun t => δ t • u
  let m_t : ℕ → ℝ := fun t => δ t * m
  have hA_t : ∀ t, (A_t t).IsHermitian := fun t => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hAt : Aᵀ = A := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
    simp [A_t, Matrix.transpose_smul, hAt]
  have hK_t_eq : ∀ t, blockMatrix (A_t t) (u_t t) (m_t t) = δ t • K := fun t => by
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
      simp [A_t, u_t, m_t, K]
  have hK_t_eigs : ∀ t, ∀ i,
      0 ≤ (blockMatrix_isHermitian (hA_t t) (u_t t) (m_t t)).eigenvalues i ∧
      (blockMatrix_isHermitian (hA_t t) (u_t t) (m_t t)).eigenvalues i < 1 := by
    intro t
    let hKt := blockMatrix_isHermitian (hA_t t) (u_t t) (m_t t)
    have hchar_t : (blockMatrix (A_t t) (u_t t) (m_t t)).charpoly =
        ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (δ t * hK.eigenvalues i)) := by
      rw [hK_t_eq t]
      let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (hK.eigenvectorUnitary : Matrix _ _ ℝ)
      have hU2 : Uᵀ * U = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_star_mul_self hK.eigenvectorUnitary
      have hspec : δ t • K = U * Matrix.diagonal (fun i => δ t * hK.eigenvalues i) * Uᵀ := by
        have hKs : K = U * Matrix.diagonal hK.eigenvalues * Uᵀ := by
          simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial] using hK.spectral_theorem
        conv_lhs => rw [hKs]
        rw [← smul_mul_assoc, ← mul_smul_comm]
        congr 2; ext i j; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        split_ifs <;> ring
      calc
        (δ t • K).charpoly
            = (U * (Matrix.diagonal (fun i => δ t * hK.eigenvalues i) * Uᵀ)).charpoly := by
                rw [hspec, Matrix.mul_assoc]
        _ = ((Matrix.diagonal (fun i => δ t * hK.eigenvalues i) * Uᵀ) * U).charpoly :=
              Matrix.charpoly_mul_comm _ _
        _ = (Matrix.diagonal (fun i => δ t * hK.eigenvalues i)).charpoly := by
              rw [Matrix.mul_assoc, hU2, Matrix.mul_one]
        _ = ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (δ t * hK.eigenvalues i)) :=
              Matrix.charpoly_diagonal _
    have hprod_eq : ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (hKt.eigenvalues i)) =
        ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (δ t * hK.eigenvalues i)) := by
      rw [← charpoly_eq_real hKt, hchar_t]
    obtain ⟨σ, hσ⟩ := exists_perm_of_prod_X_sub_C_eq hprod_eq
    intro i
    rw [← hσ i]
    have hb := hK_eig_bounds (σ i)
    exact ⟨mul_nonneg (hδ_pos t).le hb.1,
      (mul_le_mul_of_nonneg_left hb.2 (hδ_pos t).le).trans_lt (by simpa using hδ_lt t)⟩
  let lam_t : ℕ → Fin (n + 1) → ℝ := fun t =>
    (blockMatrix_isHermitian (hA_t t) (u_t t) (m_t t)).eigenvalues
  let K0_t : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t =>
    A_t t + (1 - m_t t)⁻¹ • Matrix.vecMulVec (u_t t) (u_t t)
  let K1_t : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t =>
    A_t t - (m_t t)⁻¹ • Matrix.vecMulVec (u_t t) (u_t t)
  have hK0_t : ∀ t, (K0_t t).IsHermitian := fun t =>
    isHermitian_add_smul_vecMulVec (hA_t t) (1 - m_t t)⁻¹ (u_t t)
  have hK1_t : ∀ t, (K1_t t).IsHermitian := fun t =>
    isHermitian_sub_smul_vecMulVec (hA_t t) (m_t t)⁻¹ (u_t t)
  let alpha_t : ℕ → Fin n → ℝ := fun t => (hK0_t t).eigenvalues
  let beta_t : ℕ → Fin n → ℝ := fun t => (hK1_t t).eigenvalues
  have hmaj_t : ∀ t, Majorizes
      (fun I : {I : Finset (Fin (n + 1)) // I.card = k} => prodBern (lam_t t) I.1)
      (Sum.elim
        (fun B : {B : Finset (Fin n) // B.card = k} => (1 - m_t t) * prodBern (alpha_t t) B.1)
        (fun B : {B : Finset (Fin n) // B.card + 1 = k} => m_t t * prodBern (beta_t t) B.1) ∘
        splitLevelEquiv n k) := fun t =>
    compound_block_majorization_strict (hA_t t) (u_t t)
      (mul_pos (hδ_pos t) hm0) (by nlinarith [hδ_lt t, hm0, hm1]) (hK_t_eigs t) k
  have hK_conv : ∀ i j, Filter.Tendsto (fun t => blockMatrix (A_t t) (u_t t) (m_t t) i j)
      Filter.atTop (nhds (K i j)) := by
    intro i j
    simp_rw [hK_t_eq]
    simpa using hδ_tendsto.mul (tendsto_const_nhds (x := K i j))
  have hK0_conv : ∀ i j, Filter.Tendsto (fun t => K0_t t i j) Filter.atTop (nhds (K0 i j)) := by
    intro i j
    have h1m_t : Filter.Tendsto (fun t => 1 - m_t t) Filter.atTop (nhds (1 - m)) := by
      simpa [m_t] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hδ_tendsto.mul tendsto_const_nhds)
    have hcoeff : Filter.Tendsto (fun t => (1 - m_t t)⁻¹ * (δ t) ^ 2) Filter.atTop
        (nhds ((1 - m)⁻¹)) := by
      have h1 := (h1m_t.inv₀ (by linarith)).mul (hδ_tendsto.pow 2)
      simpa using h1
    have hterm := (hδ_tendsto.mul (tendsto_const_nhds (x := A i j))).add
      (hcoeff.mul (tendsto_const_nhds (x := u i * u j)))
    have hrew : ∀ t, K0_t t i j = δ t * A i j + ((1 - m_t t)⁻¹ * (δ t) ^ 2) * (u i * u j) := by
      intro t
      simp only [K0_t, A_t, u_t, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hrew]
    simpa [K0, Matrix.vecMulVec_apply] using hterm
  have hK1_conv : ∀ i j, Filter.Tendsto (fun t => K1_t t i j) Filter.atTop (nhds (K1 i j)) := by
    intro i j
    have hrew : ∀ t, K1_t t i j = δ t * K1 i j := by
      intro t
      simp only [K1_t, K1, A_t, u_t, m_t, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [(hδ_pos t).ne', hm0.ne']
    simp_rw [hrew]
    simpa using hδ_tendsto.mul (tendsto_const_nhds (x := K1 i j))
  have hchar_K_conv := tendsto_charpoly_coeff hK_conv
  have hchar_K0_conv := tendsto_charpoly_coeff hK0_conv
  have hchar_K1_conv := tendsto_charpoly_coeff hK1_conv
  have hK_deg : K.charpoly.natDegree = n + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hK0_deg : K0.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hK1_deg : K1.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨lam', φ₁, hφ₁_mono, hlam'_tendsto, hlam'_char⟩ :=
    monic_real_roots_tendsto_subseq (r_seq := lam_t) (Matrix.charpoly_monic K) hK_deg (fun d => by
      have hrew : ∀ t, ∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (lam_t t j)) =
          (blockMatrix (A_t t) (u_t t) (m_t t)).charpoly := fun t =>
        (charpoly_eq_real (blockMatrix_isHermitian (hA_t t) (u_t t) (m_t t))).symm
      simp_rw [hrew]
      exact hchar_K_conv d)
  obtain ⟨alpha', φ₂, hφ₂_mono, halpha'_tendsto, halpha'_char⟩ :=
    monic_real_roots_tendsto_subseq (r_seq := fun t => alpha_t (φ₁ t))
      (Matrix.charpoly_monic K0) hK0_deg (fun d => by
      have hrew : ∀ t, ∏ j : Fin n, (Polynomial.X - Polynomial.C (alpha_t (φ₁ t) j)) =
          (K0_t (φ₁ t)).charpoly := fun t => (charpoly_eq_real (hK0_t (φ₁ t))).symm
      simp_rw [hrew]
      exact (hchar_K0_conv d).comp hφ₁_mono.tendsto_atTop)
  obtain ⟨beta', φ₃, hφ₃_mono, hbeta'_tendsto, hbeta'_char⟩ :=
    monic_real_roots_tendsto_subseq (r_seq := fun t => beta_t (φ₁ (φ₂ t)))
      (Matrix.charpoly_monic K1) hK1_deg (fun d => by
      have hrew : ∀ t, ∏ j : Fin n, (Polynomial.X - Polynomial.C (beta_t (φ₁ (φ₂ t)) j)) =
          (K1_t (φ₁ (φ₂ t))).charpoly := fun t => (charpoly_eq_real (hK1_t (φ₁ (φ₂ t)))).symm
      simp_rw [hrew]
      exact ((hchar_K1_conv d).comp hφ₁_mono.tendsto_atTop).comp hφ₂_mono.tendsto_atTop)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃
  have hφ_top : Filter.Tendsto φ Filter.atTop Filter.atTop :=
    hφ₁_mono.tendsto_atTop.comp (hφ₂_mono.tendsto_atTop.comp hφ₃_mono.tendsto_atTop)
  have hlam_sub : ∀ i, Filter.Tendsto (fun t => lam_t (φ t) i) Filter.atTop (nhds (lam' i)) :=
    fun i => (hlam'_tendsto i).comp (hφ₂_mono.tendsto_atTop.comp hφ₃_mono.tendsto_atTop)
  have halpha_sub : ∀ i, Filter.Tendsto (fun t => alpha_t (φ t) i) Filter.atTop (nhds (alpha' i)) :=
    fun i => (halpha'_tendsto i).comp hφ₃_mono.tendsto_atTop
  have hbeta_sub : ∀ i, Filter.Tendsto (fun t => beta_t (φ t) i) Filter.atTop (nhds (beta' i)) :=
    hbeta'_tendsto
  have hm_sub : Filter.Tendsto (fun t => m_t (φ t)) Filter.atTop (nhds m) := by
    have ht : Filter.Tendsto m_t Filter.atTop (nhds m) := by
      simpa [m_t] using hδ_tendsto.mul (tendsto_const_nhds (x := m))
    exact ht.comp hφ_top
  have hmaj_lim : Majorizes
      (fun I : {I : Finset (Fin (n + 1)) // I.card = k} => prodBern lam' I.1)
      (Sum.elim
        (fun B : {B : Finset (Fin n) // B.card = k} => (1 - m) * prodBern alpha' B.1)
        (fun B : {B : Finset (Fin n) // B.card + 1 = k} => m * prodBern beta' B.1) ∘
        splitLevelEquiv n k) := by
    refine Majorizes.of_tendsto
      (y_seq := fun t I => prodBern (lam_t (φ t)) I.1)
      (x_seq := fun t => Sum.elim
        (fun B : {B : Finset (Fin n) // B.card = k} => (1 - m_t (φ t)) * prodBern (alpha_t (φ t)) B.1)
        (fun B : {B : Finset (Fin n) // B.card + 1 = k} => m_t (φ t) * prodBern (beta_t (φ t)) B.1) ∘
        splitLevelEquiv n k)
      (fun I => tendsto_prodBern hlam_sub I.1)
      (fun I => ?_)
      (fun t => hmaj_t (φ t))
    simp only [Function.comp_apply]
    cases splitLevelEquiv n k I with
    | inl B =>
      simp only [Sum.elim_inl]
      exact ((tendsto_const_nhds (x := (1 : ℝ))).sub hm_sub).mul (tendsto_prodBern halpha_sub B.1)
    | inr B =>
      simp only [Sum.elim_inr]
      exact hm_sub.mul (tendsto_prodBern hbeta_sub B.1)
  have hmaj_lam : Majorizes
      (fun I : {I : Finset (Fin (n + 1)) // I.card = k} => prodBern lam I.1)
      (Sum.elim
        (fun B : {B : Finset (Fin n) // B.card = k} => (1 - m) * prodBern alpha' B.1)
        (fun B : {B : Finset (Fin n) // B.card + 1 = k} => m * prodBern beta' B.1) ∘
        splitLevelEquiv n k) :=
    hmaj_lim.congr_prodBern_level_roots (hlam'_char.symm.trans hK_char)
  obtain ⟨σα, hσα⟩ := exists_perm_of_prod_X_sub_C_eq (halpha'_char.symm.trans hK0_char)
  obtain ⟨σβ, hσβ⟩ := exists_perm_of_prod_X_sub_C_eq (hbeta'_char.symm.trans hK1_char)
  let eα : {B : Finset (Fin n) // B.card = k} ≃ {B : Finset (Fin n) // B.card = k} :=
    (levelPermEquiv k σα).symm
  let eβ : {B : Finset (Fin n) // B.card + 1 = k} ≃ {B : Finset (Fin n) // B.card + 1 = k} :=
    { toFun := fun B => ⟨B.1.map σβ.symm.toEmbedding, by rw [Finset.card_map, B.2]⟩
      invFun := fun B => ⟨B.1.map σβ.toEmbedding, by rw [Finset.card_map, B.2]⟩
      left_inv := fun B => by apply Subtype.ext; ext x; simp
      right_inv := fun B => by apply Subtype.ext; ext x; simp }
  let e_rhs : {I : Finset (Fin (n + 1)) // I.card = k} ≃
      {I : Finset (Fin (n + 1)) // I.card = k} :=
    (splitLevelEquiv n k).trans ((Equiv.sumCongr eα eβ).trans (splitLevelEquiv n k).symm)
  refine (hmaj_lam.congr_equiv (Equiv.refl _) e_rhs).congr (fun _ => rfl) (fun I => ?_)
  simp only [Function.comp_apply, e_rhs, Equiv.trans_apply, Equiv.apply_symm_apply]
  cases splitLevelEquiv n k I with
  | inl B =>
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
    congr 1
    have := prodBern_map_perm σα hσα (B.1.map σα.symm.toEmbedding)
    have hmap : (B.1.map σα.symm.toEmbedding).map σα.toEmbedding = B.1 := by ext x; simp
    rw [hmap] at this
    exact this.symm
  | inr B =>
    simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
    congr 1
    have := prodBern_map_perm σβ hσβ (B.1.map σβ.symm.toEmbedding)
    have hmap : (B.1.map σβ.symm.toEmbedding).map σβ.toEmbedding = B.1 := by ext x; simp
    rw [hmap] at this
    exact this.symm

end Alishahi2006SrMajorization
