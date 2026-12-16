module

public import Stab3Purity.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

open Matrix BigOperators Finset
open scoped ComplexOrder

namespace Stab3Purity

/-! # Three-Qubit Pauli Algebra, Bloch Isomorphism, and Gurvits–Barnum PSD Ball -/

/-- Exact bijection between symplectic index `k : Fin 64` (`k = 8*x + z`, little-endian qubits)
and `(Fin 4 × Fin 4 × Fin 4)` for `pauli3`. -/
def bit2ToPauli (x z : ℕ) : Fin 4 :=
  match x % 2, z % 2 with
  | 0, 0 => 0
  | 1, 0 => 1
  | 1, 1 => 2
  | _, _ => 3

def pauliIdxToTriple (k : Fin 64) : Fin 4 × Fin 4 × Fin 4 :=
  let z := k.1 % 8
  let x := k.1 / 8
  (bit2ToPauli x z, bit2ToPauli (x / 2) (z / 2), bit2ToPauli (x / 4) (z / 4))

def pauliXBit (p : Fin 4) : ℕ := if p.1 == 1 || p.1 == 2 then 1 else 0
def pauliZBit (p : Fin 4) : ℕ := if p.1 == 2 || p.1 == 3 then 1 else 0

lemma pauliXBit_le_one (p : Fin 4) : pauliXBit p ≤ 1 := by revert p; decide
lemma pauliZBit_le_one (p : Fin 4) : pauliZBit p ≤ 1 := by revert p; decide

def tripleToPauliIdx (t : Fin 4 × Fin 4 × Fin 4) : Fin 64 :=
  let x := pauliXBit t.1 + 2 * pauliXBit t.2.1 + 4 * pauliXBit t.2.2
  let z := pauliZBit t.1 + 2 * pauliZBit t.2.1 + 4 * pauliZBit t.2.2
  ⟨8 * x + z, by
    have hx0 := pauliXBit_le_one t.1
    have hx1 := pauliXBit_le_one t.2.1
    have hx2 := pauliXBit_le_one t.2.2
    have hz0 := pauliZBit_le_one t.1
    have hz1 := pauliZBit_le_one t.2.1
    have hz2 := pauliZBit_le_one t.2.2
    omega⟩

lemma tripleToPauliIdx_leftInv : Function.LeftInverse tripleToPauliIdx pauliIdxToTriple := by
  intro k; revert k; decide

lemma tripleToPauliIdx_rightInv : Function.RightInverse tripleToPauliIdx pauliIdxToTriple := by
  intro t; revert t; decide

/-- Symplectic equivalence `Fin 64 ≃ Fin 4 × Fin 4 × Fin 4`. -/
def pauliEquiv : Fin 64 ≃ Fin 4 × Fin 4 × Fin 4 where
  toFun := pauliIdxToTriple
  invFun := tripleToPauliIdx
  left_inv := tripleToPauliIdx_leftInv
  right_inv := tripleToPauliIdx_rightInv

/-- Three-qubit Pauli operator indexed by symplectic code `k : Fin 64` (`0 ↦ I₈`). -/
def pauli64 (k : Fin 64) : Matrix (Fin 8) (Fin 8) ℂ :=
  let t := pauliIdxToTriple k
  pauli3 t.1 t.2.1 t.2.2

/-- Single-qubit Pauli Hermiticity: `(pauli1 a)ᴴ = pauli1 a`. -/
lemma pauli1_isHermitian (a : Fin 4) : (pauli1 a).IsHermitian := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli1, Matrix.conjTranspose_apply]

/-- Single-qubit Pauli square: `pauli1 a * pauli1 a = 1`. -/
lemma pauli1_sq (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two]

/-- Single-qubit Pauli orthogonality: `Tr(pauli1 a * pauli1 b) = if a = b then 2 else 0`. -/
lemma pauli1_mul_trace (a b : Fin 4) :
    (pauli1 a * pauli1 b).trace = if a = b then (2 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- Single-qubit Pauli completeness identity:
`∑ a : Fin 4, pauli1 a k l * pauli1 a i j = if i = l ∧ j = k then 2 else 0`. -/
lemma pauli1_completeness (k l i j : Fin 2) :
    ∑ a : Fin 4, pauli1 a k l * pauli1 a i j = if i = l ∧ j = k then (2 : ℂ) else 0 := by
  fin_cases k <;> fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, Fin.sum_univ_four] <;> ring

lemma pauli3_isHermitian (a b c : Fin 4) : (pauli3 a b c).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, pauli3, Matrix.of_apply]
  have ha := congr_fun (congr_fun (pauli1_isHermitian a).eq ⟨i.1 / 4, by omega⟩) ⟨j.1 / 4, by omega⟩
  have hb := congr_fun (congr_fun (pauli1_isHermitian b).eq ⟨(i.1 / 2) % 2, by omega⟩) ⟨(j.1 / 2) % 2, by omega⟩
  have hc := congr_fun (congr_fun (pauli1_isHermitian c).eq ⟨i.1 % 2, by omega⟩) ⟨j.1 % 2, by omega⟩
  simp only [Matrix.conjTranspose_apply] at ha hb hc
  rw [star_mul, star_mul, ha, hb, hc]
  ring

lemma pauli64_isHermitian (k : Fin 64) : (pauli64 k).IsHermitian :=
  pauli3_isHermitian _ _ _

lemma pauli3_zero : pauli3 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli3, pauli1]

lemma pauli64_zero : pauli64 0 = 1 := pauli3_zero

/-- Tensor-factorization of `∑ k : Fin 8, f(k₀) * g(k₁) * h(k₂)`. -/
lemma sum_fin8_triple (f g h : Fin 2 → ℂ) :
    (∑ k : Fin 8, f ⟨k.1 / 4, by omega⟩ * g ⟨(k.1 / 2) % 2, by omega⟩ * h ⟨k.1 % 2, by omega⟩) =
      (∑ k0 : Fin 2, f k0) * (∑ k1 : Fin 2, g k1) * (∑ k2 : Fin 2, h k2) := by
  rw [Fin.sum_univ_eight, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  change f 0 * g 0 * h 0 + f 0 * g 0 * h 1 + f 0 * g 1 * h 0 + f 0 * g 1 * h 1 +
      f 1 * g 0 * h 0 + f 1 * g 0 * h 1 + f 1 * g 1 * h 0 + f 1 * g 1 * h 1 = _
  ring

/-- Kronecker product multiplication law for `pauli3`. -/
lemma pauli3_mul_apply (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 4) (i j : Fin 8) :
    (pauli3 a₁ b₁ c₁ * pauli3 a₂ b₂ c₂) i j =
      (pauli1 a₁ * pauli1 a₂) ⟨i.1 / 4, by omega⟩ ⟨j.1 / 4, by omega⟩ *
      (pauli1 b₁ * pauli1 b₂) ⟨(i.1 / 2) % 2, by omega⟩ ⟨(j.1 / 2) % 2, by omega⟩ *
      (pauli1 c₁ * pauli1 c₂) ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩ := by
  simp only [Matrix.mul_apply, pauli3, Matrix.of_apply]
  have hrew : ∀ k : Fin 8,
      (pauli1 a₁ ⟨i.1 / 4, by omega⟩ ⟨k.1 / 4, by omega⟩ *
       pauli1 b₁ ⟨(i.1 / 2) % 2, by omega⟩ ⟨(k.1 / 2) % 2, by omega⟩ *
       pauli1 c₁ ⟨i.1 % 2, by omega⟩ ⟨k.1 % 2, by omega⟩) *
      (pauli1 a₂ ⟨k.1 / 4, by omega⟩ ⟨j.1 / 4, by omega⟩ *
       pauli1 b₂ ⟨(k.1 / 2) % 2, by omega⟩ ⟨(j.1 / 2) % 2, by omega⟩ *
       pauli1 c₂ ⟨k.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩) =
      (pauli1 a₁ ⟨i.1 / 4, by omega⟩ ⟨k.1 / 4, by omega⟩ * pauli1 a₂ ⟨k.1 / 4, by omega⟩ ⟨j.1 / 4, by omega⟩) *
      (pauli1 b₁ ⟨(i.1 / 2) % 2, by omega⟩ ⟨(k.1 / 2) % 2, by omega⟩ * pauli1 b₂ ⟨(k.1 / 2) % 2, by omega⟩ ⟨(j.1 / 2) % 2, by omega⟩) *
      (pauli1 c₁ ⟨i.1 % 2, by omega⟩ ⟨k.1 % 2, by omega⟩ * pauli1 c₂ ⟨k.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩) := by
    intro k; ring
  simp_rw [hrew]
  exact sum_fin8_triple
    (fun k0 => pauli1 a₁ ⟨i.1 / 4, by omega⟩ k0 * pauli1 a₂ k0 ⟨j.1 / 4, by omega⟩)
    (fun k1 => pauli1 b₁ ⟨(i.1 / 2) % 2, by omega⟩ k1 * pauli1 b₂ k1 ⟨(j.1 / 2) % 2, by omega⟩)
    (fun k2 => pauli1 c₁ ⟨i.1 % 2, by omega⟩ k2 * pauli1 c₂ k2 ⟨j.1 % 2, by omega⟩)

lemma pauli3_sq (a b c : Fin 4) : pauli3 a b c * pauli3 a b c = 1 := by
  ext i j
  rw [pauli3_mul_apply, pauli1_sq, pauli1_sq, pauli1_sq]
  fin_cases i <;> fin_cases j <;> simp

lemma pauli64_sq (k : Fin 64) : pauli64 k * pauli64 k = 1 := pauli3_sq _ _ _

/-- Exact trace orthogonality: `Tr(pauli3 a₁ b₁ c₁ * pauli3 a₂ b₂ c₂) = 8` iff identical, else `0`. -/
lemma pauli3_mul_trace (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 4) :
    (pauli3 a₁ b₁ c₁ * pauli3 a₂ b₂ c₂).trace =
      if a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ then (8 : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag, pauli3_mul_apply]
  have hfac := sum_fin8_triple
    (fun k0 => (pauli1 a₁ * pauli1 a₂) k0 k0)
    (fun k1 => (pauli1 b₁ * pauli1 b₂) k1 k1)
    (fun k2 => (pauli1 c₁ * pauli1 c₂) k2 k2)
  rw [hfac]
  have ha : (∑ k0 : Fin 2, (pauli1 a₁ * pauli1 a₂) k0 k0) = (pauli1 a₁ * pauli1 a₂).trace := rfl
  have hb : (∑ k1 : Fin 2, (pauli1 b₁ * pauli1 b₂) k1 k1) = (pauli1 b₁ * pauli1 b₂).trace := rfl
  have hc : (∑ k2 : Fin 2, (pauli1 c₁ * pauli1 c₂) k2 k2) = (pauli1 c₁ * pauli1 c₂).trace := rfl
  rw [ha, hb, hc, pauli1_mul_trace, pauli1_mul_trace, pauli1_mul_trace]
  split_ifs <;> simp_all
  norm_num

lemma pauli64_mul_trace (u v : Fin 64) :
    (pauli64 u * pauli64 v).trace = if u = v then (8 : ℂ) else 0 := by
  unfold pauli64
  rw [pauli3_mul_trace]
  have hiff : (pauliIdxToTriple u).1 = (pauliIdxToTriple v).1 ∧
      (pauliIdxToTriple u).2.1 = (pauliIdxToTriple v).2.1 ∧
      (pauliIdxToTriple u).2.2 = (pauliIdxToTriple v).2.2 ↔ u = v := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      have heq : pauliEquiv u = pauliEquiv v := Prod.ext h1 (Prod.ext h2 h3)
      exact pauliEquiv.injective heq
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  simp [hiff]

/-- Exact completeness of the 64 three-qubit Pauli matrices in `M₈(ℂ)`. -/
lemma pauli64_completeness (k l i j : Fin 8) :
    ∑ u : Fin 64, pauli64 u k l * pauli64 u i j = if i = l ∧ j = k then (8 : ℂ) else 0 := by
  have hbi : (∑ u : Fin 64, pauli64 u k l * pauli64 u i j) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, pauli3 a b c k l * pauli3 a b c i j := by
    have h1 : (∑ u : Fin 64, pauli64 u k l * pauli64 u i j) =
        ∑ t : Fin 4 × Fin 4 × Fin 4, pauli3 t.1 t.2.1 t.2.2 k l * pauli3 t.1 t.2.1 t.2.2 i j :=
      Fintype.sum_equiv pauliEquiv _ _ (fun _ => rfl)
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Fintype.sum_prod_type (fun bc : Fin 4 × Fin 4 => pauli3 a bc.1 bc.2 k l * pauli3 a bc.1 bc.2 i j)
  rw [hbi]
  simp only [pauli3, Matrix.of_apply]
  have hfact : ∀ a b c : Fin 4,
      (pauli1 a ⟨k.1 / 4, by omega⟩ ⟨l.1 / 4, by omega⟩ *
       pauli1 b ⟨(k.1 / 2) % 2, by omega⟩ ⟨(l.1 / 2) % 2, by omega⟩ *
       pauli1 c ⟨k.1 % 2, by omega⟩ ⟨l.1 % 2, by omega⟩) *
      (pauli1 a ⟨i.1 / 4, by omega⟩ ⟨j.1 / 4, by omega⟩ *
       pauli1 b ⟨(i.1 / 2) % 2, by omega⟩ ⟨(j.1 / 2) % 2, by omega⟩ *
       pauli1 c ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩) =
      (pauli1 a ⟨k.1 / 4, by omega⟩ ⟨l.1 / 4, by omega⟩ * pauli1 a ⟨i.1 / 4, by omega⟩ ⟨j.1 / 4, by omega⟩) *
      ((pauli1 b ⟨(k.1 / 2) % 2, by omega⟩ ⟨(l.1 / 2) % 2, by omega⟩ * pauli1 b ⟨(i.1 / 2) % 2, by omega⟩ ⟨(j.1 / 2) % 2, by omega⟩) *
       (pauli1 c ⟨k.1 % 2, by omega⟩ ⟨l.1 % 2, by omega⟩ * pauli1 c ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩)) := by
    intro a b c; ring
  simp_rw [hfact, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  rw [pauli1_completeness, pauli1_completeness, pauli1_completeness]
  have hbits : ∀ x y : Fin 8,
      (⟨x.1 / 4, by omega⟩ : Fin 2) = ⟨y.1 / 4, by omega⟩ ∧
      (⟨(x.1 / 2) % 2, by omega⟩ : Fin 2) = ⟨(y.1 / 2) % 2, by omega⟩ ∧
      (⟨x.1 % 2, by omega⟩ : Fin 2) = ⟨y.1 % 2, by omega⟩ ↔ x = y := by
    intro x y; constructor
    · rintro ⟨h1, h2, h3⟩
      simp only [Fin.mk.injEq] at h1 h2 h3
      exact Fin.ext (by omega)
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  by_cases h : i = l ∧ j = k
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    norm_num
  · simp only [h, ↓reduceIte]
    have hnot : ¬ (((⟨i.1 / 4, by omega⟩ : Fin 2) = ⟨l.1 / 4, by omega⟩ ∧
        (⟨j.1 / 4, by omega⟩ : Fin 2) = ⟨k.1 / 4, by omega⟩) ∧
        ((⟨(i.1 / 2) % 2, by omega⟩ : Fin 2) = ⟨(l.1 / 2) % 2, by omega⟩ ∧
        (⟨(j.1 / 2) % 2, by omega⟩ : Fin 2) = ⟨(k.1 / 2) % 2, by omega⟩) ∧
        ((⟨i.1 % 2, by omega⟩ : Fin 2) = ⟨l.1 % 2, by omega⟩ ∧
        (⟨j.1 % 2, by omega⟩ : Fin 2) = ⟨k.1 % 2, by omega⟩)) := by
      rintro ⟨⟨h1, g1⟩, ⟨h2, g2⟩, ⟨h3, g3⟩⟩
      exact h ⟨(hbits i l).mp ⟨h1, h2, h3⟩, (hbits j k).mp ⟨g1, g2, g3⟩⟩
    split_ifs with c1 c2 c3
    · exact absurd ⟨c1, c2, c3⟩ hnot
    all_goals norm_num

/-- Every `8 × 8` complex matrix expands in the Pauli basis:
`ρ = (1/8) ∑ u : Fin 64, Tr(ρ P_u) • P_u`. -/
lemma matrix_pauli64_expansion (ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    ρ = ((1 / 8 : ℂ) • ∑ u : Fin 64, (ρ * pauli64 u).trace • pauli64 u) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ k : Fin 8,
      (∑ u : Fin 64, ∑ l : Fin 8, ρ k l * pauli64 u l k * pauli64 u i j) =
      ∑ l : Fin 8, ρ k l * (∑ u : Fin 64, pauli64 u l k * pauli64 u i j) := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  simp_rw [h1, pauli64_completeness]
  have h2 : (∑ k : Fin 8, ∑ l : Fin 8, ρ k l * (if i = k ∧ j = l then (8 : ℂ) else 0)) =
      ρ i j * 8 := by
    have hinner : ∀ k : Fin 8,
        (∑ l : Fin 8, ρ k l * (if i = k ∧ j = l then (8 : ℂ) else 0)) =
        if i = k then ρ k j * 8 else 0 := by
      intro k
      by_cases hk : i = k
      · subst hk; simp
      · simp [hk]
    simp_rw [hinner]
    simp
  rw [h2]
  ring

/-- For Hermitian `A, B`, `Tr(A * B)` is purely real (`(A * B).trace.im = 0`). -/
lemma hermitian_mul_trace_im_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have him := congr_arg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

/-- Real Bloch vector `r ∈ ℝ⁶³` of a matrix `ρ ∈ M₈(ℂ)`: `r_a = Re(Tr(ρ P_{a+1}))`. -/
noncomputable def blochVec (ρ : Matrix (Fin 8) (Fin 8) ℂ) (a : Fin 63) : ℝ :=
  (ρ * pauli64 a.succ).trace.re

/-- Inverse Bloch map: `r ∈ ℝ⁶³ ↦ (1/8)(I₈ + ∑ a, r_a P_{a+1})`. -/
noncomputable def fromBloch (r : Fin 63 → ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  ((1 / 8 : ℂ) • (1 + ∑ a : Fin 63, (r a : ℂ) • pauli64 a.succ))

lemma fromBloch_blochVec {ρ : Matrix (Fin 8) (Fin 8) ℂ}
    (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    fromBloch (blochVec ρ) = ρ := by
  conv_rhs => rw [matrix_pauli64_expansion ρ]
  unfold fromBloch blochVec
  congr 1
  conv_rhs => rw [Fin.sum_univ_succ, pauli64_zero, Matrix.mul_one, htr, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have him : (ρ * pauli64 a.succ).trace.im = 0 :=
    hermitian_mul_trace_im_zero hH (pauli64_isHermitian a.succ)
  have hre : (((ρ * pauli64 a.succ).trace.re : ℂ)) = (ρ * pauli64 a.succ).trace := by
    apply Complex.ext <;> simp [him]
  rw [hre]

lemma fromBloch_isHermitian (r : Fin 63 → ℝ) : (fromBloch r).IsHermitian := by
  unfold fromBloch
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
  have h18 : star (1 / 8 : ℂ) = (1 / 8 : ℂ) := by norm_num
  rw [h18]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, (pauli64_isHermitian a.succ).eq]
  simp

lemma fromBloch_trace (r : Fin 63 → ℝ) : (fromBloch r).trace = 1 := by
  unfold fromBloch
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, Matrix.trace_sum, smul_eq_mul]
  have hzero : ∀ a : Fin 63, (pauli64 a.succ).trace = 0 := by
    intro a
    have h := pauli64_mul_trace 0 a.succ
    rw [pauli64_zero, Matrix.one_mul] at h
    have hne : (0 : Fin 64) ≠ a.succ := (Fin.succ_ne_zero a).symm
    simp [hne] at h
    exact h
  simp [hzero]

lemma blochVec_fromBloch (r : Fin 63 → ℝ) (b : Fin 63) :
    blochVec (fromBloch r) b = r b := by
  unfold blochVec fromBloch
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum]
  have h0 : (pauli64 b.succ).trace = 0 := by
    have h := pauli64_mul_trace 0 b.succ
    rw [pauli64_zero, Matrix.one_mul] at h
    have hne : (0 : Fin 64) ≠ b.succ := (Fin.succ_ne_zero b).symm
    simp [hne] at h
    exact h
  rw [h0, zero_add]
  have hsum : (∑ a : Fin 63, (((r a : ℂ) • pauli64 a.succ) * pauli64 b.succ).trace) =
      (r b : ℂ) * 8 := by
    have hterm : ∀ a : Fin 63,
        (((r a : ℂ) • pauli64 a.succ) * pauli64 b.succ).trace =
        if a = b then (r a : ℂ) * 8 else 0 := by
      intro a
      rw [Matrix.smul_mul, Matrix.trace_smul, pauli64_mul_trace, smul_eq_mul]
      have hiff : a.succ = b.succ ↔ a = b := Fin.succ_inj
      simp [hiff]
    simp_rw [hterm]
    simp
  rw [hsum, smul_eq_mul]
  have hcalc : (1 / 8 : ℂ) * ((r b : ℂ) * 8) = (r b : ℂ) := by ring
  rw [hcalc, Complex.ofReal_re]

/-- Exact Hilbert–Schmidt / Purity identity in Bloch coordinates:
`Tr((fromBloch r)²) = (1/8) * (1 + ∑ a, (r a)²)`. -/
lemma fromBloch_purity (r : Fin 63 → ℝ) :
    (fromBloch r * fromBloch r).trace.re = (1 / 8 : ℝ) * (1 + ∑ a : Fin 63, (r a) ^ 2) := by
  have hmul : (fromBloch r * fromBloch r).trace =
      ((1 / 8 : ℂ) * (1 + ∑ a : Fin 63, ((r a : ℂ) ^ 2))) := by
    conv_lhs =>
      arg 1
      arg 2
      unfold fromBloch
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sum,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum, fromBloch_trace]
    have hterm : ∀ a : Fin 63,
        (fromBloch r * ((r a : ℂ) • pauli64 a.succ)).trace = (r a : ℂ) ^ 2 := by
      intro a
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have him := hermitian_mul_trace_im_zero (fromBloch_isHermitian r) (pauli64_isHermitian a.succ)
      have hre : (fromBloch r * pauli64 a.succ).trace = ((blochVec (fromBloch r) a : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [blochVec, him]
      rw [hre, blochVec_fromBloch]
      ring
    simp_rw [hterm]
    simp [smul_eq_mul]
  rw [hmul]
  have hcast : ((1 / 8 : ℂ) * (1 + ∑ a : Fin 63, ((r a : ℂ) ^ 2))) =
      (((1 / 8 : ℝ) * (1 + ∑ a : Fin 63, (r a) ^ 2) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- Bloch-ball purity equivalence: for a density matrix `ρ`, `Tr(ρ²) ≤ 2/15 ↔ ∑ r_a² ≤ 1/15`. -/
lemma bloch_norm_sq_le_of_purity {ρ : Matrix (Fin 8) (Fin 8) ℂ}
    (hH : ρ.IsHermitian) (htr : ρ.trace = 1) (hp : (ρ * ρ).trace.re ≤ 2 / 15) :
    ∑ a : Fin 63, (blochVec ρ a) ^ 2 ≤ 1 / 15 := by
  rw [← fromBloch_blochVec hH htr] at hp
  rw [fromBloch_purity] at hp
  linarith

/-- Affine linearity of `fromBloch` for convex combinations (`fromBloch` preserves `convexHull ℝ`). -/
lemma fromBloch_mem_convexHull {S : Set (Fin 63 → ℝ)} {T : Set (Matrix (Fin 8) (Fin 8) ℂ)}
    (hST : ∀ v ∈ S, fromBloch v ∈ T) {r : Fin 63 → ℝ} (hr : r ∈ convexHull ℝ S) :
    fromBloch r ∈ convexHull ℝ T := by
  let L : (Fin 63 → ℝ) →ₗ[ℝ] Matrix (Fin 8) (Fin 8) ℂ :=
    { toFun := fun v => ((1 / 8 : ℂ) • ∑ a : Fin 63, (v a : ℂ) • pauli64 a.succ)
      map_add' := fun u v => by
        simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply]
        have h1 : ∀ a : Fin 63, ((c : ℂ) * (v a : ℂ)) • pauli64 a.succ =
            (c : ℂ) • ((v a : ℂ) • pauli64 a.succ) := fun a => by rw [mul_smul]
        simp_rw [h1, ← Finset.smul_sum]
        ext i j
        simp [Complex.real_smul]
        ring }
  let aff : (Fin 63 → ℝ) →ᵃ[ℝ] Matrix (Fin 8) (Fin 8) ℂ :=
    L.toAffineMap + AffineMap.const ℝ (Fin 63 → ℝ) ((1 / 8 : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ))
  have haff : ∀ v, aff v = fromBloch v := by
    intro v
    change L v + ((1 / 8 : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ)) = fromBloch v
    dsimp only [L]
    rw [fromBloch, smul_add, add_comm]
    rfl
  have himg : aff r ∈ convexHull ℝ (aff '' S) := by
    rw [← AffineMap.image_convexHull]
    exact ⟨r, hr, rfl⟩
  rw [haff] at himg
  refine convexHull_mono ?_ himg
  rintro _ ⟨v, hv, rfl⟩
  rw [haff]
  exact hST v hv

/-- Gurvits–Barnum maximally-mixed PSD ball for `8 × 8` Hermitian matrices:
any Hermitian `ρ` with `Tr(ρ) = 1` and `Tr(ρ²) ≤ 1/7` is positive semidefinite! -/
lemma posSemidef_of_trace_one_purity_le_one_seventh {ρ : Matrix (Fin 8) (Fin 8) ℂ}
    (hH : ρ.IsHermitian) (htr : ρ.trace = 1) (hp : (ρ * ρ).trace.re ≤ 1 / 7) :
    ρ.PosSemidef := by
  -- Step 1: Show every eigenvalue `hH.eigenvalues i ≥ 0`
  have hspec_mat : ρ = (hH.eigenvectorUnitary : Matrix (Fin 8) (Fin 8) ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
      star (hH.eigenvectorUnitary : Matrix (Fin 8) (Fin 8) ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hu : star (hH.eigenvectorUnitary : Matrix (Fin 8) (Fin 8) ℂ) *
      (hH.eigenvectorUnitary : Matrix (Fin 8) (Fin 8) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have heig : ∀ i0 : Fin 8, 0 ≤ hH.eigenvalues i0 := by
    intro i0
    by_contra hneg
    push Not at hneg
    have hsum : ∑ i : Fin 8, hH.eigenvalues i = 1 := by
      have h1 : ρ.trace = ∑ i : Fin 8, (hH.eigenvalues i : ℂ) := by
        conv_lhs => rw [hspec_mat]
        rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul, Matrix.trace_diagonal]
        rfl
      rw [htr] at h1
      have hre := congr_arg Complex.re h1
      simpa using hre.symm
    have hsum_sq : ∑ i : Fin 8, (hH.eigenvalues i) ^ 2 = (ρ * ρ).trace.re := by
      have hsq : ρ * ρ = (hH.eigenvectorUnitary : Matrix (Fin 8) (Fin 8) ℂ) *
          (Matrix.diagonal (RCLike.ofReal ∘ fun i => (hH.eigenvalues i) ^ 2)) *
          star (hH.eigenvectorUnitary : Matrix (Fin 8) (Fin 8) ℂ) := by
        conv_lhs => rw [hspec_mat]
        calc
          _ = (hH.eigenvectorUnitary : Matrix (Fin 8) (Fin 8) ℂ) *
                Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
                (star (hH.eigenvectorUnitary : Matrix (Fin 8) (Fin 8) ℂ) *
                  (hH.eigenvectorUnitary : Matrix (Fin 8) (Fin 8) ℂ)) *
                Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
                star (hH.eigenvectorUnitary : Matrix (Fin 8) (Fin 8) ℂ) := by
            simp only [Matrix.mul_assoc]
          _ = (hH.eigenvectorUnitary : Matrix (Fin 8) (Fin 8) ℂ) *
                (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
                  Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) *
                star (hH.eigenvectorUnitary : Matrix (Fin 8) (Fin 8) ℂ) := by
            rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij; simp [sq]
            · simp [hij]
      rw [hsq, Matrix.trace_mul_cycle, hu, Matrix.one_mul, Matrix.trace_diagonal]
      simp only [Complex.re_sum, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_re]
    let s : Finset (Fin 8) := Finset.univ.erase i0
    have hcard : (s.card : ℝ) = 7 := by
      have : s.card = 7 := by simp [s]
      exact_mod_cast this
    have hcs : (∑ i ∈ s, hH.eigenvalues i) ^ 2 ≤ 7 * ∑ i ∈ s, (hH.eigenvalues i) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) hH.eigenvalues
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at h
      exact h
    have hs1 : ∑ i ∈ s, hH.eigenvalues i = 1 - hH.eigenvalues i0 := by
      have := Finset.add_sum_erase Finset.univ hH.eigenvalues (Finset.mem_univ i0)
      linarith
    have hs2 : ∑ i ∈ s, (hH.eigenvalues i) ^ 2 = (ρ * ρ).trace.re - (hH.eigenvalues i0) ^ 2 := by
      have := Finset.add_sum_erase Finset.univ (fun i => (hH.eigenvalues i) ^ 2) (Finset.mem_univ i0)
      linarith
    rw [hs1, hs2] at hcs
    have hsq_pos : 0 < (hH.eigenvalues i0) ^ 2 := sq_pos_of_neg hneg
    nlinarith
  -- Step 2: Deduce `ρ.PosSemidef` directly from the spectral theorem `ρ = U * diag(λ) * Uᴴ`
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v => ?_⟩
  rw [hspec_mat]
  let U : Matrix (Fin 8) (Fin 8) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 8) (Fin 8) ℂ)
  let w : Fin 8 → ℂ := star U *ᵥ v
  have hform : star v ⬝ᵥ ((U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U) *ᵥ v) =
      ∑ i : Fin 8, ((hH.eigenvalues i : ℂ) * (star (w i) * w i)) := by
    have h1 : (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U) *ᵥ v =
        U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w) := by
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hvec : star v ᵥ* U = star w := by
      ext i
      simp only [w, Pi.star_apply, Matrix.vecMul, Matrix.mulVec, dotProduct, star_sum, star_mul,
        Matrix.star_apply, star_star]
    rw [h1, Matrix.dotProduct_mulVec, hvec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal]
    simp only [Pi.star_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    ring
  rw [hform]
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 : (0 : ℂ) ≤ (hH.eigenvalues i : ℂ) := by
    rw [Complex.le_def]; exact ⟨by simpa using heig i, by simp⟩
  have h2 : (0 : ℂ) ≤ star (w i) * w i := star_mul_self_nonneg (w i)
  exact mul_nonneg h1 h2

/-- Hahn–Banach inradius-to-convex-hull bridge in `ℝ⁶³`:
if `r ∉ convexHull ℝ (Set.range verts)` (for finite `verts : Fin N → (Fin 63 → ℝ)`)
and `∑ r_a² ≤ 1/15`, then there exists `x : Fin 63 → ℝ` with `∑ x_a² = 15` such that
`∀ k, ∑ a, x a * verts k a < 1`! -/
lemma exists_sphere_separator_of_not_mem_convexHull {N : ℕ}
    (verts : Fin N → (Fin 63 → ℝ)) {r : Fin 63 → ℝ}
    (hr_norm : ∑ a : Fin 63, (r a) ^ 2 ≤ 1 / 15)
    (hnot : r ∉ convexHull ℝ (Set.range verts)) :
    ∃ x : Fin 63 → ℝ, (∑ a : Fin 63, (x a) ^ 2 = 15) ∧
      ∀ k : Fin N, ∑ a : Fin 63, x a * verts k a < 1 := by
  let K : Set (Fin 63 → ℝ) := convexHull ℝ (Set.range verts)
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hK_closed : IsClosed K := ((Set.finite_range verts).isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, u, hfu, hfr⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hnot
  let y : Fin 63 → ℝ := fun a => f (Pi.single a 1)
  have hf_eq : ∀ v : Fin 63 → ℝ, f v = ∑ a : Fin 63, y a * v a := by
    intro v
    have hv : v = ∑ a : Fin 63, v a • Pi.single a (1 : ℝ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hy_sep : ∀ k : Fin N, ∑ a : Fin 63, y a * verts k a < ∑ a : Fin 63, y a * r a := by
    intro k
    have hk : verts k ∈ K := subset_convexHull ℝ _ ⟨k, rfl⟩
    have h1 := hfu (verts k) hk
    rw [hf_eq] at h1
    rw [hf_eq] at hfr
    linarith
  by_cases hy0 : ∑ a : Fin 63, (y a) ^ 2 = 0
  · refine ⟨fun a => if a.1 = 0 then Real.sqrt 15 else 0, ?_, ?_⟩
    · have h0 : ∑ a : Fin 63, (if a.1 = 0 then Real.sqrt 15 else 0) ^ 2 = (Real.sqrt 15) ^ 2 := by
        rw [Finset.sum_eq_single (0 : Fin 63)]
        · simp
        · intro b _ hb; have : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [h0, Real.sq_sqrt (by norm_num)]
    · intro k
      have hy_zero : ∀ a : Fin 63, y a = 0 := by
        intro a
        have hle : (y a) ^ 2 ≤ ∑ b : Fin 63, (y b) ^ 2 :=
          Finset.single_le_sum (fun b _ => sq_nonneg (y b)) (Finset.mem_univ a)
        have : (y a) ^ 2 = 0 := le_antisymm (hy0 ▸ hle) (sq_nonneg _)
        exact sq_eq_zero_iff.mp this
      have hk := hy_sep k
      simp [hy_zero] at hk
  · have hy_pos : 0 < ∑ a : Fin 63, (y a) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun a _ => sq_nonneg _) (Ne.symm hy0)
    let c : ℝ := Real.sqrt (15 / ∑ a : Fin 63, (y a) ^ 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (by norm_num) hy_pos)
    let x : Fin 63 → ℝ := fun a => c * y a
    have hx_norm : ∑ a : Fin 63, (x a) ^ 2 = 15 := by
      simp only [x, mul_pow, ← Finset.mul_sum]
      rw [Real.sq_sqrt (le_of_lt (div_pos (by norm_num) hy_pos))]
      field_simp [ne_of_gt hy_pos]
    refine ⟨x, hx_norm, ?_⟩
    have hxr_le : ∑ a : Fin 63, x a * r a ≤ 1 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x r
      have hprod : (∑ a : Fin 63, (x a) ^ 2) * (∑ a : Fin 63, (r a) ^ 2) ≤ 1 := by
        rw [hx_norm]; linarith
      have hsq : (∑ a : Fin 63, x a * r a) ^ 2 ≤ 1 := le_trans hcs hprod
      nlinarith
    intro k
    have h1 : ∑ a : Fin 63, x a * verts k a = c * ∑ a : Fin 63, y a * verts k a := by
      simp only [x, mul_assoc, ← Finset.mul_sum]
    have h2 : ∑ a : Fin 63, x a * r a = c * ∑ a : Fin 63, y a * r a := by
      simp only [x, mul_assoc, ← Finset.mul_sum]
    have hlt : ∑ a : Fin 63, x a * verts k a < ∑ a : Fin 63, x a * r a := by
      rw [h1, h2]
      exact mul_lt_mul_of_pos_left (hy_sep k) hc_pos
    linarith

/-- The unique tightest degree-8 univariate certificate polynomial:
`P₈(u) = (1 - u)(u + 7)(u + 1)²(u + 3)⁴`. -/
def P8 (u : ℝ) : ℝ :=
  (1 - u) * (u + 7) * (u + 1) ^ 2 * (u + 3) ^ 4

lemma P8_nonneg {u : ℝ} (hlo : -7 < u) (hhi : u < 1) : 0 ≤ P8 u := by
  unfold P8
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < u + 7 := by linarith
  positivity

lemma P8_pos {u : ℝ} (hlo : 0 < u) (hhi : u < 1) : 0 < P8 u := by
  unfold P8
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < u + 7 := by linarith
  have h3 : 0 < u + 1 := by linarith
  have h4 : 0 < u + 3 := by linarith
  positivity

/-- Two-line pigeonhole + `P₈` positivity lemma:
If 1,080 stabilizer overlaps `u_k` partition into 135 zero-sum 8-state bases,
satisfy `∑ u_k² = 1800`, and all `u_k < 1`, then `∑ P₈(u_k) > 0`! -/
lemma sum_P8_pos_of_lt_one
    (u : Fin 1080 → ℝ)
    (basis : Fin 135 → Fin 8 → Fin 1080)
    (hbi : ∀ k : Fin 1080, ∃ L : Fin 135, ∃ j : Fin 8, basis L j = k)
    (hbasis_zero : ∀ L : Fin 135, ∑ j : Fin 8, u (basis L j) = 0)
    (hsum_zero : ∑ k : Fin 1080, u k = 0)
    (hsum_sq : ∑ k : Fin 1080, (u k) ^ 2 = 1800)
    (hlt : ∀ k : Fin 1080, u k < 1) :
    0 < ∑ k : Fin 1080, P8 (u k) := by
  have hgt : ∀ k : Fin 1080, -7 < u k := by
    intro k
    obtain ⟨L, j0, rfl⟩ := hbi k
    have h0 := hbasis_zero L
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin 8 => u (basis L j)) (Finset.mem_univ j0)
    have hlt_rest : ∑ j ∈ Finset.univ.erase j0, u (basis L j) < 7 := by
      have hcard : ((Finset.univ.erase j0 : Finset (Fin 8)).card : ℝ) = 7 := by
        have : (Finset.univ.erase j0 : Finset (Fin 8)).card = 7 := by simp
        exact_mod_cast this
      have hne : (Finset.univ.erase j0 : Finset (Fin 8)).Nonempty := by
        rw [← Finset.card_pos]; simp
      have hlt_sum := Finset.sum_lt_sum_of_nonempty hne (fun j _ => hlt (basis L j))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hlt_sum
      exact hlt_sum
    linarith
  have hex : ∃ k0 : Fin 1080, 0 < u k0 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ k : Fin 1080, u k = 0 := by
      intro k
      by_contra hne
      have hneg : u k < 0 := lt_of_le_of_ne (hall k) hne
      have hsum_neg : ∑ j : Fin 1080, u j < 0 := by
        have hle := Finset.sum_lt_sum (fun j _ => hall j) ⟨k, Finset.mem_univ k, hneg⟩
        simpa using hle
      linarith
    have hsq0 : ∑ k : Fin 1080, (u k) ^ 2 = 0 := by simp [hzero]
    linarith
  obtain ⟨k0, hk0⟩ := hex
  have hnonneg : ∀ k : Fin 1080, 0 ≤ P8 (u k) := fun k => P8_nonneg (hgt k) (hlt k)
  have hpos : 0 < P8 (u k0) := P8_pos hk0 (hlt k0)
  have hlt_sum := Finset.sum_lt_sum (fun k _ => hnonneg k) ⟨k0, Finset.mem_univ k0, hpos⟩
  simpa using hlt_sum

end Stab3Purity
