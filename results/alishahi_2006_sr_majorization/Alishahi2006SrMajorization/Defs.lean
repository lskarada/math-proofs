module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace Alishahi2006SrMajorization

def IsStronglyRayleigh {n : ℕ} (p : Finset (Fin n) → ℝ) : Prop :=
  (∀ A, 0 ≤ p A) ∧
  (∑ A : Finset (Fin n), p A = 1) ∧
  ∀ z : Fin n → ℂ, (∀ i, 0 < (z i).im) →
    (∑ A : Finset (Fin n), (p A : ℂ) * ∏ i ∈ A, z i) ≠ 0

noncomputable def diagKernelPoly {n : ℕ} (p : Finset (Fin n) → ℝ) : Polynomial ℝ :=
  ∑ S : Finset (Fin n),
    Polynomial.C (((-1 : ℝ) ^ S.card) * ∑ A : Finset (Fin n) with S ⊆ A, p A) *
      Polynomial.X ^ Sᶜ.card

def Majorizes {α : Type*} [Fintype α] (y x : α → ℝ) : Prop :=
  (∑ a, x a = ∑ a, y a) ∧
  ∀ S : Finset α, ∃ T : Finset α, T.card = S.card ∧ ∑ a ∈ S, x a ≤ ∑ a ∈ T, y a

end Alishahi2006SrMajorization
