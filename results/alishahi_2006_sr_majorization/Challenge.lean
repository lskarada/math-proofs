-- CLAIM_SCOPE: FULL_OPEN_PROBLEM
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

theorem alishahi_2006_sr_exists_roots {n : ℕ} (p : Finset (Fin n) → ℝ)
    (hp : IsStronglyRayleigh p) :
    ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) ∧
      diagKernelPoly p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) := by
  sorry

theorem alishahi_2006_sr_levelwise_majorization {n : ℕ} (p : Finset (Fin n) → ℝ)
    (hp : IsStronglyRayleigh p) (lam : Fin n → ℝ)
    (hlam : diagKernelPoly p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) (k : ℕ) :
    Majorizes
      (fun A : {A : Finset (Fin n) // A.card = k} =>
        (∏ i ∈ A.1, lam i) * (∏ i ∈ A.1ᶜ, (1 - lam i)))
      (fun A : {A : Finset (Fin n) // A.card = k} => p A.1) := by
  sorry

theorem alishahi_2006_sr_majorization {n : ℕ} (p : Finset (Fin n) → ℝ)
    (hp : IsStronglyRayleigh p) (lam : Fin n → ℝ)
    (hlam : diagKernelPoly p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) :
    Majorizes (fun A : Finset (Fin n) => (∏ i ∈ A, lam i) * (∏ i ∈ Aᶜ, (1 - lam i))) p := by
  sorry

end Alishahi2006SrMajorization
