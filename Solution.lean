module

public import Alishahi2006SrMajorization.Defs
import Alishahi2006SrMajorization.Proof

@[expose] public section

namespace Alishahi2006SrMajorization

theorem alishahi_2006_sr_exists_roots {n : ℕ} (p : Finset (Fin n) → ℝ)
    (hp : IsStronglyRayleigh p) :
    ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) ∧
      diagKernelPoly p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) :=
  alishahi_2006_sr_exists_roots_impl p hp

theorem alishahi_2006_sr_levelwise_majorization {n : ℕ} (p : Finset (Fin n) → ℝ)
    (hp : IsStronglyRayleigh p) (lam : Fin n → ℝ)
    (hlam : diagKernelPoly p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) (k : ℕ) :
    Majorizes
      (fun A : {A : Finset (Fin n) // A.card = k} =>
        (∏ i ∈ A.1, lam i) * (∏ i ∈ A.1ᶜ, (1 - lam i)))
      (fun A : {A : Finset (Fin n) // A.card = k} => p A.1) :=
  alishahi_2006_sr_levelwise_majorization_impl p hp lam hlam k

theorem alishahi_2006_sr_majorization {n : ℕ} (p : Finset (Fin n) → ℝ)
    (hp : IsStronglyRayleigh p) (lam : Fin n → ℝ)
    (hlam : diagKernelPoly p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) :
    Majorizes (fun A : Finset (Fin n) => (∏ i ∈ A, lam i) * (∏ i ∈ Aᶜ, (1 - lam i))) p :=
  alishahi_2006_sr_majorization_impl p hp lam hlam

end Alishahi2006SrMajorization
