module

public import Lyons1406DppMixture.Defs
import Lyons1406DppMixture.Countable
import Lyons1406DppMixture.Kolmogorov
import Lyons1406DppMixture.Part1Counterexample
import Lyons1406DppMixture.Proof

@[expose] public section

open Matrix MvPolynomial MeasureTheory
open scoped ComplexOrder

namespace Lyons1406DppMixture

theorem exists_isDetProb {E : Type*} [Fintype E] [DecidableEq E]
    (K : Matrix E E ℂ) (hK0 : K.PosSemidef) (hK1 : (1 - K).PosSemidef) :
    ∃ p : Finset E → ℝ, IsDetProb K p :=
  exists_isDetProb_impl K hK0 hK1

theorem exists_isDetProbMeas {E : Type*} [DecidableEq E]
    (K : E → E → ℂ)
    (hK : ∀ F : Finset E,
      (Matrix.of fun i j : F => K i j).PosSemidef ∧
      (1 - Matrix.of fun i j : F => K i j).PosSemidef) :
    ∃ ν : Measure (E → Bool), IsDetProbMeas K ν :=
  exists_isDetProbMeas_impl K hK

theorem lyons_1406_dpp_mixture_not_determinantal :
    ∃ (U D : Matrix (Fin 4) (Fin 4) ℂ)
      (pD : Finset (Fin 4) → ℝ) (pH : Finset (Fin 4) → Finset (Fin 4) → ℝ),
      Uᴴ * U = 1 ∧ D.PosSemidef ∧ (1 - D).PosSemidef ∧
      IsDetProb D pD ∧
      (∀ K, IsDetProb (U * diagonal (fun k => if k ∈ K then (1 : ℂ) else 0) * Uᴴ) (pH K)) ∧
      ∀ Q : Matrix (Fin 4) (Fin 4) ℂ,
        ¬ IsDetProb Q (fun S => ∑ K : Finset (Fin 4), pD K * pH K S) :=
  lyons_1406_dpp_mixture_not_determinantal_impl

theorem lyons_1406_dpp_mixture_countable_not_determinantal :
    ∃ (b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2))
      (D : ℕ → ℕ → ℂ) (ν : Measure (ℕ → Bool))
      (pH : (ℕ → Bool) → Measure (ℕ → Bool)) (μ : Measure (ℕ → Bool)),
      (∀ J : Finset ℕ,
        (Matrix.of fun i j : J => D i j).PosSemidef ∧
        (1 - Matrix.of fun i j : J => D i j).PosSemidef) ∧
      IsDetProbMeas D ν ∧
      (∀ ω, IsDetProbMeas
        (fun e f => inner ℂ (lp.single 2 e (1 : ℂ))
          (((Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = b k}).topologicalClosure).starProjection
            (lp.single 2 f (1 : ℂ))))
        (pH ω)) ∧
      IsProbabilityMeasure μ ∧
      (∀ (F : Finset ℕ) (S : Finset F),
        (μ {σ | ∀ e : F, σ (e : ℕ) = decide (e ∈ S)}).toReal =
          ∫ ω, (pH ω {σ | ∀ e : F, σ (e : ℕ) = decide (e ∈ S)}).toReal ∂ν) ∧
      ∀ Q : ℕ → ℕ → ℂ, ¬ IsDetProbMeas Q μ :=
  lyons_1406_dpp_mixture_countable_not_determinantal_impl

theorem lyons_1406_dpp_mixture_strongly_rayleigh
    {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (U : Matrix E ι ℂ) (hU : Uᴴ * U = 1)
    (D : Matrix ι ι ℂ) (hD0 : D.PosSemidef) (hD1 : (1 - D).PosSemidef)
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
  lyons_1406_dpp_mixture_strongly_rayleigh_impl U hU D hD0 hD1 pD hpD pH hpH

theorem lyons_1406_sr_mixture_strongly_rayleigh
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
        (∑ S : Finset E with A ⊆ S, μ S) * (∑ S : Finset E with B ⊆ S, μ S)) :=
  lyons_1406_sr_mixture_strongly_rayleigh_impl U hU pI hpI pH hpH

theorem lyons_1406_dpp_mixture_countable_strongly_rayleigh
    {E ι : Type*} [Countable E] [DecidableEq E] [Countable ι] [DecidableEq ι]
    (v : ι → lp (fun _ : E => ℂ) 2) (hv : Orthonormal ℂ v)
    (D : ι → ι → ℂ)
    (hD : ∀ J : Finset ι,
      (Matrix.of fun i j : J => D i j).PosSemidef ∧
      (1 - Matrix.of fun i j : J => D i j).PosSemidef)
    (ν : Measure (ι → Bool)) (hν : IsDetProbMeas D ν)
    (pH : (ι → Bool) → Measure (E → Bool))
    (hpH : ∀ ω, IsDetProbMeas
      (fun e f => inner ℂ (lp.single 2 e (1 : ℂ))
        (((Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure).starProjection
          (lp.single 2 f (1 : ℂ))))
      (pH ω)) :
    ∃ μ : Measure (E → Bool),
      IsProbabilityMeasure μ ∧
      (∀ (F : Finset E) (S : Finset F),
        (μ {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal =
          ∫ ω, (pH ω {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal ∂ν) ∧
      (∀ F : Finset E,
        let μF : Finset F → ℝ := fun S => (μ {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal
        IsStronglyRayleigh μF ∧
        (∀ i j : F, i ≠ j → ∀ x : F → ℝ,
          eval x (genPoly μF) * eval x (pderiv i (pderiv j (genPoly μF))) ≤
            eval x (pderiv i (genPoly μF)) * eval x (pderiv j (genPoly μF)))) ∧
      (∀ A B : Finset E, Disjoint A B →
        (μ {σ | ∀ e ∈ A ∪ B, σ e = true}).toReal ≤
          (μ {σ | ∀ e ∈ A, σ e = true}).toReal * (μ {σ | ∀ e ∈ B, σ e = true}).toReal) :=
  lyons_1406_dpp_mixture_countable_strongly_rayleigh_impl v hv D hD ν hν pH hpH

theorem lyons_1406_sr_mixture_countable_strongly_rayleigh
    {E ι : Type*} [Countable E] [DecidableEq E] [Countable ι] [DecidableEq ι]
    (v : ι → lp (fun _ : E => ℂ) 2) (hv : Orthonormal ℂ v)
    (ν : Measure (ι → Bool)) [IsProbabilityMeasure ν]
    (hν : ∀ J : Finset ι,
      IsStronglyRayleigh (fun K : Finset J => (ν {ω | ∀ k : J, ω (k : ι) = decide (k ∈ K)}).toReal))
    (pH : (ι → Bool) → Measure (E → Bool))
    (hpH : ∀ ω, IsDetProbMeas
      (fun e f => inner ℂ (lp.single 2 e (1 : ℂ))
        (((Submodule.span ℂ {x | ∃ k, ω k = true ∧ x = v k}).topologicalClosure).starProjection
          (lp.single 2 f (1 : ℂ))))
      (pH ω)) :
    ∃ μ : Measure (E → Bool),
      IsProbabilityMeasure μ ∧
      (∀ (F : Finset E) (S : Finset F),
        (μ {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal =
          ∫ ω, (pH ω {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal ∂ν) ∧
      (∀ F : Finset E,
        let μF : Finset F → ℝ := fun S => (μ {σ | ∀ e : F, σ (e : E) = decide (e ∈ S)}).toReal
        IsStronglyRayleigh μF ∧
        (∀ i j : F, i ≠ j → ∀ x : F → ℝ,
          eval x (genPoly μF) * eval x (pderiv i (pderiv j (genPoly μF))) ≤
            eval x (pderiv i (genPoly μF)) * eval x (pderiv j (genPoly μF)))) ∧
      (∀ A B : Finset E, Disjoint A B →
        (μ {σ | ∀ e ∈ A ∪ B, σ e = true}).toReal ≤
          (μ {σ | ∀ e ∈ A, σ e = true}).toReal * (μ {σ | ∀ e ∈ B, σ e = true}).toReal) :=
  lyons_1406_sr_mixture_countable_strongly_rayleigh_impl v hv ν hν pH hpH

end Lyons1406DppMixture
