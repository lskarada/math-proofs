-- CLAIM_SCOPE: FULL_OPEN_PROBLEM
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open Matrix MvPolynomial MeasureTheory
open scoped ComplexOrder

namespace Lyons1406DppMixture

/-- `p` is the determinantal probability measure on `2^E` with kernel matrix `K`:
`p ≥ 0` and `ℙ[R ⊆ S] = det(K_{R,R})` for every subset `R ⊆ E`. -/
def IsDetProb {E : Type*} [Fintype E] [DecidableEq E]
    (K : Matrix E E ℂ) (p : Finset E → ℝ) : Prop :=
  (∀ S, 0 ≤ p S) ∧
  ∀ R : Finset E,
    (∑ S : Finset E with R ⊆ S, (p S : ℂ)) =
      (K.submatrix (fun i : R => (i : E)) (fun j : R => (j : E))).det

/-- Multiaffine generating polynomial `g_μ(X) = ∑_{S ⊆ E} μ(S) ∏_{e ∈ S} X_e ∈ ℝ[X_e]`. -/
noncomputable def genPoly {E : Type*} [Fintype E] (μ : Finset E → ℝ) : MvPolynomial E ℝ :=
  ∑ S : Finset E, C (μ S) * ∏ e ∈ S, X e

/-- A probability measure `μ` on `2^E` is Strongly Rayleigh (real stable) if `μ ≥ 0`,
`∑ μ = 1`, and `g_μ(z) ≠ 0` whenever `Im(z_e) > 0` for all `e ∈ E`. -/
def IsStronglyRayleigh {E : Type*} [Fintype E] (μ : Finset E → ℝ) : Prop :=
  (∀ S, 0 ≤ μ S) ∧ (∑ S : Finset E, μ S = 1) ∧
  ∀ z : E → ℂ, (∀ e, 0 < (z e).im) → aeval z (genPoly μ) ≠ 0

/-- `ν` is the determinantal probability measure on `2^E` (`E → Bool`) with kernel `K`:
`ν` is a probability measure and `ν({σ | R ⊆ σ}) = det(K_{R,R})` for every finite `R ⊆ E`. -/
def IsDetProbMeas {E : Type*} [DecidableEq E]
    (K : E → E → ℂ) (ν : Measure (E → Bool)) : Prop :=
  IsProbabilityMeasure ν ∧
  ∀ R : Finset E,
    ((ν {σ | ∀ e ∈ R, σ e = true}).toReal : ℂ) =
      (Matrix.of fun i j : R => K i j).det

/-- Existence of finite determinantal probability measures for every `0 ≤ K ≤ I`. -/
theorem exists_isDetProb {E : Type*} [Fintype E] [DecidableEq E]
    (K : Matrix E E ℂ) (hK0 : K.PosSemidef) (hK1 : (1 - K).PosSemidef) :
    ∃ p : Finset E → ℝ, IsDetProb K p := by
  sorry

/-- Existence of determinantal probability measures on countable `E` for every Hermitian
positive contraction `0 ≤ K ≤ I` on `ℓ²(E)` (via Kolmogorov extension). -/
theorem exists_isDetProbMeas {E : Type*} [DecidableEq E]
    (K : E → E → ℂ)
    (hK : ∀ F : Finset E,
      (Matrix.of fun i j : F => K i j).PosSemidef ∧
      (1 - Matrix.of fun i j : F => K i j).PosSemidef) :
    ∃ ν : Measure (E → Bool), IsDetProbMeas K ν := by
  sorry

/-- Part 1 (Finite, Lyons ICM 2014, §2.5, `arXiv:1406.2707`):
A determinantal mixture `μ = 𝔼_{K ~ P^D}[P^{H_K}]` of projection DPPs along an orthonormal
basis of `ℓ²(Fin 4)` need NOT be determinantal — in fact there exists an exact rational
witness `(U, D)` whose mixture admits NO kernel matrix `Q ∈ M_4(ℂ)` (Hermitian or not). -/
theorem lyons_1406_dpp_mixture_not_determinantal :
    ∃ (U D : Matrix (Fin 4) (Fin 4) ℂ)
      (pD : Finset (Fin 4) → ℝ) (pH : Finset (Fin 4) → Finset (Fin 4) → ℝ),
      Uᴴ * U = 1 ∧ D.PosSemidef ∧ (1 - D).PosSemidef ∧
      IsDetProb D pD ∧
      (∀ K, IsDetProb (U * diagonal (fun k => if k ∈ K then (1 : ℂ) else 0) * Uᴴ) (pH K)) ∧
      ∀ Q : Matrix (Fin 4) (Fin 4) ℂ,
        ¬ IsDetProb Q (fun S => ∑ K : Finset (Fin 4), pD K * pH K S) := by
  sorry

/-- Part 1 (Countably Infinite `E = ℕ`, Lyons ICM 2014, §2.5):
There exist a complete orthonormal basis `b` of `ℓ²(ℕ)`, a Hermitian positive contraction
`0 ≤ D ≤ I` on `ℓ²(ℕ)`, and the resulting determinantal mixture `μ = 𝔼_{I ~ P^D}[P^{H_I}]`
on `2^ℕ` such that NO kernel `Q : ℕ → ℕ → ℂ` (Hermitian or not) satisfies `IsDetProbMeas Q μ`. -/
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
      ∀ Q : ℕ → ℕ → ℂ, ¬ IsDetProbMeas Q μ := by
  sorry

/-- Part 2 (Finite, Lyons ICM 2014, §2.5):
For finite `E, ι`, orthonormal columns `U` (`Uᴴ * U = 1`), `0 ≤ D ≤ I`, `pD = P^D`, and
projection DPPs `pH K`, the mixture `μ = 𝔼[P^{H_K}]` is Strongly Rayleigh, satisfies
Brändén's differential inequality for all `x ∈ ℝ^E`, and has negative correlations. -/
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
        (∑ S : Finset E with A ⊆ S, μ S) * (∑ S : Finset E with B ⊆ S, μ S)) := by
  sorry

/-- Part 2 Generalization (Finite): same conclusions whenever the mixing law `pI` on `2^ι`
is any Strongly Rayleigh probability measure. -/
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
        (∑ S : Finset E with A ⊆ S, μ S) * (∑ S : Finset E with B ⊆ S, μ S)) := by
  sorry

/-- Part 2 (Countable `E, ι`, Lyons ICM 2014, §2.5, `arXiv:1406.2707`):
For at most countable `E, ι`, any orthonormal family `v` in `ℓ²(E)` (covering any orthonormal
basis), Hermitian positive contraction `0 ≤ D ≤ I` on `ℓ²(ι)`, determinantal measure
`ν = P^D` on `2^ι`, and projection DPPs `pH ω = P^{H_ω}` onto `H_ω = cl(span {v_k : ω_k = 1})`,
the mixture probability measure `μ = 𝔼_{ω ~ ν}[P^{H_ω}]` on `2^E` exists, has Strongly Rayleigh
finite-window marginals `μ|_F` satisfying Brändén's differential inequality on every finite
`F ⊆ E`, and has negative correlations for all finite disjoint `A, B ⊆ E`. -/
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
          (μ {σ | ∀ e ∈ A, σ e = true}).toReal * (μ {σ | ∀ e ∈ B, σ e = true}).toReal) := by
  sorry

/-- Part 2 Generalization (Countable `E, ι`): same conclusions whenever the mixing law `ν` on
`2^ι` is any probability measure whose finite-window marginals are Strongly Rayleigh. -/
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
          (μ {σ | ∀ e ∈ A, σ e = true}).toReal * (μ {σ | ∀ e ∈ B, σ e = true}).toReal) := by
  sorry

end Lyons1406DppMixture
