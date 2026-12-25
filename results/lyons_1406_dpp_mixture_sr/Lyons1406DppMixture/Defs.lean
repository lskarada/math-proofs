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

end Lyons1406DppMixture
