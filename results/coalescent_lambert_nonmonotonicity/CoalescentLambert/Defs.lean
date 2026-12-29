module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

open Real Filter Set
open scoped Topology BigOperators

namespace LambertEuler

/-- Multitype Poisson branching-process extinction fixed-point map
`φ_i(t, s) = exp(-t * ∑ j, M i j * (1 - s j))`. -/
noncomputable def bpMap {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (s : Fin k → ℝ) :
    Fin k → ℝ :=
  fun i => Real.exp (-t * ∑ j : Fin k, M i j * (1 - s j))

/-- Entrywise nonnegativity of a real square matrix. -/
def IsNonnegMatrix {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ i j : Fin k, 0 ≤ M i j

/-- Nonnegative irreducible nonzero matrix: entrywise nonnegative, possessing at least one
strictly positive entry, and strongly connected in its directed support graph. -/
def IsIrreducibleNonzero {k : ℕ} (V : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  IsNonnegMatrix V ∧
  (∃ a b : Fin k, 0 < V a b) ∧
  (∀ i j : Fin k, Relation.ReflTransGen (fun u v => 0 < V u v) i j)

/-- Weighted branching mean matrix `M = V * diag(α)`, i.e. `M i j = V i j * α j`. -/
def weightedMatrix {k : ℕ} (V : Matrix (Fin k) (Fin k) ℝ) (α : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j => V i j * α j

/-- Monotone Picard iterates starting from `0`: `x^(0) = 0`, `x^(n+1) = φ(t, x^(n))`. -/
noncomputable def picardIter {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) :
    ℕ → (Fin k → ℝ)
  | 0 => fun _ => 0
  | n + 1 => bpMap M t (picardIter M t n)

/-- Minimal fixed point of `bpMap M t` in `[0, 1]^k`, defined coordinatewise as the
limit of the monotone Picard iterates starting from `0`. -/
noncomputable def minimalFixedPoint {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) :
    Fin k → ℝ :=
  fun i => Classical.epsilon (fun x : ℝ =>
    Tendsto (fun n : ℕ => picardIter M t n i) atTop (𝓝 x))

/-- Gelation time `T_gel(γ) = 1 / √γ` for the bipartite kernel `V = [[0,1],[1,0]]`,
`α = (γ, 1)`. -/
noncomputable def tGel (γ : ℝ) : ℝ := 1 / Real.sqrt γ

/-- Reduced 1D fixed-point map `ψ_t(y) = t * exp(γ * t * (exp(y - t) - 1))`. -/
noncomputable def psi (γ t y : ℝ) : ℝ :=
  t * Real.exp (γ * t * (Real.exp (y - t) - 1))

/-- Reduced root-finding function `g_t(y) = ψ_t(y) - y`. -/
noncomputable def gFun (γ t y : ℝ) : ℝ :=
  psi γ t y - y

/-- Unique post-gelation coordinate `y₂(γ, t) ∈ (0, t)` for `γ > 0` and `t > 1/√γ`
(and `0` outside). -/
noncomputable def y2 (γ t : ℝ) : ℝ :=
  if 0 < γ ∧ tGel γ < t then
    Classical.epsilon (fun y : ℝ => 0 < y ∧ y < t ∧ gFun γ t y = 0)
  else 0

/-- Unique post-gelation coordinate `y₁(γ, t) = γ * t * exp(y₂(γ, t) - t)`. -/
noncomputable def y1 (γ t : ℝ) : ℝ :=
  γ * t * Real.exp (y2 γ t - t)

/-- Explicit analytic formula for `y₁'(t)`. -/
noncomputable def y1Deriv (γ t : ℝ) : ℝ :=
  (y1 γ t / (t * (1 - y1 γ t * y2 γ t))) * ((1 - t) + y2 γ t * (1 - γ * t))

/-- Explicit analytic formula for `y₂'(t)`. -/
noncomputable def y2Deriv (γ t : ℝ) : ℝ :=
  (y2 γ t / (t * (1 - y1 γ t * y2 γ t))) * ((1 - γ * t) + y1 γ t * (1 - t))

/-- `2 × 2` bipartite interaction matrix `V = [[0, 1], [1, 0]]`. -/
def bipartiteV : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 1], ![1, 0]]

/-- Bipartite mass-ratio vector `α = (γ, 1)`. -/
def bipartiteAlpha (γ : ℝ) : Fin 2 → ℝ :=
  ![γ, 1]

/-- Critical-point time parametrization `t(u) = (u^2 - 3u + 1) / (u (u - 2))`. -/
noncomputable def tParam (u : ℝ) : ℝ :=
  (u ^ 2 - 3 * u + 1) / (u * (u - 2))

/-- Critical-point ratio parametrization `γ(u) = u^2 (u - 2) / (u^2 - 3u + 1)`. -/
noncomputable def gammaParam (u : ℝ) : ℝ :=
  u ^ 2 * (u - 2) / (u ^ 2 - 3 * u + 1)

/-- Explicit 1-variable reduction
`HParam(u) = u (1 - exp(-(u - 3)/(u - 2))) - log(u^2 - 3u + 1)`. -/
noncomputable def HParam (u : ℝ) : ℝ :=
  u * (1 - Real.exp (-((u - 3) / (u - 2)))) - Real.log (u ^ 2 - 3 * u + 1)

/-- Unique root `u_c ∈ (4, 5)` of `HParam(u) = 0`. -/
noncomputable def uCrit : ℝ :=
  Classical.epsilon (fun u : ℝ => 4 < u ∧ u < 5 ∧ HParam u = 0)

/-- Exact critical ratio `γ_c = γ(u_c) ∈ (32/5, 75/11) ⊂ (6.4, 9)`. -/
noncomputable def gammaCrit : ℝ := gammaParam uCrit

/-- Critical horizontal inflection point `t_c = t(u_c) ∈ (1/√γ_c, 1)`. -/
noncomputable def tCrit : ℝ := tParam uCrit

/-- The unique critical parameter in the interval (4,5). -/
def criticalRoot (u : ℝ) : Prop :=
  4 < u ∧ u < 5 ∧
    u * (1 - Real.exp (-((u - 3) / (u - 2)))) = Real.log (u ^ 2 - 3 * u + 1)

end LambertEuler
