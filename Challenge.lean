-- CLAIM_SCOPE: PARTIAL_LEAF
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.Instances.Matrix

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

theorem theorem1_irreducible {k : ℕ}
    (V : Matrix (Fin k) (Fin k) ℝ) (α : Fin k → ℝ)
    (hV : IsIrreducibleNonzero V) (hα : ∀ i, 0 < α i)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) {s₁ : Fin k → ℝ}
    (hs₁_pos : ∀ j, 0 < s₁ j) (hs₁_lt : ∀ j, s₁ j < 1)
    (hs₁_fp : bpMap (weightedMatrix V α) t₁ s₁ = s₁) :
    (∀ i, minimalFixedPoint (weightedMatrix V α) t₂ i < s₁ i) ∧
    (∀ i, α i * minimalFixedPoint (weightedMatrix V α) t₂ i < α i * s₁ i) ∧
    (0 < k →
      ∑ i : Fin k, α i * minimalFixedPoint (weightedMatrix V α) t₂ i <
      ∑ i : Fin k, α i * s₁ i) ∧
    (∀ i, Tendsto (fun t => minimalFixedPoint (weightedMatrix V α) t i)
      atTop (𝓝 0)) := by
  sorry

theorem bipartite_LE_unique {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    (0 < y1 γ t ∧ y1 γ t < γ * t ∧ 0 < y2 γ t ∧ y2 γ t < t) ∧
    (y1 γ t * Real.exp (-y2 γ t) = γ * t * Real.exp (-t) ∧
     y2 γ t * Real.exp (-y1 γ t) = t * Real.exp (-γ * t)) ∧
    (∀ a b : ℝ, 0 < a → a < γ * t → 0 < b → b < t →
      a * Real.exp (-b) = γ * t * Real.exp (-t) →
      b * Real.exp (-a) = t * Real.exp (-γ * t) →
      a = y1 γ t ∧ b = y2 γ t) := by
  sorry

theorem bipartite_y_is_minimalFixedPoint {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    let M := weightedMatrix bipartiteV (bipartiteAlpha γ)
    let s : Fin 2 → ℝ := ![y1 γ t / (γ * t), y2 γ t / t]
    bpMap M t s = s ∧ s = minimalFixedPoint M t := by
  sorry

theorem y2_strictAntiOn {γ : ℝ} (hγ : 1 ≤ γ) :
    StrictAntiOn (fun t => y2 γ t) (Ioi (tGel γ)) := by
  sorry

theorem tendsto_y1Deriv_y2Deriv_tGel {γ : ℝ} (hγ : 1 ≤ γ) :
    Tendsto (fun t => y1Deriv γ t) (𝓝[>] (tGel γ))
      (𝓝 (γ * (Real.sqrt γ - 3) / (Real.sqrt γ + 1))) ∧
    Tendsto (fun t => y2Deriv γ t) (𝓝[>] (tGel γ))
      (𝓝 (-(3 * Real.sqrt γ - 1) / (Real.sqrt γ + 1))) := by
  sorry

theorem uCrit_spec :
    4 < uCrit ∧ uCrit < 5 ∧ HParam uCrit = 0 ∧
      ∀ v, 4 ≤ v → HParam v = 0 → v = uCrit := by
  sorry

theorem gammaCrit_bounds :
    (32 / 5 : ℝ) < gammaCrit ∧ gammaCrit < 75 / 11 ∧ gammaCrit < 9 := by
  sorry

theorem theorem2_regime1_strict_lt {γ : ℝ} (hγ1 : 1 ≤ γ) (hγ2 : γ < gammaCrit) :
    (∀ t, tGel γ < t → y1Deriv γ t < 0) ∧
    StrictAntiOn (fun t => y1 γ t) (Ioi (tGel γ)) := by
  sorry

theorem theorem2_regime1_critical :
    y1Deriv gammaCrit tCrit = 0 ∧
    (∀ t, tGel gammaCrit < t → t ≠ tCrit → y1Deriv gammaCrit t < 0) ∧
    StrictAntiOn (fun t => y1 gammaCrit t) (Ioi (tGel gammaCrit)) := by
  sorry

theorem theorem2_regime2 {γ : ℝ} (hγ1 : gammaCrit < γ) (hγ2 : γ < 9) :
    ∃ tMin tMax : ℝ,
      tGel γ < tMin ∧ tMin < tMax ∧ tMax < 1 ∧
      (∀ t, tGel γ < t → t < tMin → y1Deriv γ t < 0) ∧
      y1Deriv γ tMin = 0 ∧
      (∀ t, tMin < t → t < tMax → 0 < y1Deriv γ t) ∧
      y1Deriv γ tMax = 0 ∧
      (∀ t, tMax < t → y1Deriv γ t < 0) ∧
      StrictAntiOn (fun t => y1 γ t) (Ioc (tGel γ) tMin) ∧
      StrictMonoOn (fun t => y1 γ t) (Icc tMin tMax) ∧
      StrictAntiOn (fun t => y1 γ t) (Ici tMax) ∧
      ¬ AntitoneOn (fun t => y1 γ t) (Ioi (tGel γ)) := by
  sorry

theorem theorem2_regime3 {γ : ℝ} (hγ : 9 ≤ γ) :
    ∃ tMax : ℝ,
      tGel γ < tMax ∧ tMax < 1 ∧
      (∀ t, tGel γ < t → t < tMax → 0 < y1Deriv γ t) ∧
      y1Deriv γ tMax = 0 ∧
      (∀ t, tMax < t → y1Deriv γ t < 0) ∧
      StrictMonoOn (fun t => y1 γ t) (Ioc (tGel γ) tMax) ∧
      StrictAntiOn (fun t => y1 γ t) (Ici tMax) ∧
      ¬ AntitoneOn (fun t => y1 γ t) (Ioi (tGel γ)) := by
  sorry

theorem theorem2_complete_phase_diagram :
    (∀ γ, 1 ≤ γ → ∀ t, tGel γ < t → y1 γ t * y2 γ t < 1) ∧
    (∀ γ, 1 ≤ γ → StrictAntiOn (fun t => y2 γ t) (Ioi (tGel γ))) ∧
    (∀ γ, 1 ≤ γ →
      Tendsto (fun t => y1Deriv γ t) (𝓝[>] (tGel γ))
        (𝓝 (γ * (Real.sqrt γ - 3) / (Real.sqrt γ + 1))) ∧
      Tendsto (fun t => y2Deriv γ t) (𝓝[>] (tGel γ))
        (𝓝 (-(3 * Real.sqrt γ - 1) / (Real.sqrt γ + 1)))) ∧
    ((32 / 5 : ℝ) < gammaCrit ∧ gammaCrit < 75 / 11 ∧ gammaCrit < 9) ∧
    (∀ γ, 1 ≤ γ → γ ≤ gammaCrit → StrictAntiOn (fun t => y1 γ t) (Ioi (tGel γ))) ∧
    (∀ γ, gammaCrit < γ → γ < 9 →
      ∃ tMin tMax : ℝ, tGel γ < tMin ∧ tMin < tMax ∧ tMax < 1 ∧
        StrictAntiOn (fun t => y1 γ t) (Ioc (tGel γ) tMin) ∧
        StrictMonoOn (fun t => y1 γ t) (Icc tMin tMax) ∧
        StrictAntiOn (fun t => y1 γ t) (Ici tMax) ∧
        ¬ AntitoneOn (fun t => y1 γ t) (Ioi (tGel γ))) ∧
    (∀ γ, 9 ≤ γ →
      ∃ tMax : ℝ, tGel γ < tMax ∧ tMax < 1 ∧
        StrictMonoOn (fun t => y1 γ t) (Ioc (tGel γ) tMax) ∧
        StrictAntiOn (fun t => y1 γ t) (Ici tMax) ∧
        ¬ AntitoneOn (fun t => y1 γ t) (Ioi (tGel γ))) := by
  sorry

theorem lambert_critical_derivatives :
    (∃! u, criticalRoot u) ∧
    ∀ u, criticalRoot u →
      let T := (u ^ 2 - 3 * u + 1) / (u * (u - 2))
      let γ := u / T
      0 < γ ∧ 1 / Real.sqrt γ < T ∧
      (∀ t : ℝ, 1 / Real.sqrt γ < t →
        DifferentiableAt ℝ (y1 γ) t ∧
        DifferentiableAt ℝ (deriv (y1 γ)) t ∧
        DifferentiableAt ℝ (deriv (deriv (y1 γ))) t) ∧
      HasDerivAt (y1 γ) 0 T ∧ HasDerivAt (deriv (y1 γ)) 0 T ∧
      ∃ d : ℝ, d < 0 ∧ HasDerivAt (deriv (deriv (y1 γ))) d T := by
  sorry

/-- The complex eigenvalues test the two sides of the spectral threshold, including equality. -/
theorem lambert_spectral_dichotomy {k : ℕ}
    (V : Matrix (Fin k) (Fin k) ℝ) (α : Fin k → ℝ)
    (hV : ∀ i j, 0 ≤ V i j) (hne : ∃ a b, 0 < V a b)
    (hirr : ∀ i j, Relation.ReflTransGen (fun u v => 0 < V u v) i j)
    (hα : ∀ i, 0 < α i) {t : ℝ} (ht : 0 < t) :
    let M : Matrix (Fin k) (Fin k) ℝ := fun i j => V i j * α j
    let isEigen := fun z : ℂ => ∃ v : Fin k → ℂ, v ≠ 0 ∧
      ∀ i, (∑ j, (M i j : ℂ) * v j) = z * v i
    ((∀ z, isEigen z → t * ‖z‖ ≤ 1) → ∀ i, minimalFixedPoint M t i = 1) ∧
    ((∃ z, isEigen z ∧ 1 < t * ‖z‖) →
      ∀ i, 0 < minimalFixedPoint M t i ∧ minimalFixedPoint M t i < 1) := by
  sorry

/-- The Picard limit selects the unique positive solution in the closed spectral region. -/
theorem lambert_region_unique {k : ℕ}
    (V : Matrix (Fin k) (Fin k) ℝ) (α : Fin k → ℝ)
    (hV : ∀ i j, 0 ≤ V i j) (hne : ∃ a b, 0 < V a b)
    (hirr : ∀ i j, Relation.ReflTransGen (fun u v => 0 < V u v) i j)
    (hα : ∀ i, 0 < α i) {t : ℝ} (ht : 0 < t) :
    let A : (Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ := fun z i j => V i j * z j
    let s := minimalFixedPoint (A α) t
    let y := fun i => t * α i * s i
    let good := fun z : Fin k → ℝ =>
      (∀ i, 0 < z i) ∧
      (∀ i, z i * Real.exp (-(∑ j, V i j * z j)) =
        t * α i * Real.exp (-t * ∑ j, V i j * α j)) ∧
      spectralRadius ℂ ((A z).map Complex.ofReal) ≤ 1
    Tendsto (picardIter (A α) t) atTop (𝓝 s) ∧ good y ∧ ∀ z, good z → z = y := by
  sorry

end LambertEuler
