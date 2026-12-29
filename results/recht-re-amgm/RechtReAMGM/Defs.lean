module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

open Matrix BigOperators
open scoped ComplexOrder

namespace RechtReAMGM

/-- Ordered distinct-index sum `∑_{σ : Fin m ↪ Fin n} ∏_{k < m} A_{σ(k)}`. -/
noncomputable def distinctWordSum (m : ℕ) {d n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜 :=
  ∑ σ : Fin m ↪ Fin n, (List.ofFn fun k => A (σ k)).prod

/-- Real part of the Hermitian quadratic form `vᴴ M v` (equals `vᵀ M v` when `𝕜 = ℝ`). -/
noncomputable def qForm {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) : ℝ :=
  RCLike.re (star v ⬝ᵥ (M *ᵥ v))

end RechtReAMGM
