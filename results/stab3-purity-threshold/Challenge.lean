-- CLAIM_SCOPE: PARTIAL_LEAF
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Stab3Purity

/-- Single-qubit Pauli matrices `I, X, Y, Z` indexed by `Fin 4`. -/
def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨3, _⟩ => !![1, 0; 0, -1]

/-- Three-qubit tensor-product Pauli operator `P_a ⊗ P_b ⊗ P_c` on `ℂ⁸`. -/
def pauli3 (a b c : Fin 4) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j =>
    pauli1 a ⟨i.1 / 4, by omega⟩ ⟨j.1 / 4, by omega⟩ *
    pauli1 b ⟨(i.1 / 2) % 2, by omega⟩ ⟨(j.1 / 2) % 2, by omega⟩ *
    pauli1 c ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩

/-- Signed three-qubit Pauli operator `± (P_a ⊗ P_b ⊗ P_c)`. -/
def signedPauli3 (s : Bool) (a b c : Fin 4) : Matrix (Fin 8) (Fin 8) ℂ :=
  (if s then (1 : ℂ) else -1) • pauli3 a b c

/-- Pure three-qubit stabilizer states `|ψ⟩⟨ψ| = (1/8)(I + g₁)(I + g₂)(I + g₃)`
for pairwise commuting signed three-qubit Pauli operators `g₁, g₂, g₃` with trace `1`. -/
def StabilizerStates3 : Set (Matrix (Fin 8) (Fin 8) ℂ) :=
  { ρ | ∃ (s₁ s₂ s₃ : Bool) (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : Fin 4),
      let g₁ := signedPauli3 s₁ a₁ b₁ c₁
      let g₂ := signedPauli3 s₂ a₂ b₂ c₂
      let g₃ := signedPauli3 s₃ a₃ b₃ c₃
      g₁ * g₂ = g₂ * g₁ ∧ g₁ * g₃ = g₃ * g₁ ∧ g₂ * g₃ = g₃ * g₂ ∧
      ρ = ((1 / 8 : ℂ) • ((1 + g₁) * (1 + g₂) * (1 + g₃))) ∧
      ρ.trace = 1 }

/-- Main Theorem (Open Quantum Problem E29 / PRX Quantum 2026 Conjecture 1 for `n = 3`):
Every three-qubit density matrix `ρ` with purity `Tr(ρ²) ≤ 2/15` lies in the three-qubit
stabilizer polytope `STAB₃ = conv(StabilizerStates3)`. -/
theorem stab3_purity_threshold (ρ : Matrix (Fin 8) (Fin 8) ℂ)
    (hpsd : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hpurity : (ρ * ρ).trace.re ≤ 2 / 15) :
    ρ ∈ convexHull ℝ StabilizerStates3 := by
  sorry

/-- Sharpness Theorem: the purity threshold `2/15` is tight; for every `ε > 0` there exists
a three-qubit density matrix `ρ` with `Tr(ρ²) ≤ 2/15 + ε` outside `STAB₃`. -/
theorem stab3_purity_threshold_sharp :
    ∀ ε : ℝ, 0 < ε →
      ∃ ρ : Matrix (Fin 8) (Fin 8) ℂ,
        ρ.PosSemidef ∧ ρ.trace = 1 ∧
        (ρ * ρ).trace.re ≤ 2 / 15 + ε ∧
        ρ ∉ convexHull ℝ StabilizerStates3 := by
  sorry

end Stab3Purity
