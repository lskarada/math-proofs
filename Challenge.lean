-- CLAIM_SCOPE: PARTIAL_LEAF
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

namespace DxzUnitaryDecomp63

def blockIdx (a : Fin 3) (r : Fin 2) : Fin 6 :=
  ⟨2 * a.1 + r.1, by omega⟩

def IsBlockDiag2 (M : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  ∀ (a b : Fin 3) (r s : Fin 2), a ≠ b → M (blockIdx a r) (blockIdx b s) = 0

def IsBlockBistochastic2 (X : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  (∀ (a : Fin 3) (r s : Fin 2),
    ∑ b : Fin 3, X (blockIdx a r) (blockIdx b s) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r s) ∧
  (∀ (b : Fin 3) (r s : Fin 2),
    ∑ a : Fin 3, X (blockIdx a r) (blockIdx b s) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r s)

theorem dxz_unitary_decomp_6_3
    (U : Matrix (Fin 6) (Fin 6) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) :
    ∃ D X Z : Matrix (Fin 6) (Fin 6) ℂ,
      D ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      X ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      Z ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      IsBlockDiag2 D ∧
      IsBlockDiag2 Z ∧
      IsBlockBistochastic2 X ∧
      U = D * X * Z := by
  sorry

theorem dxz_unitary_decomp_6_3_normalized
    (U : Matrix (Fin 6) (Fin 6) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) :
    ∃ D X Z : Matrix (Fin 6) (Fin 6) ℂ,
      D ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      X ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      Z ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      IsBlockDiag2 D ∧
      IsBlockDiag2 Z ∧
      IsBlockBistochastic2 X ∧
      (∀ r s : Fin 2,
        Z (blockIdx 0 r) (blockIdx 0 s) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r s) ∧
      U = D * X * Z := by
  sorry

end DxzUnitaryDecomp63
