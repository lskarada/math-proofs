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

end DxzUnitaryDecomp63
