module

public import DxzUnitaryDecomp63.Defs
import DxzUnitaryDecomp63.Proof
import DxzUnitaryDecomp63.Normalization

@[expose] public section

namespace DxzUnitaryDecomp63

theorem dxz_unitary_decomp_6_3
    (U : Matrix (Fin 6) (Fin 6) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) :
    ∃ D X Z : Matrix (Fin 6) (Fin 6) ℂ,
      D ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      X ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      Z ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      IsBlockDiag2 D ∧
      IsBlockDiag2 Z ∧
      IsBlockBistochastic2 X ∧
      U = D * X * Z :=
  dxz_unitary_decomp_6_3_impl U hU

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
      U = D * X * Z :=
  dxz_unitary_decomp_6_3_normalized_impl U hU

end DxzUnitaryDecomp63
