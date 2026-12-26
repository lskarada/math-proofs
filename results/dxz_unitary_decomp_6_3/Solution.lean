module

public import DxzUnitaryDecomp63.Defs
import DxzUnitaryDecomp63.Proof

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

end DxzUnitaryDecomp63
