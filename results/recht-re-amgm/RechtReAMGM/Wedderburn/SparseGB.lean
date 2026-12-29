module

public import RechtReAMGM.Wedderburn.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
open Matrix BigOperators Finset
open scoped ComplexOrder

namespace RechtReAMGM

def basisSparse_GB_b0 : Fin 4 → Fin 4 → List (Fin 51 × List NP)
  | ⟨0, _⟩, ⟨0, _⟩ => [(f51 0, [(0, 0), (0, 0), (1, 0)]), (f51 1, [(0, 0), (0, 0), (0, 1)])]
  | ⟨0, _⟩, ⟨1, _⟩ => [(f51 0, [(0, 0), (0, 0), (0, 2)]), (f51 1, [(0, 0), (0, 0), (4, 0)]), (f51 3, [(0, 0), (0, 0), (0, 2)])]
  | ⟨0, _⟩, ⟨2, _⟩ => [(f51 0, [(0, 0), (0, 2)]), (f51 1, [(0, 0), (2, 0)]), (f51 2, [(0, 0), (0, 0), (2, 0)]), (f51 5, [(0, 0), (0, 0), (0, 2)])]
  | ⟨0, _⟩, ⟨3, _⟩ => [(f51 0, [(0, 0), (2, 0), (0, 2)]), (f51 1, [(0, 0), (0, 2), (2, 0)]), (f51 2, [(0, 0), (0, 0), (0, 2)]), (f51 3, [(0, 0), (0, 0), (2, 0)]), (f51 5, [(0, 0), (0, 0), (2, 0)]), (f51 7, [(0, 0), (0, 0), (0, 2)])]
  | ⟨1, _⟩, ⟨1, _⟩ => [(f51 0, [(0, 0), (0, 0), (1, 0)]), (f51 1, [(0, 0), (0, 0), (0, 3)]), (f51 3, [(0, 0), (0, 0), (3, 0)]), (f51 7, [(0, 0), (0, 0), (0, 1)])]
  | ⟨1, _⟩, ⟨2, _⟩ => [(f51 0, [(0, 0), (2, 0)]), (f51 1, [(0, 0), (0, 4)]), (f51 2, [(0, 0), (0, 0), (0, 2)]), (f51 3, [(0, 0), (2, 0)]), (f51 5, [(0, 0), (0, 0), (4, 0)]), (f51 14, [(0, 0), (0, 0), (0, 2)])]
  | ⟨1, _⟩, ⟨3, _⟩ => [(f51 0, [(0, 0), (0, 2), (2, 0)]), (f51 1, [(0, 0), (4, 0), (0, 4)]), (f51 2, [(0, 0), (0, 0), (2, 0)]), (f51 3, [(0, 0), (0, 2)]), (f51 5, [(0, 0), (0, 0), (0, 4)]), (f51 7, [(0, 0), (0, 0), (4, 0)]), (f51 14, [(0, 0), (0, 0), (2, 0)]), (f51 18, [(0, 0), (0, 0), (0, 2)])]
  | ⟨2, _⟩, ⟨2, _⟩ => [(f51 0, [(1, 0)]), (f51 1, [(0, 1)]), (f51 2, [(0, 0), (0, 2)]), (f51 5, [(0, 0), (2, 0)]), (f51 11, [(0, 0), (0, 0), (1, 0)]), (f51 34, [(0, 0), (0, 0), (0, 1)])]
  | ⟨2, _⟩, ⟨3, _⟩ => [(f51 0, [(0, 2), (2, 0)]), (f51 1, [(2, 0), (0, 2)]), (f51 2, [(0, 0), (4, 0), (0, 2)]), (f51 3, [(0, 0), (0, 2)]), (f51 5, [(0, 0), (0, 4), (2, 0)]), (f51 7, [(0, 0), (2, 0)]), (f51 11, [(0, 0), (0, 0), (0, 2)]), (f51 14, [(0, 0), (0, 0), (2, 0)]), (f51 34, [(0, 0), (0, 0), (2, 0)]), (f51 44, [(0, 0), (0, 0), (0, 2)])]
  | ⟨3, _⟩, ⟨3, _⟩ => [(f51 0, [(1, 0), (0, 2), (1, 0)]), (f51 1, [(0, 1), (2, 0), (0, 1)]), (f51 2, [(0, 0), (0, 2), (2, 0)]), (f51 3, [(0, 0), (2, 0), (0, 2)]), (f51 5, [(0, 0), (2, 0), (0, 2)]), (f51 7, [(0, 0), (0, 2), (2, 0)]), (f51 11, [(0, 0), (0, 0), (1, 0)]), (f51 14, [(0, 0), (0, 0), (0, 2)]), (f51 18, [(0, 0), (0, 0), (1, 0)]), (f51 34, [(0, 0), (0, 0), (0, 1)]), (f51 44, [(0, 0), (0, 0), (2, 0)]), (f51 50, [(0, 0), (0, 0), (0, 1)])]
  | _, _ => []

private theorem basis_GB_b0_0_0_ok : vec51EqOpt (accumBlock51 monSnB0 TSnB0 (symUnitMat 4 ⟨0, by omega⟩ ⟨0, by omega⟩) peel0 (midB 0)) (sparseToVec51 (basisSparse_GB_b0 ⟨0, by omega⟩ ⟨0, by omega⟩)) = true := rfl
private theorem basis_GB_b0_0_1_ok : vec51EqOpt (accumBlock51 monSnB0 TSnB0 (symUnitMat 4 ⟨0, by omega⟩ ⟨1, by omega⟩) peel0 (midB 0)) (sparseToVec51 (basisSparse_GB_b0 ⟨0, by omega⟩ ⟨1, by omega⟩)) = true := rfl
private theorem basis_GB_b0_0_2_ok : vec51EqOpt (accumBlock51 monSnB0 TSnB0 (symUnitMat 4 ⟨0, by omega⟩ ⟨2, by omega⟩) peel0 (midB 0)) (sparseToVec51 (basisSparse_GB_b0 ⟨0, by omega⟩ ⟨2, by omega⟩)) = true := rfl
private theorem basis_GB_b0_0_3_ok : vec51EqOpt (accumBlock51 monSnB0 TSnB0 (symUnitMat 4 ⟨0, by omega⟩ ⟨3, by omega⟩) peel0 (midB 0)) (sparseToVec51 (basisSparse_GB_b0 ⟨0, by omega⟩ ⟨3, by omega⟩)) = true := rfl
private theorem basis_GB_b0_1_1_ok : vec51EqOpt (accumBlock51 monSnB0 TSnB0 (symUnitMat 4 ⟨1, by omega⟩ ⟨1, by omega⟩) peel0 (midB 0)) (sparseToVec51 (basisSparse_GB_b0 ⟨1, by omega⟩ ⟨1, by omega⟩)) = true := rfl
private theorem basis_GB_b0_1_2_ok : vec51EqOpt (accumBlock51 monSnB0 TSnB0 (symUnitMat 4 ⟨1, by omega⟩ ⟨2, by omega⟩) peel0 (midB 0)) (sparseToVec51 (basisSparse_GB_b0 ⟨1, by omega⟩ ⟨2, by omega⟩)) = true := rfl
private theorem basis_GB_b0_1_3_ok : vec51EqOpt (accumBlock51 monSnB0 TSnB0 (symUnitMat 4 ⟨1, by omega⟩ ⟨3, by omega⟩) peel0 (midB 0)) (sparseToVec51 (basisSparse_GB_b0 ⟨1, by omega⟩ ⟨3, by omega⟩)) = true := rfl
private theorem basis_GB_b0_2_2_ok : vec51EqOpt (accumBlock51 monSnB0 TSnB0 (symUnitMat 4 ⟨2, by omega⟩ ⟨2, by omega⟩) peel0 (midB 0)) (sparseToVec51 (basisSparse_GB_b0 ⟨2, by omega⟩ ⟨2, by omega⟩)) = true := rfl
private theorem basis_GB_b0_2_3_ok : vec51EqOpt (accumBlock51 monSnB0 TSnB0 (symUnitMat 4 ⟨2, by omega⟩ ⟨3, by omega⟩) peel0 (midB 0)) (sparseToVec51 (basisSparse_GB_b0 ⟨2, by omega⟩ ⟨3, by omega⟩)) = true := rfl
private theorem basis_GB_b0_3_3_ok : vec51EqOpt (accumBlock51 monSnB0 TSnB0 (symUnitMat 4 ⟨3, by omega⟩ ⟨3, by omega⟩) peel0 (midB 0)) (sparseToVec51 (basisSparse_GB_b0 ⟨3, by omega⟩ ⟨3, by omega⟩)) = true := rfl

lemma basisSparse_GB_b0_ok (r s : Fin 4) (hrs : r ≤ s) :
    vec51EqOpt (accumBlock51 monSnB0 TSnB0 (symUnitMat 4 r s) peel0 (midB 0)) (sparseToVec51 (basisSparse_GB_b0 r s)) = true := by
  rcases r with ⟨rv, hrv⟩; rcases s with ⟨sv, hsv⟩
  have hle : rv ≤ sv := hrs
  match rv, sv, hrv, hsv, hle with
  | 0, 0, _, _, _ => exact basis_GB_b0_0_0_ok
  | 0, 1, _, _, _ => exact basis_GB_b0_0_1_ok
  | 0, 2, _, _, _ => exact basis_GB_b0_0_2_ok
  | 0, 3, _, _, _ => exact basis_GB_b0_0_3_ok
  | 1, 0, _, _, hle => omega
  | 1, 1, _, _, _ => exact basis_GB_b0_1_1_ok
  | 1, 2, _, _, _ => exact basis_GB_b0_1_2_ok
  | 1, 3, _, _, _ => exact basis_GB_b0_1_3_ok
  | 2, 0, _, _, hle => omega
  | 2, 1, _, _, hle => omega
  | 2, 2, _, _, _ => exact basis_GB_b0_2_2_ok
  | 2, 3, _, _, _ => exact basis_GB_b0_2_3_ok
  | 3, 0, _, _, hle => omega
  | 3, 1, _, _, hle => omega
  | 3, 2, _, _, hle => omega
  | 3, 3, _, _, _ => exact basis_GB_b0_3_3_ok
  | _ + 4, _, hrv, _, _ => omega
  | _, _ + 4, _, hsv, _ => omega

def basisSparse_GB_b1 : Fin 4 → Fin 4 → List (Fin 51 × List NP)
  | ⟨0, _⟩, ⟨0, _⟩ => [(f51 2, [(0, 0), (0, 0), (4, 0)]), (f51 3, [(0, 0), (0, 4)]), (f51 6, [(0, 0), (0, 0), (0, 4)]), (f51 7, [(0, 0), (4, 0)])]
  | ⟨0, _⟩, ⟨1, _⟩ => [(f51 4, [(0, 0), (0, 0), (8, 0)]), (f51 5, [(0, 0), (0, 8)]), (f51 10, [(0, 0), (0, 0), (0, 8)]), (f51 14, [(0, 0), (8, 0)])]
  | ⟨0, _⟩, ⟨2, _⟩ => [(f51 4, [(0, 0), (0, 0), (0, 8)]), (f51 5, [(0, 0), (8, 0), (4, 0)]), (f51 6, [(0, 0), (0, 0), (4, 0)]), (f51 7, [(0, 0), (0, 8)]), (f51 10, [(0, 0), (0, 0), (8, 0)]), (f51 14, [(0, 0), (0, 8)]), (f51 15, [(0, 0), (0, 0), (0, 4)]), (f51 17, [(0, 0), (0, 0), (0, 4)]), (f51 18, [(0, 0), (8, 0)])]
  | ⟨0, _⟩, ⟨3, _⟩ => [(f51 5, [(0, 0), (0, 0), (4, 0)]), (f51 6, [(0, 0), (0, 0), (0, 4)]), (f51 15, [(0, 0), (0, 0), (0, 4)]), (f51 17, [(0, 0), (0, 0), (4, 0)])]
  | ⟨1, _⟩, ⟨1, _⟩ => [(f51 8, [(0, 0), (0, 0), (4, 0)]), (f51 11, [(0, 0), (0, 4)]), (f51 23, [(0, 0), (0, 0), (0, 4)]), (f51 34, [(0, 0), (4, 0)])]
  | ⟨1, _⟩, ⟨2, _⟩ => [(f51 8, [(0, 0), (0, 0), (0, 8)]), (f51 9, [(0, 0), (0, 0), (4, 0)]), (f51 10, [(0, 0), (0, 0), (4, 0)]), (f51 11, [(0, 0), (8, 0)]), (f51 14, [(0, 0), (0, 8)]), (f51 23, [(0, 0), (0, 0), (8, 0)]), (f51 30, [(0, 0), (0, 0), (0, 4)]), (f51 32, [(0, 0), (0, 0), (0, 4)]), (f51 34, [(0, 0), (0, 8)]), (f51 44, [(0, 0), (8, 0)])]
  | ⟨1, _⟩, ⟨3, _⟩ => [(f51 9, [(0, 0), (0, 0), (4, 0)]), (f51 10, [(0, 0), (0, 0), (0, 4)]), (f51 30, [(0, 0), (0, 0), (0, 4)]), (f51 32, [(0, 0), (0, 0), (4, 0)])]
  | ⟨2, _⟩, ⟨2, _⟩ => [(f51 8, [(0, 0), (0, 0), (4, 0)]), (f51 9, [(0, 0), (0, 0), (0, 4)]), (f51 10, [(0, 0), (0, 0), (0, 4)]), (f51 11, [(0, 0), (0, 4)]), (f51 14, [(0, 0), (8, 0)]), (f51 15, [(0, 0), (0, 0), (2, 0)]), (f51 16, [(0, 0), (0, 0), (1, 0)]), (f51 17, [(0, 0), (0, 0), (1, 0)]), (f51 18, [(0, 0), (0, 4)]), (f51 23, [(0, 0), (0, 0), (0, 4)]), (f51 30, [(0, 0), (0, 0), (4, 0)]), (f51 32, [(0, 0), (0, 0), (4, 0)]), (f51 34, [(0, 0), (4, 0)]), (f51 44, [(0, 0), (0, 8)]), (f51 47, [(0, 0), (0, 0), (0, 2)]), (f51 48, [(0, 0), (0, 0), (0, 1)]), (f51 49, [(0, 0), (0, 0), (0, 1)]), (f51 50, [(0, 0), (4, 0)])]
  | ⟨2, _⟩, ⟨3, _⟩ => [(f51 9, [(0, 0), (0, 0), (0, 4)]), (f51 10, [(0, 0), (0, 0), (4, 0)]), (f51 16, [(0, 0), (0, 0), (2, 0)]), (f51 17, [(0, 0), (0, 0), (0, 2)]), (f51 30, [(0, 0), (0, 0), (4, 0)]), (f51 32, [(0, 0), (0, 0), (0, 4)]), (f51 48, [(0, 0), (0, 0), (0, 2)]), (f51 49, [(0, 0), (0, 0), (2, 0)])]
  | ⟨3, _⟩, ⟨3, _⟩ => [(f51 15, [(0, 0), (0, 0), (0, 2)]), (f51 16, [(0, 0), (0, 0), (1, 0)]), (f51 17, [(0, 0), (0, 0), (1, 0)]), (f51 47, [(0, 0), (0, 0), (2, 0)]), (f51 48, [(0, 0), (0, 0), (0, 1)]), (f51 49, [(0, 0), (0, 0), (0, 1)])]
  | _, _ => []

private theorem basis_GB_b1_0_0_ok : vec51EqOpt (accumBlock51 monSnB1 TSnB1 (symUnitMat 4 ⟨0, by omega⟩ ⟨0, by omega⟩) peel1 (midB 1)) (sparseToVec51 (basisSparse_GB_b1 ⟨0, by omega⟩ ⟨0, by omega⟩)) = true := rfl
private theorem basis_GB_b1_0_1_ok : vec51EqOpt (accumBlock51 monSnB1 TSnB1 (symUnitMat 4 ⟨0, by omega⟩ ⟨1, by omega⟩) peel1 (midB 1)) (sparseToVec51 (basisSparse_GB_b1 ⟨0, by omega⟩ ⟨1, by omega⟩)) = true := rfl
private theorem basis_GB_b1_0_2_ok : vec51EqOpt (accumBlock51 monSnB1 TSnB1 (symUnitMat 4 ⟨0, by omega⟩ ⟨2, by omega⟩) peel1 (midB 1)) (sparseToVec51 (basisSparse_GB_b1 ⟨0, by omega⟩ ⟨2, by omega⟩)) = true := rfl
private theorem basis_GB_b1_0_3_ok : vec51EqOpt (accumBlock51 monSnB1 TSnB1 (symUnitMat 4 ⟨0, by omega⟩ ⟨3, by omega⟩) peel1 (midB 1)) (sparseToVec51 (basisSparse_GB_b1 ⟨0, by omega⟩ ⟨3, by omega⟩)) = true := rfl
private theorem basis_GB_b1_1_1_ok : vec51EqOpt (accumBlock51 monSnB1 TSnB1 (symUnitMat 4 ⟨1, by omega⟩ ⟨1, by omega⟩) peel1 (midB 1)) (sparseToVec51 (basisSparse_GB_b1 ⟨1, by omega⟩ ⟨1, by omega⟩)) = true := rfl
private theorem basis_GB_b1_1_2_ok : vec51EqOpt (accumBlock51 monSnB1 TSnB1 (symUnitMat 4 ⟨1, by omega⟩ ⟨2, by omega⟩) peel1 (midB 1)) (sparseToVec51 (basisSparse_GB_b1 ⟨1, by omega⟩ ⟨2, by omega⟩)) = true := rfl
private theorem basis_GB_b1_1_3_ok : vec51EqOpt (accumBlock51 monSnB1 TSnB1 (symUnitMat 4 ⟨1, by omega⟩ ⟨3, by omega⟩) peel1 (midB 1)) (sparseToVec51 (basisSparse_GB_b1 ⟨1, by omega⟩ ⟨3, by omega⟩)) = true := rfl
private theorem basis_GB_b1_2_2_ok : vec51EqOpt (accumBlock51 monSnB1 TSnB1 (symUnitMat 4 ⟨2, by omega⟩ ⟨2, by omega⟩) peel1 (midB 1)) (sparseToVec51 (basisSparse_GB_b1 ⟨2, by omega⟩ ⟨2, by omega⟩)) = true := rfl
private theorem basis_GB_b1_2_3_ok : vec51EqOpt (accumBlock51 monSnB1 TSnB1 (symUnitMat 4 ⟨2, by omega⟩ ⟨3, by omega⟩) peel1 (midB 1)) (sparseToVec51 (basisSparse_GB_b1 ⟨2, by omega⟩ ⟨3, by omega⟩)) = true := rfl
private theorem basis_GB_b1_3_3_ok : vec51EqOpt (accumBlock51 monSnB1 TSnB1 (symUnitMat 4 ⟨3, by omega⟩ ⟨3, by omega⟩) peel1 (midB 1)) (sparseToVec51 (basisSparse_GB_b1 ⟨3, by omega⟩ ⟨3, by omega⟩)) = true := rfl

lemma basisSparse_GB_b1_ok (r s : Fin 4) (hrs : r ≤ s) :
    vec51EqOpt (accumBlock51 monSnB1 TSnB1 (symUnitMat 4 r s) peel1 (midB 1)) (sparseToVec51 (basisSparse_GB_b1 r s)) = true := by
  rcases r with ⟨rv, hrv⟩; rcases s with ⟨sv, hsv⟩
  have hle : rv ≤ sv := hrs
  match rv, sv, hrv, hsv, hle with
  | 0, 0, _, _, _ => exact basis_GB_b1_0_0_ok
  | 0, 1, _, _, _ => exact basis_GB_b1_0_1_ok
  | 0, 2, _, _, _ => exact basis_GB_b1_0_2_ok
  | 0, 3, _, _, _ => exact basis_GB_b1_0_3_ok
  | 1, 0, _, _, hle => omega
  | 1, 1, _, _, _ => exact basis_GB_b1_1_1_ok
  | 1, 2, _, _, _ => exact basis_GB_b1_1_2_ok
  | 1, 3, _, _, _ => exact basis_GB_b1_1_3_ok
  | 2, 0, _, _, hle => omega
  | 2, 1, _, _, hle => omega
  | 2, 2, _, _, _ => exact basis_GB_b1_2_2_ok
  | 2, 3, _, _, _ => exact basis_GB_b1_2_3_ok
  | 3, 0, _, _, hle => omega
  | 3, 1, _, _, hle => omega
  | 3, 2, _, _, hle => omega
  | 3, 3, _, _, _ => exact basis_GB_b1_3_3_ok
  | _ + 4, _, hrv, _, _ => omega
  | _, _ + 4, _, hsv, _ => omega

end RechtReAMGM
