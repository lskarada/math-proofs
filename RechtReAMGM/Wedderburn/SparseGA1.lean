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

def basisSparse_GA_b1 : Fin 6 → Fin 6 → List (Fin 51 × List NP)
  | ⟨0, _⟩, ⟨0, _⟩ => [(f51 4, [(0, 0), (4, 0), (0, 4)]), (f51 5, [(0, 8), (8, 0)]), (f51 6, [(4, 0), (0, 8), (4, 0)]), (f51 7, [(4, 0), (0, 4)])]
  | ⟨0, _⟩, ⟨1, _⟩ => [(f51 8, [(0, 0), (8, 0), (0, 8)]), (f51 9, [(0, 8), (8, 0)]), (f51 10, [(8, 0), (0, 16), (8, 0)]), (f51 11, [(0, 8), (8, 0)]), (f51 14, [(8, 0), (0, 8)])]
  | ⟨0, _⟩, ⟨2, _⟩ => [(f51 8, [(0, 0), (8, 0), (0, 8)]), (f51 9, [(0, 16), (16, 0)]), (f51 13, [(8, 0), (0, 16), (8, 0)]), (f51 16, [(8, 0), (0, 8)])]
  | ⟨0, _⟩, ⟨3, _⟩ => [(f51 8, [(0, 0), (8, 0), (0, 8)]), (f51 9, [(0, 8), (8, 0)]), (f51 10, [(0, 8), (8, 0)]), (f51 12, [(8, 0), (0, 16), (8, 0)]), (f51 15, [(8, 0), (0, 8)])]
  | ⟨0, _⟩, ⟨4, _⟩ => [(f51 8, [(0, 0), (0, 16), (16, 0)]), (f51 9, [(20, 0), (0, 16), (0, 4)]), (f51 10, [(0, 4), (16, 0), (0, 12)]), (f51 11, [(8, 0), (0, 8)]), (f51 12, [(0, 4), (8, 0), (0, 4)]), (f51 13, [(0, 4), (8, 0), (0, 4)]), (f51 14, [(0, 16), (16, 0)]), (f51 15, [(0, 4), (0, 0), (4, 0)]), (f51 16, [(0, 8), (8, 0)]), (f51 17, [(4, 0), (0, 8), (4, 0)]), (f51 18, [(8, 0), (0, 8)])]
  | ⟨0, _⟩, ⟨5, _⟩ => [(f51 9, [(0, 4), (8, 0), (0, 4)]), (f51 10, [(4, 0), (0, 8), (4, 0)]), (f51 12, [(0, 4), (8, 0), (0, 4)]), (f51 13, [(4, 0), (0, 8), (4, 0)]), (f51 15, [(4, 0), (0, 8), (4, 0)]), (f51 17, [(0, 4), (8, 0), (0, 4)])]
  | ⟨1, _⟩, ⟨1, _⟩ => [(f51 19, [(0, 0), (4, 0), (0, 4)]), (f51 22, [(0, 8), (8, 0)]), (f51 23, [(4, 0), (0, 8), (4, 0)]), (f51 34, [(4, 0), (0, 4)])]
  | ⟨1, _⟩, ⟨2, _⟩ => [(f51 19, [(0, 0), (8, 0), (0, 8)]), (f51 20, [(0, 8), (8, 0)]), (f51 22, [(0, 8), (8, 0)]), (f51 25, [(8, 0), (0, 16), (8, 0)]), (f51 31, [(8, 0), (0, 8)])]
  | ⟨1, _⟩, ⟨3, _⟩ => [(f51 19, [(0, 0), (8, 0), (0, 8)]), (f51 21, [(0, 8), (8, 0)]), (f51 22, [(0, 8), (8, 0)]), (f51 24, [(8, 0), (0, 16), (8, 0)]), (f51 33, [(8, 0), (0, 8)])]
  | ⟨1, _⟩, ⟨4, _⟩ => [(f51 19, [(0, 0), (0, 16), (16, 0)]), (f51 20, [(4, 0), (0, 0), (0, 4)]), (f51 21, [(4, 0), (0, 0), (0, 4)]), (f51 22, [(24, 0), (0, 24)]), (f51 23, [(0, 8), (16, 0), (0, 8)]), (f51 24, [(0, 4), (8, 0), (0, 4)]), (f51 25, [(0, 4), (8, 0), (0, 4)]), (f51 29, [(0, 8), (8, 0)]), (f51 30, [(4, 0), (0, 8), (4, 0)]), (f51 31, [(0, 8), (8, 0)]), (f51 32, [(4, 0), (0, 8), (4, 0)]), (f51 33, [(0, 8), (8, 0)]), (f51 34, [(0, 8), (8, 0)]), (f51 44, [(8, 0), (0, 8)])]
  | ⟨1, _⟩, ⟨5, _⟩ => [(f51 20, [(0, 4), (8, 0), (0, 4)]), (f51 21, [(4, 0), (0, 8), (4, 0)]), (f51 24, [(0, 4), (8, 0), (0, 4)]), (f51 25, [(4, 0), (0, 8), (4, 0)]), (f51 30, [(4, 0), (0, 8), (4, 0)]), (f51 32, [(0, 4), (8, 0), (0, 4)])]
  | ⟨2, _⟩, ⟨2, _⟩ => [(f51 19, [(0, 0), (4, 0), (0, 4)]), (f51 20, [(0, 8), (8, 0)]), (f51 28, [(4, 0), (0, 8), (4, 0)]), (f51 40, [(4, 0), (0, 4)])]
  | ⟨2, _⟩, ⟨3, _⟩ => [(f51 19, [(0, 0), (8, 0), (0, 8)]), (f51 20, [(0, 8), (8, 0)]), (f51 21, [(0, 8), (8, 0)]), (f51 26, [(8, 0), (0, 16), (8, 0)]), (f51 35, [(8, 0), (0, 8)])]
  | ⟨2, _⟩, ⟨4, _⟩ => [(f51 19, [(0, 0), (0, 16), (16, 0)]), (f51 20, [(20, 0), (0, 16), (0, 4)]), (f51 21, [(4, 0), (0, 0), (0, 4)]), (f51 22, [(8, 0), (0, 8)]), (f51 25, [(0, 8), (16, 0), (0, 8)]), (f51 26, [(0, 4), (8, 0), (0, 4)]), (f51 28, [(0, 4), (8, 0), (0, 4)]), (f51 29, [(0, 8), (8, 0)]), (f51 31, [(0, 8), (8, 0)]), (f51 35, [(0, 8), (8, 0)]), (f51 39, [(4, 0), (0, 8), (4, 0)]), (f51 40, [(0, 8), (8, 0)]), (f51 41, [(4, 0), (0, 8), (4, 0)]), (f51 46, [(8, 0), (0, 8)])]
  | ⟨2, _⟩, ⟨5, _⟩ => [(f51 20, [(0, 4), (8, 0), (0, 4)]), (f51 21, [(4, 0), (0, 8), (4, 0)]), (f51 26, [(0, 4), (8, 0), (0, 4)]), (f51 28, [(4, 0), (0, 8), (4, 0)]), (f51 39, [(4, 0), (0, 8), (4, 0)]), (f51 41, [(0, 4), (8, 0), (0, 4)])]
  | ⟨3, _⟩, ⟨3, _⟩ => [(f51 19, [(0, 0), (4, 0), (0, 4)]), (f51 21, [(0, 8), (8, 0)]), (f51 27, [(4, 0), (0, 8), (4, 0)]), (f51 37, [(4, 0), (0, 4)])]
  | ⟨3, _⟩, ⟨4, _⟩ => [(f51 19, [(0, 0), (0, 16), (16, 0)]), (f51 20, [(4, 0), (0, 0), (0, 4)]), (f51 21, [(20, 0), (0, 16), (0, 4)]), (f51 22, [(8, 0), (0, 8)]), (f51 24, [(0, 8), (16, 0), (0, 8)]), (f51 26, [(0, 4), (8, 0), (0, 4)]), (f51 27, [(0, 4), (8, 0), (0, 4)]), (f51 29, [(0, 8), (8, 0)]), (f51 33, [(0, 8), (8, 0)]), (f51 35, [(0, 8), (8, 0)]), (f51 36, [(4, 0), (0, 8), (4, 0)]), (f51 37, [(0, 8), (8, 0)]), (f51 38, [(4, 0), (0, 8), (4, 0)]), (f51 45, [(8, 0), (0, 8)])]
  | ⟨3, _⟩, ⟨5, _⟩ => [(f51 20, [(0, 4), (8, 0), (0, 4)]), (f51 21, [(4, 0), (0, 8), (4, 0)]), (f51 26, [(4, 0), (0, 8), (4, 0)]), (f51 27, [(0, 4), (8, 0), (0, 4)]), (f51 36, [(4, 0), (0, 8), (4, 0)]), (f51 38, [(0, 4), (8, 0), (0, 4)])]
  | ⟨4, _⟩, ⟨4, _⟩ => [(f51 19, [(0, 0), (16, 0), (0, 16)]), (f51 20, [(0, 8), (0, 0), (8, 0)]), (f51 21, [(0, 8), (0, 0), (8, 0)]), (f51 22, [(0, 16), (16, 0)]), (f51 23, [(4, 0), (0, 8), (4, 0)]), (f51 24, [(4, 0), (0, 8), (4, 0)]), (f51 25, [(4, 0), (0, 8), (4, 0)]), (f51 26, [(2, 0), (0, 4), (2, 0)]), (f51 27, [(1, 0), (0, 2), (1, 0)]), (f51 28, [(1, 0), (0, 2), (1, 0)]), (f51 29, [(16, 0), (0, 16)]), (f51 30, [(0, 4), (8, 0), (0, 4)]), (f51 31, [(8, 0), (0, 8)]), (f51 32, [(0, 4), (8, 0), (0, 4)]), (f51 33, [(8, 0), (0, 8)]), (f51 34, [(4, 0), (0, 4)]), (f51 35, [(6, 0), (0, 4), (0, 2)]), (f51 36, [(0, 2), (4, 0), (0, 2)]), (f51 37, [(3, 0), (0, 2), (0, 1)]), (f51 38, [(0, 2), (4, 0), (0, 2)]), (f51 39, [(0, 2), (4, 0), (0, 2)]), (f51 40, [(3, 0), (0, 2), (0, 1)]), (f51 41, [(0, 2), (4, 0), (0, 2)]), (f51 44, [(0, 8), (8, 0)]), (f51 45, [(0, 8), (8, 0)]), (f51 46, [(0, 8), (8, 0)]), (f51 47, [(2, 0), (0, 4), (2, 0)]), (f51 48, [(1, 0), (0, 2), (1, 0)]), (f51 49, [(1, 0), (0, 2), (1, 0)]), (f51 50, [(4, 0), (0, 4)])]
  | ⟨4, _⟩, ⟨5, _⟩ => [(f51 20, [(8, 0), (0, 16), (8, 0)]), (f51 21, [(0, 8), (16, 0), (0, 8)]), (f51 24, [(4, 0), (0, 8), (4, 0)]), (f51 25, [(0, 4), (8, 0), (0, 4)]), (f51 27, [(2, 0), (0, 4), (2, 0)]), (f51 28, [(0, 2), (4, 0), (0, 2)]), (f51 30, [(0, 4), (8, 0), (0, 4)]), (f51 32, [(4, 0), (0, 8), (4, 0)]), (f51 36, [(0, 4), (8, 0), (0, 4)]), (f51 37, [(2, 0), (0, 4), (2, 0)]), (f51 40, [(0, 2), (4, 0), (0, 2)]), (f51 41, [(4, 0), (0, 8), (4, 0)]), (f51 48, [(2, 0), (0, 4), (2, 0)]), (f51 49, [(0, 2), (4, 0), (0, 2)])]
  | ⟨5, _⟩, ⟨5, _⟩ => [(f51 26, [(0, 2), (4, 0), (0, 2)]), (f51 27, [(1, 0), (0, 2), (1, 0)]), (f51 28, [(1, 0), (0, 2), (1, 0)]), (f51 35, [(2, 0), (0, 4), (2, 0)]), (f51 36, [(0, 2), (4, 0), (0, 2)]), (f51 37, [(0, 1), (2, 0), (0, 1)]), (f51 38, [(2, 0), (0, 4), (2, 0)]), (f51 39, [(2, 0), (0, 4), (2, 0)]), (f51 40, [(0, 1), (2, 0), (0, 1)]), (f51 41, [(0, 2), (4, 0), (0, 2)]), (f51 47, [(0, 2), (4, 0), (0, 2)]), (f51 48, [(1, 0), (0, 2), (1, 0)]), (f51 49, [(1, 0), (0, 2), (1, 0)])]
  | _, _ => []

private theorem basis_GA_b1_0_0_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨0, by omega⟩ ⟨0, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨0, by omega⟩ ⟨0, by omega⟩)) = true := rfl
private theorem basis_GA_b1_0_1_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨0, by omega⟩ ⟨1, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨0, by omega⟩ ⟨1, by omega⟩)) = true := rfl
private theorem basis_GA_b1_0_2_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨0, by omega⟩ ⟨2, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨0, by omega⟩ ⟨2, by omega⟩)) = true := rfl
private theorem basis_GA_b1_0_3_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨0, by omega⟩ ⟨3, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨0, by omega⟩ ⟨3, by omega⟩)) = true := rfl
private theorem basis_GA_b1_0_4_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨0, by omega⟩ ⟨4, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨0, by omega⟩ ⟨4, by omega⟩)) = true := rfl
private theorem basis_GA_b1_0_5_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨0, by omega⟩ ⟨5, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨0, by omega⟩ ⟨5, by omega⟩)) = true := rfl
private theorem basis_GA_b1_1_1_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨1, by omega⟩ ⟨1, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨1, by omega⟩ ⟨1, by omega⟩)) = true := rfl
private theorem basis_GA_b1_1_2_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨1, by omega⟩ ⟨2, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨1, by omega⟩ ⟨2, by omega⟩)) = true := rfl
private theorem basis_GA_b1_1_3_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨1, by omega⟩ ⟨3, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨1, by omega⟩ ⟨3, by omega⟩)) = true := rfl
private theorem basis_GA_b1_1_4_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨1, by omega⟩ ⟨4, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨1, by omega⟩ ⟨4, by omega⟩)) = true := rfl
private theorem basis_GA_b1_1_5_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨1, by omega⟩ ⟨5, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨1, by omega⟩ ⟨5, by omega⟩)) = true := rfl
private theorem basis_GA_b1_2_2_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨2, by omega⟩ ⟨2, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨2, by omega⟩ ⟨2, by omega⟩)) = true := rfl
private theorem basis_GA_b1_2_3_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨2, by omega⟩ ⟨3, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨2, by omega⟩ ⟨3, by omega⟩)) = true := rfl
private theorem basis_GA_b1_2_4_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨2, by omega⟩ ⟨4, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨2, by omega⟩ ⟨4, by omega⟩)) = true := rfl
private theorem basis_GA_b1_2_5_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨2, by omega⟩ ⟨5, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨2, by omega⟩ ⟨5, by omega⟩)) = true := rfl
private theorem basis_GA_b1_3_3_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨3, by omega⟩ ⟨3, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨3, by omega⟩ ⟨3, by omega⟩)) = true := rfl
private theorem basis_GA_b1_3_4_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨3, by omega⟩ ⟨4, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨3, by omega⟩ ⟨4, by omega⟩)) = true := rfl
private theorem basis_GA_b1_3_5_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨3, by omega⟩ ⟨5, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨3, by omega⟩ ⟨5, by omega⟩)) = true := rfl
private theorem basis_GA_b1_4_4_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨4, by omega⟩ ⟨4, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨4, by omega⟩ ⟨4, by omega⟩)) = true := rfl
private theorem basis_GA_b1_4_5_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨4, by omega⟩ ⟨5, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨4, by omega⟩ ⟨5, by omega⟩)) = true := rfl
private theorem basis_GA_b1_5_5_ok : vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 ⟨5, by omega⟩ ⟨5, by omega⟩) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 ⟨5, by omega⟩ ⟨5, by omega⟩)) = true := rfl

lemma basisSparse_GA_b1_ok (r s : Fin 6) (hrs : r ≤ s) :
    vec51EqOpt (accumBlock51 monGaB1 TGaB1 (symUnitMat 6 r s) peel2Dist (midXi0 2)) (sparseToVec51 (basisSparse_GA_b1 r s)) = true := by
  rcases r with ⟨rv, hrv⟩; rcases s with ⟨sv, hsv⟩
  have hle : rv ≤ sv := hrs
  match rv, sv, hrv, hsv, hle with
  | 0, 0, _, _, _ => exact basis_GA_b1_0_0_ok
  | 0, 1, _, _, _ => exact basis_GA_b1_0_1_ok
  | 0, 2, _, _, _ => exact basis_GA_b1_0_2_ok
  | 0, 3, _, _, _ => exact basis_GA_b1_0_3_ok
  | 0, 4, _, _, _ => exact basis_GA_b1_0_4_ok
  | 0, 5, _, _, _ => exact basis_GA_b1_0_5_ok
  | 1, 0, _, _, hle => omega
  | 1, 1, _, _, _ => exact basis_GA_b1_1_1_ok
  | 1, 2, _, _, _ => exact basis_GA_b1_1_2_ok
  | 1, 3, _, _, _ => exact basis_GA_b1_1_3_ok
  | 1, 4, _, _, _ => exact basis_GA_b1_1_4_ok
  | 1, 5, _, _, _ => exact basis_GA_b1_1_5_ok
  | 2, 0, _, _, hle => omega
  | 2, 1, _, _, hle => omega
  | 2, 2, _, _, _ => exact basis_GA_b1_2_2_ok
  | 2, 3, _, _, _ => exact basis_GA_b1_2_3_ok
  | 2, 4, _, _, _ => exact basis_GA_b1_2_4_ok
  | 2, 5, _, _, _ => exact basis_GA_b1_2_5_ok
  | 3, 0, _, _, hle => omega
  | 3, 1, _, _, hle => omega
  | 3, 2, _, _, hle => omega
  | 3, 3, _, _, _ => exact basis_GA_b1_3_3_ok
  | 3, 4, _, _, _ => exact basis_GA_b1_3_4_ok
  | 3, 5, _, _, _ => exact basis_GA_b1_3_5_ok
  | 4, 0, _, _, hle => omega
  | 4, 1, _, _, hle => omega
  | 4, 2, _, _, hle => omega
  | 4, 3, _, _, hle => omega
  | 4, 4, _, _, _ => exact basis_GA_b1_4_4_ok
  | 4, 5, _, _, _ => exact basis_GA_b1_4_5_ok
  | 5, 0, _, _, hle => omega
  | 5, 1, _, _, hle => omega
  | 5, 2, _, _, hle => omega
  | 5, 3, _, _, hle => omega
  | 5, 4, _, _, hle => omega
  | 5, 5, _, _, _ => exact basis_GA_b1_5_5_ok
  | _ + 6, _, hrv, _, _ => omega
  | _, _ + 6, _, hsv, _ => omega

end RechtReAMGM
