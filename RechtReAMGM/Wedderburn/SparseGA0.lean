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

def basisSparse_GA_b0 : Fin 8 → Fin 8 → List (Fin 51 × List NP)
  | ⟨0, _⟩, ⟨0, _⟩ => [(f51 1, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])]
  | ⟨0, _⟩, ⟨1, _⟩ => [(f51 1, [(0, 0), (0, 0), (0, 0), (0, 2)]), (f51 2, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨0, _⟩, ⟨2, _⟩ => [(f51 1, [(0, 0), (0, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨0, _⟩, ⟨3, _⟩ => [(f51 1, [(0, 0), (0, 0), (0, 0), (2, 0), (0, 2)]), (f51 2, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 3, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨0, _⟩, ⟨4, _⟩ => [(f51 1, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 5, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨0, _⟩, ⟨5, _⟩ => [(f51 1, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 5, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨0, _⟩, ⟨6, _⟩ => [(f51 1, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 6, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨0, _⟩, ⟨7, _⟩ => [(f51 1, [(0, 0), (0, 0), (0, 4), (6, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (0, 0), (4, 0)]), (f51 5, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 4)]), (f51 6, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 7, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨1, _⟩, ⟨1, _⟩ => [(f51 1, [(0, 0), (0, 0), (1, 0)]), (f51 2, [(0, 0), (0, 0), (0, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])]
  | ⟨1, _⟩, ⟨2, _⟩ => [(f51 1, [(0, 0), (2, 0)]), (f51 2, [(0, 0), (0, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (0, 2)]), (f51 8, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨1, _⟩, ⟨3, _⟩ => [(f51 1, [(0, 0), (0, 0), (0, 2), (2, 0)]), (f51 2, [(0, 0), (0, 0), (0, 0), (4, 0), (0, 2)]), (f51 3, [(0, 0), (0, 0), (0, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 5, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨1, _⟩, ⟨4, _⟩ => [(f51 1, [(0, 0), (0, 2), (2, 0)]), (f51 2, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (2, 0)]), (f51 5, [(0, 0), (0, 0), (0, 0), (0, 2)]), (f51 8, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 11, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨1, _⟩, ⟨5, _⟩ => [(f51 1, [(0, 0), (0, 2), (2, 0)]), (f51 2, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (2, 0)]), (f51 5, [(0, 0), (0, 0), (0, 0), (0, 2)]), (f51 8, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 9, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨1, _⟩, ⟨6, _⟩ => [(f51 1, [(0, 0), (0, 2), (2, 0)]), (f51 2, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (2, 0)]), (f51 6, [(0, 0), (0, 0), (0, 0), (0, 2)]), (f51 8, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 10, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨1, _⟩, ⟨7, _⟩ => [(f51 1, [(0, 0), (4, 0), (0, 6), (2, 0)]), (f51 2, [(0, 0), (0, 0), (0, 4), (6, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (0, 4)]), (f51 5, [(0, 0), (0, 0), (0, 0), (4, 0)]), (f51 6, [(0, 0), (0, 0), (0, 0), (2, 0)]), (f51 7, [(0, 0), (0, 0), (0, 0), (0, 2)]), (f51 8, [(0, 0), (0, 0), (0, 0), (0, 0), (4, 0)]), (f51 9, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 10, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 11, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 14, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨2, _⟩, ⟨2, _⟩ => [(f51 1, [(1, 0)]), (f51 4, [(0, 0), (0, 0), (0, 2)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])]
  | ⟨2, _⟩, ⟨3, _⟩ => [(f51 1, [(0, 0), (0, 2), (2, 0)]), (f51 2, [(0, 0), (0, 0), (2, 0)]), (f51 3, [(0, 0), (0, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (2, 0), (0, 2)]), (f51 8, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 9, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨2, _⟩, ⟨4, _⟩ => [(f51 1, [(0, 2), (2, 0)]), (f51 4, [(0, 0), (0, 0), (4, 0), (0, 2)]), (f51 5, [(0, 0), (0, 0), (0, 2)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 22, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨2, _⟩, ⟨5, _⟩ => [(f51 1, [(0, 2), (2, 0)]), (f51 4, [(0, 0), (0, 0), (4, 0), (0, 2)]), (f51 5, [(0, 0), (0, 0), (0, 2)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 20, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨2, _⟩, ⟨6, _⟩ => [(f51 1, [(0, 2), (2, 0)]), (f51 4, [(0, 0), (0, 0), (4, 0), (0, 2)]), (f51 6, [(0, 0), (0, 0), (0, 2)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 21, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨2, _⟩, ⟨7, _⟩ => [(f51 1, [(4, 0), (0, 6), (2, 0)]), (f51 4, [(0, 0), (0, 0), (0, 8), (6, 0), (0, 2)]), (f51 5, [(0, 0), (0, 0), (4, 0)]), (f51 6, [(0, 0), (0, 0), (2, 0)]), (f51 7, [(0, 0), (0, 0), (0, 2)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (4, 0)]), (f51 20, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 21, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 22, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 29, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨3, _⟩, ⟨3, _⟩ => [(f51 1, [(0, 0), (0, 0), (1, 0), (0, 2), (1, 0)]), (f51 2, [(0, 0), (0, 0), (0, 0), (0, 2), (2, 0)]), (f51 3, [(0, 0), (0, 0), (0, 0), (2, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]), (f51 5, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 7, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])]
  | ⟨3, _⟩, ⟨4, _⟩ => [(f51 1, [(0, 0), (2, 0), (0, 4), (2, 0)]), (f51 2, [(0, 0), (0, 0), (0, 2), (2, 0)]), (f51 3, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (0, 2), (2, 0)]), (f51 5, [(0, 0), (0, 0), (0, 0), (2, 0), (0, 2)]), (f51 8, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 9, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 11, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 14, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨3, _⟩, ⟨5, _⟩ => [(f51 1, [(0, 0), (2, 0), (0, 4), (2, 0)]), (f51 2, [(0, 0), (0, 0), (0, 2), (2, 0)]), (f51 3, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (0, 2), (2, 0)]), (f51 5, [(0, 0), (0, 0), (0, 0), (2, 0), (0, 2)]), (f51 8, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 9, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 4)]), (f51 16, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨3, _⟩, ⟨6, _⟩ => [(f51 1, [(0, 0), (2, 0), (0, 4), (2, 0)]), (f51 2, [(0, 0), (0, 0), (0, 2), (2, 0)]), (f51 3, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (0, 2), (2, 0)]), (f51 6, [(0, 0), (0, 0), (0, 0), (2, 0), (0, 2)]), (f51 8, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 9, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 10, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 15, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨3, _⟩, ⟨7, _⟩ => [(f51 1, [(0, 0), (0, 4), (10, 0), (0, 8), (2, 0)]), (f51 2, [(0, 0), (0, 0), (4, 0), (0, 6), (2, 0)]), (f51 3, [(0, 0), (0, 0), (0, 4), (6, 0), (0, 2)]), (f51 4, [(0, 0), (0, 0), (0, 0), (4, 0), (0, 4)]), (f51 5, [(0, 0), (0, 0), (0, 0), (0, 4), (4, 0)]), (f51 6, [(0, 0), (0, 0), (0, 0), (0, 2), (2, 0)]), (f51 7, [(0, 0), (0, 0), (0, 0), (2, 0), (0, 2)]), (f51 8, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 4)]), (f51 9, [(0, 0), (0, 0), (0, 0), (0, 0), (6, 0)]), (f51 10, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 11, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 14, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 4)]), (f51 15, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 16, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 18, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨4, _⟩, ⟨4, _⟩ => [(f51 1, [(1, 0), (0, 2), (1, 0)]), (f51 4, [(0, 0), (0, 0), (0, 2), (2, 0)]), (f51 5, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]), (f51 22, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 34, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])]
  | ⟨4, _⟩, ⟨5, _⟩ => [(f51 1, [(2, 0), (0, 4), (2, 0)]), (f51 4, [(0, 0), (0, 0), (0, 4), (4, 0)]), (f51 5, [(0, 0), (0, 0), (4, 0), (0, 4)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 20, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 22, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 31, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨4, _⟩, ⟨6, _⟩ => [(f51 1, [(2, 0), (0, 4), (2, 0)]), (f51 4, [(0, 0), (0, 0), (0, 4), (4, 0)]), (f51 5, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 6, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 21, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 22, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 33, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨4, _⟩, ⟨7, _⟩ => [(f51 1, [(0, 4), (10, 0), (0, 8), (2, 0)]), (f51 4, [(0, 0), (0, 0), (8, 0), (0, 10), (2, 0)]), (f51 5, [(0, 0), (0, 0), (0, 8), (10, 0), (0, 2)]), (f51 6, [(0, 0), (0, 0), (0, 2), (2, 0)]), (f51 7, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 4)]), (f51 20, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 21, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 22, [(0, 0), (0, 0), (0, 0), (0, 0), (6, 0)]), (f51 29, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 31, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 33, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 34, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 44, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨5, _⟩, ⟨5, _⟩ => [(f51 1, [(1, 0), (0, 2), (1, 0)]), (f51 4, [(0, 0), (0, 0), (0, 2), (2, 0)]), (f51 5, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]), (f51 20, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 40, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])]
  | ⟨5, _⟩, ⟨6, _⟩ => [(f51 1, [(2, 0), (0, 4), (2, 0)]), (f51 4, [(0, 0), (0, 0), (0, 4), (4, 0)]), (f51 5, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 6, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 20, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 21, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 35, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨5, _⟩, ⟨7, _⟩ => [(f51 1, [(0, 4), (10, 0), (0, 8), (2, 0)]), (f51 4, [(0, 0), (0, 0), (8, 0), (0, 10), (2, 0)]), (f51 5, [(0, 0), (0, 0), (0, 8), (10, 0), (0, 2)]), (f51 6, [(0, 0), (0, 0), (0, 2), (2, 0)]), (f51 7, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 4)]), (f51 20, [(0, 0), (0, 0), (0, 0), (0, 0), (6, 0)]), (f51 21, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 22, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 29, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 31, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 35, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 40, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 46, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨6, _⟩, ⟨6, _⟩ => [(f51 1, [(1, 0), (0, 2), (1, 0)]), (f51 4, [(0, 0), (0, 0), (0, 2), (2, 0)]), (f51 6, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]), (f51 21, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 37, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])]
  | ⟨6, _⟩, ⟨7, _⟩ => [(f51 1, [(0, 4), (10, 0), (0, 8), (2, 0)]), (f51 4, [(0, 0), (0, 0), (8, 0), (0, 10), (2, 0)]), (f51 5, [(0, 0), (0, 0), (0, 4), (4, 0)]), (f51 6, [(0, 0), (0, 0), (0, 6), (8, 0), (0, 2)]), (f51 7, [(0, 0), (0, 0), (2, 0), (0, 2)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 4)]), (f51 20, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 21, [(0, 0), (0, 0), (0, 0), (0, 0), (6, 0)]), (f51 22, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 29, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 33, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 35, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 37, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 45, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)])]
  | ⟨7, _⟩, ⟨7, _⟩ => [(f51 1, [(4, 0), (0, 12), (13, 0), (0, 6), (1, 0)]), (f51 4, [(0, 0), (0, 0), (0, 8), (12, 0), (0, 4)]), (f51 5, [(0, 0), (0, 0), (8, 0), (0, 12), (4, 0)]), (f51 6, [(0, 0), (0, 0), (4, 0), (0, 6), (2, 0)]), (f51 7, [(0, 0), (0, 0), (0, 4), (6, 0), (0, 2)]), (f51 19, [(0, 0), (0, 0), (0, 0), (0, 0), (4, 0)]), (f51 20, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 4)]), (f51 21, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 4)]), (f51 22, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 4)]), (f51 29, [(0, 0), (0, 0), (0, 0), (0, 0), (4, 0)]), (f51 31, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 33, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 34, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]), (f51 35, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]), (f51 37, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]), (f51 40, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]), (f51 44, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 45, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 46, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 2)]), (f51 50, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])]
  | _, _ => []

private theorem basis_GA_b0_0_0_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨0, by omega⟩ ⟨0, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨0, by omega⟩ ⟨0, by omega⟩)) = true := rfl
private theorem basis_GA_b0_0_1_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨0, by omega⟩ ⟨1, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨0, by omega⟩ ⟨1, by omega⟩)) = true := rfl
private theorem basis_GA_b0_0_2_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨0, by omega⟩ ⟨2, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨0, by omega⟩ ⟨2, by omega⟩)) = true := rfl
private theorem basis_GA_b0_0_3_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨0, by omega⟩ ⟨3, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨0, by omega⟩ ⟨3, by omega⟩)) = true := rfl
private theorem basis_GA_b0_0_4_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨0, by omega⟩ ⟨4, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨0, by omega⟩ ⟨4, by omega⟩)) = true := rfl
private theorem basis_GA_b0_0_5_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨0, by omega⟩ ⟨5, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨0, by omega⟩ ⟨5, by omega⟩)) = true := rfl
private theorem basis_GA_b0_0_6_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨0, by omega⟩ ⟨6, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨0, by omega⟩ ⟨6, by omega⟩)) = true := rfl
private theorem basis_GA_b0_0_7_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨0, by omega⟩ ⟨7, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨0, by omega⟩ ⟨7, by omega⟩)) = true := rfl
private theorem basis_GA_b0_1_1_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨1, by omega⟩ ⟨1, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨1, by omega⟩ ⟨1, by omega⟩)) = true := rfl
private theorem basis_GA_b0_1_2_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨1, by omega⟩ ⟨2, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨1, by omega⟩ ⟨2, by omega⟩)) = true := rfl
private theorem basis_GA_b0_1_3_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨1, by omega⟩ ⟨3, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨1, by omega⟩ ⟨3, by omega⟩)) = true := rfl
private theorem basis_GA_b0_1_4_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨1, by omega⟩ ⟨4, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨1, by omega⟩ ⟨4, by omega⟩)) = true := rfl
private theorem basis_GA_b0_1_5_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨1, by omega⟩ ⟨5, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨1, by omega⟩ ⟨5, by omega⟩)) = true := rfl
private theorem basis_GA_b0_1_6_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨1, by omega⟩ ⟨6, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨1, by omega⟩ ⟨6, by omega⟩)) = true := rfl
private theorem basis_GA_b0_1_7_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨1, by omega⟩ ⟨7, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨1, by omega⟩ ⟨7, by omega⟩)) = true := rfl
private theorem basis_GA_b0_2_2_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨2, by omega⟩ ⟨2, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨2, by omega⟩ ⟨2, by omega⟩)) = true := rfl
private theorem basis_GA_b0_2_3_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨2, by omega⟩ ⟨3, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨2, by omega⟩ ⟨3, by omega⟩)) = true := rfl
private theorem basis_GA_b0_2_4_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨2, by omega⟩ ⟨4, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨2, by omega⟩ ⟨4, by omega⟩)) = true := rfl
private theorem basis_GA_b0_2_5_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨2, by omega⟩ ⟨5, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨2, by omega⟩ ⟨5, by omega⟩)) = true := rfl
private theorem basis_GA_b0_2_6_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨2, by omega⟩ ⟨6, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨2, by omega⟩ ⟨6, by omega⟩)) = true := rfl
private theorem basis_GA_b0_2_7_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨2, by omega⟩ ⟨7, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨2, by omega⟩ ⟨7, by omega⟩)) = true := rfl
private theorem basis_GA_b0_3_3_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨3, by omega⟩ ⟨3, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨3, by omega⟩ ⟨3, by omega⟩)) = true := rfl
private theorem basis_GA_b0_3_4_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨3, by omega⟩ ⟨4, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨3, by omega⟩ ⟨4, by omega⟩)) = true := rfl
private theorem basis_GA_b0_3_5_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨3, by omega⟩ ⟨5, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨3, by omega⟩ ⟨5, by omega⟩)) = true := rfl
private theorem basis_GA_b0_3_6_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨3, by omega⟩ ⟨6, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨3, by omega⟩ ⟨6, by omega⟩)) = true := rfl
private theorem basis_GA_b0_3_7_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨3, by omega⟩ ⟨7, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨3, by omega⟩ ⟨7, by omega⟩)) = true := rfl
private theorem basis_GA_b0_4_4_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨4, by omega⟩ ⟨4, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨4, by omega⟩ ⟨4, by omega⟩)) = true := rfl
private theorem basis_GA_b0_4_5_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨4, by omega⟩ ⟨5, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨4, by omega⟩ ⟨5, by omega⟩)) = true := rfl
private theorem basis_GA_b0_4_6_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨4, by omega⟩ ⟨6, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨4, by omega⟩ ⟨6, by omega⟩)) = true := rfl
private theorem basis_GA_b0_4_7_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨4, by omega⟩ ⟨7, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨4, by omega⟩ ⟨7, by omega⟩)) = true := rfl
private theorem basis_GA_b0_5_5_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨5, by omega⟩ ⟨5, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨5, by omega⟩ ⟨5, by omega⟩)) = true := rfl
private theorem basis_GA_b0_5_6_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨5, by omega⟩ ⟨6, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨5, by omega⟩ ⟨6, by omega⟩)) = true := rfl
private theorem basis_GA_b0_5_7_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨5, by omega⟩ ⟨7, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨5, by omega⟩ ⟨7, by omega⟩)) = true := rfl
private theorem basis_GA_b0_6_6_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨6, by omega⟩ ⟨6, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨6, by omega⟩ ⟨6, by omega⟩)) = true := rfl
private theorem basis_GA_b0_6_7_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨6, by omega⟩ ⟨7, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨6, by omega⟩ ⟨7, by omega⟩)) = true := rfl
private theorem basis_GA_b0_7_7_ok : vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 ⟨7, by omega⟩ ⟨7, by omega⟩) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 ⟨7, by omega⟩ ⟨7, by omega⟩)) = true := rfl

lemma basisSparse_GA_b0_ok (r s : Fin 8) (hrs : r ≤ s) :
    vec51EqOpt (accumBlock51 monGaB0 TGaB0 (symUnitMat 8 r s) peel1 (midXi0 1)) (sparseToVec51 (basisSparse_GA_b0 r s)) = true := by
  rcases r with ⟨rv, hrv⟩; rcases s with ⟨sv, hsv⟩
  have hle : rv ≤ sv := hrs
  match rv, sv, hrv, hsv, hle with
  | 0, 0, _, _, _ => exact basis_GA_b0_0_0_ok
  | 0, 1, _, _, _ => exact basis_GA_b0_0_1_ok
  | 0, 2, _, _, _ => exact basis_GA_b0_0_2_ok
  | 0, 3, _, _, _ => exact basis_GA_b0_0_3_ok
  | 0, 4, _, _, _ => exact basis_GA_b0_0_4_ok
  | 0, 5, _, _, _ => exact basis_GA_b0_0_5_ok
  | 0, 6, _, _, _ => exact basis_GA_b0_0_6_ok
  | 0, 7, _, _, _ => exact basis_GA_b0_0_7_ok
  | 1, 0, _, _, hle => omega
  | 1, 1, _, _, _ => exact basis_GA_b0_1_1_ok
  | 1, 2, _, _, _ => exact basis_GA_b0_1_2_ok
  | 1, 3, _, _, _ => exact basis_GA_b0_1_3_ok
  | 1, 4, _, _, _ => exact basis_GA_b0_1_4_ok
  | 1, 5, _, _, _ => exact basis_GA_b0_1_5_ok
  | 1, 6, _, _, _ => exact basis_GA_b0_1_6_ok
  | 1, 7, _, _, _ => exact basis_GA_b0_1_7_ok
  | 2, 0, _, _, hle => omega
  | 2, 1, _, _, hle => omega
  | 2, 2, _, _, _ => exact basis_GA_b0_2_2_ok
  | 2, 3, _, _, _ => exact basis_GA_b0_2_3_ok
  | 2, 4, _, _, _ => exact basis_GA_b0_2_4_ok
  | 2, 5, _, _, _ => exact basis_GA_b0_2_5_ok
  | 2, 6, _, _, _ => exact basis_GA_b0_2_6_ok
  | 2, 7, _, _, _ => exact basis_GA_b0_2_7_ok
  | 3, 0, _, _, hle => omega
  | 3, 1, _, _, hle => omega
  | 3, 2, _, _, hle => omega
  | 3, 3, _, _, _ => exact basis_GA_b0_3_3_ok
  | 3, 4, _, _, _ => exact basis_GA_b0_3_4_ok
  | 3, 5, _, _, _ => exact basis_GA_b0_3_5_ok
  | 3, 6, _, _, _ => exact basis_GA_b0_3_6_ok
  | 3, 7, _, _, _ => exact basis_GA_b0_3_7_ok
  | 4, 0, _, _, hle => omega
  | 4, 1, _, _, hle => omega
  | 4, 2, _, _, hle => omega
  | 4, 3, _, _, hle => omega
  | 4, 4, _, _, _ => exact basis_GA_b0_4_4_ok
  | 4, 5, _, _, _ => exact basis_GA_b0_4_5_ok
  | 4, 6, _, _, _ => exact basis_GA_b0_4_6_ok
  | 4, 7, _, _, _ => exact basis_GA_b0_4_7_ok
  | 5, 0, _, _, hle => omega
  | 5, 1, _, _, hle => omega
  | 5, 2, _, _, hle => omega
  | 5, 3, _, _, hle => omega
  | 5, 4, _, _, hle => omega
  | 5, 5, _, _, _ => exact basis_GA_b0_5_5_ok
  | 5, 6, _, _, _ => exact basis_GA_b0_5_6_ok
  | 5, 7, _, _, _ => exact basis_GA_b0_5_7_ok
  | 6, 0, _, _, hle => omega
  | 6, 1, _, _, hle => omega
  | 6, 2, _, _, hle => omega
  | 6, 3, _, _, hle => omega
  | 6, 4, _, _, hle => omega
  | 6, 5, _, _, hle => omega
  | 6, 6, _, _, _ => exact basis_GA_b0_6_6_ok
  | 6, 7, _, _, _ => exact basis_GA_b0_6_7_ok
  | 7, 0, _, _, hle => omega
  | 7, 1, _, _, hle => omega
  | 7, 2, _, _, hle => omega
  | 7, 3, _, _, hle => omega
  | 7, 4, _, _, hle => omega
  | 7, 5, _, _, hle => omega
  | 7, 6, _, _, hle => omega
  | 7, 7, _, _, _ => exact basis_GA_b0_7_7_ok
  | _ + 8, _, hrv, _, _ => omega
  | _, _ + 8, _, hsv, _ => omega

end RechtReAMGM
