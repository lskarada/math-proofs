module

public import BipartiteMstPnc.Finite.Test

-- LAYER_B_EVALUATOR

@[expose] public section

namespace MstDisjoint

/-- Test the strict gap at every size from `lo` through `hi` when `lo ≤ hi`. -/
def gapsOK (L D z : Nat) (T : Nat → Nat → Nat) (lo hi : Nat) : Bool :=
  fastAll (fun i => gapOK L D z T (Nat.add i lo)) (Nat.succ (Nat.sub hi lo))

end MstDisjoint
