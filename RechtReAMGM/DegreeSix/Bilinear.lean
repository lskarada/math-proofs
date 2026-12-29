module

public import RechtReAMGM.DegreeSix.Kronecker

/-!
# Two successive row combinations

Use the same base throughout so that each row of the second matrix can
be encoded once, before taking either linear combination.
-/

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Core.Box

def lin : List Int → List Rep → Rep
  | [], _ => zero
  | _ :: _, [] => zero
  | c :: cs, x :: xs => add (smul c x) (lin cs xs)

def action (b : Nat) (C T : IMat) (r : List Int) : Rep :=
  lin r (C.map fun c => lin c (T.map (ofPoly b)))

end RechtReAMGM.DegreeSix.Core.Box
