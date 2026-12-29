module

public import RechtReAMGM.DegreeSix.Balanced

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Core.Box

/-- Horner evaluation of the substitution `s ↦ 1 + s`, carrying a coefficient bound. -/
def shift (b : Nat) : ZPoly → Rep
  | [] => zero
  | c :: p => add (ofPoly b [c]) (mul (ofPoly b [1, 1]) (shift b p))

def shiftOK (h : Nat) (M : PMat) : Bool :=
  M.all fun r => r.all fun p => Nat.blt (shift (Nat.mul 2 h) p).2 h

/-- The dense product pads a nonempty input with one trailing zero. -/
def shiftEntry (h : Nat) : ZPoly → ZPoly
  | [] => []
  | c :: p => decode h ((c :: p).length + 1) (shift (Nat.mul 2 h) (c :: p)).1

def shifted (h : Nat) (M : PMat) : PMat :=
  M.map (List.map (shiftEntry h))

end RechtReAMGM.DegreeSix.Core.Box
