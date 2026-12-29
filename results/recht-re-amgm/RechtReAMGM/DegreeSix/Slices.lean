module

public import RechtReAMGM.DegreeSix.FiniteDefs
public import RechtReAMGM.DegreeSix.BoxStar

/-!
# Slices of the word and frame lists

Slice indices start at zero. The final slice may be short. A separate check
certifies that there are no remaining patterns after the last slice.
-/

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Core

def slice (xs : List (List Nat)) (w r : Nat) : List (List Nat) :=
  (xs.drop (r * w)).take w

def doneSlices (xs : List (List Nat)) (w k : Nat) : Bool :=
  (xs.drop (k * w)).isEmpty

def wordPart (W : FiniteData) (l w r : Nat) : Bool :=
  wordsAll W.t₀ W.t₁ 3 6 W.Q W.R (slice (allRGS l) w r)

def framePart (b : Nat) (t : IntTree) (D : ZPoly) (Fs : List Fam) (n₀ : Int)
    (h i j w r : Nat) : Bool :=
  Box.starAll b t D Fs n₀ h i (slice (rgsFrom (i + j) h) w r)

end RechtReAMGM.DegreeSix.Core
