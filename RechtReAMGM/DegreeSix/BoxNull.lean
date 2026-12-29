module
/-
MIT License

Copyright (c) 2026 Bailian He

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Adapted from Bailian He's AutoMath/RechtReL7Core/Defs.lean, dotZ and kerCheck.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import RechtReAMGM.DegreeSix.Kronecker

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Core.Box

/-- Evaluate a row against the vector while bounding its coefficient sum. -/
def dotZ (b : Nat) : List ZPoly → List ZPoly → Rep
  | p :: r, q :: y => add (mul (ofPoly b p) (ofPoly b q)) (dotZ b r y)
  | _, _ => zero

/-- Use a bounded evaluation for each row equation and compare symmetric entries directly. -/
def ker (b k : Nat) (M : PMat) (y : List ZPoly) : Bool :=
  y.length == k && ZPoly.isPos (y.getD 0 []) &&
    (List.range k).all fun i => test b (dotZ b (M.getD i []) y) zero &&
      (List.range k).all fun j => Nat.ble j i || ZPoly.eqv (pentry M i j) (pentry M j i)

end RechtReAMGM.DegreeSix.Core.Box
