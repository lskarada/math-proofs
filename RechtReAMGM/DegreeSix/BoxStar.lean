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

Port of Bailian He's AutoMath/RechtReL7Core/Defs.lean. Local module names.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import RechtReAMGM.DegreeSix.Kronecker

/-!
# Frame identities at one integer base

Adapted from the frame evaluator in Bailian He's Defs.lean, credited above.
Keep the short Gram polynomials in coefficient form. At the matrix products
and all subsequent operations, carry only a value and a coefficient bound.
-/

@[expose] public section

-- LAYER_B_EVALUATOR
namespace RechtReAMGM.DegreeSix.Core.Box

variable {β : Type _} [DecidableEq β]

def rowZ (b : Nat) (a : Int) (pv : List Nat) (u v : List β) (ta : List (Int × List Nat)) :
    List Feat → List ZPoly → Rep
  | g :: gs, m :: ms => if g.pat = pv then
      add (mul (ofPoly b (termsZ a u v g.terms ta)) (ofPoly b m)) (rowZ b a pv u v ta gs ms)
    else rowZ b a pv u v ta gs ms
  | _, _ => zero

def matZ (b : Nat) (a : Int) (pu pv : List Nat) (u v : List β) (gs : List Feat) :
    List Feat → PMat → Rep
  | f :: fs, r :: rs => if f.pat = pu then
      add (rowZ b a pv u v f.terms gs r) (matZ b a pu pv u v gs fs rs)
    else matZ b a pu pv u v gs fs rs
  | _, _ => zero

def starRHS (b : Nat) (a : Int) (bs u v : List β) : List Fam → Rep
  | [] => zero
  | F :: Fs => add
      (mul (ofPoly b F.E) (matZ b a (canonFrom bs u) (canonFrom bs v) u v F.feats F.feats F.M))
      (starRHS b a bs u v Fs)

def starCheck (b : Nat) (t : IntTree) (D : ZPoly) (Fs : List Fam) (n₀ : Int) (h : Nat)
    (u v : List Nat) : Bool :=
  test b (mul (ofPoly b D) (ofPoly b (kval t (List.range h) u v)))
    (starRHS b (n₀ - Int.ofNat h) (List.range h) u v Fs)

def starAll (b : Nat) (t : IntTree) (D : ZPoly) (Fs : List Fam) (n₀ : Int) (h i : Nat)
    (ws : List (List Nat)) : Bool :=
  ws.all fun w => starCheck b t D Fs n₀ h (w.take i) (w.drop i)

end RechtReAMGM.DegreeSix.Core.Box
