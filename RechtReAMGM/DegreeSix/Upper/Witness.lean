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

Re-encoded data from HABAI182/recht-re-m4, 36cd145e87dd2099d10a62d882464832fb299ac5.
-/

public import RechtReAMGM.DegreeSix.Upper.Lookup
public import RechtReAMGM.DegreeSix.Upper.Families0
public import RechtReAMGM.DegreeSix.Upper.Families1

/-!
The finite degree-six witness. This file contains data only.
-/

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData

open RechtReAMGM.DegreeSix.Core

def scalarQ : ZPoly :=
  [99131719680, 214549364736, 202759208960, 110605967360, 38691430400, 9093259264, 1457348608,
    157573120, 11018240, 450560, 8192]
def scalarR : ZPoly :=
  [-2314037239808, -3305767485440, -2125136240640, -809575710720, -202393927680, -34696101888,
    -4130488320, -337182720, -18063360, -573440, -8192]
def denom0 : ZPoly := [72576, 40608, 7344, 432]
def group0 : List NamedFam := [f0_0, f0_1, f0_2, f0_11, f0_3, f0_21, f0_111]
def denom1 : ZPoly :=
  [6275792960640, 20306672936928, 28381597700400, 23248895600448, 12632599963872, 4855339002528,
    1368614139984, 288516961152, 45838602432, 5473746720, 484430544, 30853440, 1338336, 35424,
    432]
def group1 : List NamedFam := [f1_0, f1_1, f1_2, f1_11, f1_3, f1_21, f1_111]

def witness : FiniteData := ⟨tree0, tree1, scalarQ, scalarR, denom0, denom1, group0, group1⟩

end RechtReAMGM.DegreeSix.Upper.CertData
