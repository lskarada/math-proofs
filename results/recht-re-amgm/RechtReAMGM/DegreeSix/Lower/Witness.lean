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

public import RechtReAMGM.DegreeSix.Lower.Lookup
public import RechtReAMGM.DegreeSix.Lower.Families0
public import RechtReAMGM.DegreeSix.Lower.Families1

/-!
The finite degree-six witness. This file contains data only.
-/

@[expose] public section

namespace RechtReAMGM.DegreeSix.Lower.CertData

open RechtReAMGM.DegreeSix.Core

def scalarQ : ZPoly := [41287680, 50282496, 24891392, 6420480, 911360, 67584, 2048]
def scalarR : ZPoly := [536870912, 402653184, 125829120, 20971520, 1966080, 98304, 2048]
def denom0 : ZPoly := [967680, 573696, 125712, 12096, 432]
def group0 : List NamedFam := [f0_0, f0_1, f0_2, f0_11, f0_3, f0_21, f0_111]
def denom1 : ZPoly := [725760, 914112, 430272, 96336, 10368, 432]
def group1 : List NamedFam := [f1_0, f1_1, f1_2, f1_11, f1_3, f1_21, f1_111]

def witness : FiniteData := ⟨tree0, tree1, scalarQ, scalarR, denom0, denom1, group0, group1⟩

end RechtReAMGM.DegreeSix.Lower.CertData
