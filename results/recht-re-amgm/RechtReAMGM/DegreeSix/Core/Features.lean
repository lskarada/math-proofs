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

Port of Bailian He's AutoMath/RechtReL7Core/Features.lean. Local module names.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import RechtReAMGM.DegreeSix.Core.Defs

/-!
# The fourteen families of features

`featsH_mu` lists the features for the shape `(n - |mu|, mu)`, for words without marked letter
(`H = 0`) and with one marked letter (`H = 1`). The label strings have length at most three.
-/

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core

/-- The 9 features of the shape with second part `0`, no marked letter. -/
def feats0_0 : List Feat := [⟨[], [(1, [])]⟩, ⟨[0], [(1, [])]⟩, ⟨[0, 0], [(1, [])]⟩, ⟨[0, 1], [(1,
  [])]⟩, ⟨[0, 0, 0], [(1, [])]⟩, ⟨[0, 0, 1], [(1, [])]⟩, ⟨[0, 1, 0], [(1, [])]⟩, ⟨[0, 1, 1], [(1,
  [])]⟩, ⟨[0, 1, 2], [(1, [])]⟩]

/-- The 14 features of the shape with second part `1`, no marked letter. -/
def feats0_1 : List Feat := [⟨[0], [(1, [0])]⟩, ⟨[0, 0], [(1, [0])]⟩, ⟨[0, 1], [(1, [0])]⟩, ⟨[0,
  1], [(1, [1])]⟩, ⟨[0, 0, 0], [(1, [0])]⟩, ⟨[0, 0, 1], [(1, [0])]⟩, ⟨[0, 0, 1], [(1, [2])]⟩, ⟨[0,
  1, 0], [(1, [0])]⟩, ⟨[0, 1, 0], [(1, [1])]⟩, ⟨[0, 1, 1], [(1, [0])]⟩, ⟨[0, 1, 1], [(1, [1])]⟩,
  ⟨[0, 1, 2], [(1, [0])]⟩, ⟨[0, 1, 2], [(1, [1])]⟩, ⟨[0, 1, 2], [(1, [2])]⟩]

/-- The 7 features of the shape with second part `2`, no marked letter. -/
def feats0_2 : List Feat := [⟨[0, 1], [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[0, 0, 1], [(1, [0, 2]), (1,
  [2, 0])]⟩, ⟨[0, 1, 0], [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[0, 1, 1], [(1, [0, 1]), (1, [1, 0])]⟩,
  ⟨[0, 1, 2], [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[0, 1, 2], [(1, [0, 2]), (1, [2, 0])]⟩, ⟨[0, 1, 2],
  [(1, [1, 2]), (1, [2, 1])]⟩]

/-- The 7 features of the shape with second part `11`, no marked letter. -/
def feats0_11 : List Feat := [⟨[0, 1], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[0, 0, 1], [(1, [0, 2]),
  (-1, [2, 0])]⟩, ⟨[0, 1, 0], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[0, 1, 1], [(1, [0, 1]), (-1, [1,
  0])]⟩, ⟨[0, 1, 2], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[0, 1, 2], [(1, [0, 2]), (-1, [2, 0])]⟩, ⟨[0,
  1, 2], [(1, [1, 2]), (-1, [2, 1])]⟩]

/-- The 1 features of the shape with second part `3`, no marked letter. -/
def feats0_3 : List Feat := [⟨[0, 1, 2], [(1, [0, 1, 2]), (1, [0, 2, 1]), (1, [1, 0, 2]), (1, [2,
  0, 1]), (1, [1, 2, 0]), (1, [2, 1, 0])]⟩]

/-- The 2 features of the shape with second part `21`, no marked letter. -/
def feats0_21 : List Feat := [⟨[0, 1, 2], [(2, [0, 1, 2]), (1, [0, 2, 1]), (-2, [1, 0, 2]), (-1,
  [2, 0, 1]), (-1, [1, 2, 0]), (1, [2, 1, 0])]⟩, ⟨[0, 1, 2], [(1, [0, 1, 2]), (2, [0, 2, 1]), (-1,
  [1, 0, 2]), (-2, [2, 0, 1]), (1, [1, 2, 0]), (-1, [2, 1, 0])]⟩]

/-- The 1 features of the shape with second part `111`, no marked letter. -/
def feats0_111 : List Feat := [⟨[0, 1, 2], [(1, [0, 1, 2]), (-1, [0, 2, 1]), (-1, [1, 0, 2]), (1,
  [2, 0, 1]), (1, [1, 2, 0]), (-1, [2, 1, 0])]⟩]

/-- The 23 features of the shape with second part `0`, one marked letter. -/
def feats1_0 : List Feat := [⟨[], [(1, [])]⟩, ⟨[0], [(1, [])]⟩, ⟨[1], [(1, [])]⟩, ⟨[0, 0], [(1,
  [])]⟩, ⟨[0, 1], [(1, [])]⟩, ⟨[1, 0], [(1, [])]⟩, ⟨[1, 1], [(1, [])]⟩, ⟨[1, 2], [(1, [])]⟩, ⟨[0,
  0, 0], [(1, [])]⟩, ⟨[0, 0, 1], [(1, [])]⟩, ⟨[0, 1, 0], [(1, [])]⟩, ⟨[0, 1, 1], [(1, [])]⟩, ⟨[0,
  1, 2], [(1, [])]⟩, ⟨[1, 0, 0], [(1, [])]⟩, ⟨[1, 0, 1], [(1, [])]⟩, ⟨[1, 0, 2], [(1, [])]⟩, ⟨[1,
  1, 0], [(1, [])]⟩, ⟨[1, 1, 1], [(1, [])]⟩, ⟨[1, 1, 2], [(1, [])]⟩, ⟨[1, 2, 0], [(1, [])]⟩, ⟨[1,
  2, 1], [(1, [])]⟩, ⟨[1, 2, 2], [(1, [])]⟩, ⟨[1, 2, 3], [(1, [])]⟩]

/-- The 28 features of the shape with second part `1`, one marked letter. -/
def feats1_1 : List Feat := [⟨[1], [(1, [0])]⟩, ⟨[0, 1], [(1, [1])]⟩, ⟨[1, 0], [(1, [0])]⟩, ⟨[1,
  1], [(1, [0])]⟩, ⟨[1, 2], [(1, [0])]⟩, ⟨[1, 2], [(1, [1])]⟩, ⟨[0, 0, 1], [(1, [2])]⟩, ⟨[0, 1,
  0], [(1, [1])]⟩, ⟨[0, 1, 1], [(1, [1])]⟩, ⟨[0, 1, 2], [(1, [1])]⟩, ⟨[0, 1, 2], [(1, [2])]⟩, ⟨[1,
  0, 0], [(1, [0])]⟩, ⟨[1, 0, 1], [(1, [0])]⟩, ⟨[1, 0, 2], [(1, [0])]⟩, ⟨[1, 0, 2], [(1, [2])]⟩,
  ⟨[1, 1, 0], [(1, [0])]⟩, ⟨[1, 1, 1], [(1, [0])]⟩, ⟨[1, 1, 2], [(1, [0])]⟩, ⟨[1, 1, 2], [(1,
  [2])]⟩, ⟨[1, 2, 0], [(1, [0])]⟩, ⟨[1, 2, 0], [(1, [1])]⟩, ⟨[1, 2, 1], [(1, [0])]⟩, ⟨[1, 2, 1],
  [(1, [1])]⟩, ⟨[1, 2, 2], [(1, [0])]⟩, ⟨[1, 2, 2], [(1, [1])]⟩, ⟨[1, 2, 3], [(1, [0])]⟩, ⟨[1, 2,
  3], [(1, [1])]⟩, ⟨[1, 2, 3], [(1, [2])]⟩]

/-- The 10 features of the shape with second part `2`, one marked letter. -/
def feats1_2 : List Feat := [⟨[1, 2], [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[0, 1, 2], [(1, [1, 2]), (1,
  [2, 1])]⟩, ⟨[1, 0, 2], [(1, [0, 2]), (1, [2, 0])]⟩, ⟨[1, 1, 2], [(1, [0, 2]), (1, [2, 0])]⟩,
  ⟨[1, 2, 0], [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[1, 2, 1], [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[1, 2, 2],
  [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[1, 2, 3], [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[1, 2, 3], [(1, [0, 2]),
  (1, [2, 0])]⟩, ⟨[1, 2, 3], [(1, [1, 2]), (1, [2, 1])]⟩]

/-- The 10 features of the shape with second part `11`, one marked letter. -/
def feats1_11 : List Feat := [⟨[1, 2], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[0, 1, 2], [(1, [1, 2]),
  (-1, [2, 1])]⟩, ⟨[1, 0, 2], [(1, [0, 2]), (-1, [2, 0])]⟩, ⟨[1, 1, 2], [(1, [0, 2]), (-1, [2,
  0])]⟩, ⟨[1, 2, 0], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[1, 2, 1], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[1,
  2, 2], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[1, 2, 3], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[1, 2, 3], [(1,
  [0, 2]), (-1, [2, 0])]⟩, ⟨[1, 2, 3], [(1, [1, 2]), (-1, [2, 1])]⟩]

/-- The 1 features of the shape with second part `3`, one marked letter. -/
def feats1_3 : List Feat := [⟨[1, 2, 3], [(1, [0, 1, 2]), (1, [0, 2, 1]), (1, [1, 0, 2]), (1, [2,
  0, 1]), (1, [1, 2, 0]), (1, [2, 1, 0])]⟩]

/-- The 2 features of the shape with second part `21`, one marked letter. -/
def feats1_21 : List Feat := [⟨[1, 2, 3], [(2, [0, 1, 2]), (1, [0, 2, 1]), (-2, [1, 0, 2]), (-1,
  [2, 0, 1]), (-1, [1, 2, 0]), (1, [2, 1, 0])]⟩, ⟨[1, 2, 3], [(1, [0, 1, 2]), (2, [0, 2, 1]), (-1,
  [1, 0, 2]), (-2, [2, 0, 1]), (1, [1, 2, 0]), (-1, [2, 1, 0])]⟩]

/-- The 1 features of the shape with second part `111`, one marked letter. -/
def feats1_111 : List Feat := [⟨[1, 2, 3], [(1, [0, 1, 2]), (-1, [0, 2, 1]), (-1, [1, 0, 2]), (1,
  [2, 0, 1]), (1, [1, 2, 0]), (-1, [2, 1, 0])]⟩]

/-- All features with no marked letter are well formed. -/
theorem feats0_wf :
    feats0_0.all (Feat.wf 0 0) = true ∧
    feats0_1.all (Feat.wf 0 1) = true ∧
    feats0_2.all (Feat.wf 0 2) = true ∧
    feats0_11.all (Feat.wf 0 2) = true ∧
    feats0_3.all (Feat.wf 0 3) = true ∧
    feats0_21.all (Feat.wf 0 3) = true ∧
    feats0_111.all (Feat.wf 0 3) = true := by
  decide +kernel

/-- All features with one marked letter are well formed. -/
theorem feats1_wf :
    feats1_0.all (Feat.wf 1 0) = true ∧
    feats1_1.all (Feat.wf 1 1) = true ∧
    feats1_2.all (Feat.wf 1 2) = true ∧
    feats1_11.all (Feat.wf 1 2) = true ∧
    feats1_3.all (Feat.wf 1 3) = true ∧
    feats1_21.all (Feat.wf 1 3) = true ∧
    feats1_111.all (Feat.wf 1 3) = true := by
  decide +kernel

end RechtReAMGM.DegreeSix.Core
