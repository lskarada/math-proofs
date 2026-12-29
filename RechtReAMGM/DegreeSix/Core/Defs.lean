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

/-!
# Executable definitions

All functions that the kernel evaluates in a certificate, and the checks built from them. They are
structurally recursive, work on lists of integers and natural numbers, and use the integer
operations directly instead of the overloaded notation, which makes `decide +kernel` faster.

This module does not import Mathlib. Modules that only evaluate checks can import it alone and then
need little memory. The meaning of the checks is proved in the other modules of the core.
-/

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core

variable {β : Type _} [DecidableEq β]

/-! ### The polynomials -/

/-- A polynomial with integer coefficients, constant term first. -/
abbrev ZPoly := List Int

namespace ZPoly

/-- Sum. -/
def add : ZPoly → ZPoly → ZPoly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => Int.add a b :: add p q

/-- Product with an integer. -/
def smul (c : Int) : ZPoly → ZPoly
  | [] => []
  | a :: p => Int.mul c a :: smul c p

/-- Product. -/
def mul : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | a :: p, q => add (smul a q) (Int.ofNat 0 :: mul p q)

/-- The falling factorial `(s + a) (s + a - 1) ⋯ (s + a - k + 1)`. -/
def ffact (a : Int) : Nat → ZPoly
  | 0 => [1]
  | k + 1 => mul [a, 1] (ffact (a - 1) k)

/-- The polynomial `p (s + a)`. -/
def shift (a : Int) : ZPoly → ZPoly
  | [] => []
  | c :: p => add [c] (mul [a, 1] (shift a p))

/-- All coefficients are zero. -/
def isZero : ZPoly → Bool
  | [] => true
  | a :: p => a == 0 && isZero p

/-- Equality up to trailing zeros. -/
def eqv : ZPoly → ZPoly → Bool
  | [], q => isZero q
  | a :: p, [] => isZero (a :: p)
  | a :: p, b :: q => a == b && eqv p q

/-- All coefficients are nonnegative. -/
def allNonneg : ZPoly → Bool
  | [] => true
  | a :: p => decide (0 ≤ a) && allNonneg p

/-- All coefficients are nonnegative and the constant term is positive. -/
def isPos : ZPoly → Bool
  | [] => false
  | a :: p => decide (0 < a) && allNonneg p

end ZPoly

/-! ### Diagonal dominance -/

/-- Integer matrices as lists of rows. -/
abbrev IMat := List (List Int)

/-- Dot product. -/
def dot : List Int → List Int → Int
  | a :: as, b :: bs => Int.add (Int.mul a b) (dot as bs)
  | [], _ => Int.ofNat 0
  | _ :: _, [] => Int.ofNat 0

/-- The transpose of a matrix with `k` columns. -/
def transpose : Nat → IMat → IMat
  | 0, _ => []
  | k + 1, A => A.map (fun r => r.headD 0) :: transpose k (A.map List.tail)

/-- The product of `A` with the transpose of `Bt`. -/
def mulT (A Bt : IMat) : IMat := A.map fun r => Bt.map (dot r)

/-- Sum of absolute values. -/
def sumAbs : List Int → Nat
  | [] => 0
  | a :: as => Nat.add a.natAbs (sumAbs as)

/-- Rows `i, i + 1, …` satisfy `∑ j, |B i j| ≤ 2 * B i i`. -/
def rowsDD : IMat → Nat → Bool
  | [], _ => true
  | r :: rs, i => decide (Int.ofNat (sumAbs r) ≤ Int.mul 2 (r.getD i 0)) && rowsDD rs (i + 1)

/-- Rows `i, i + 1, …` vanish to the right of the diagonal and are positive on it. -/
def lowerPos : IMat → Nat → Bool
  | [], _ => true
  | r :: rs, i => ZPoly.isZero (r.drop (i + 1)) && decide (0 < r.getD i 0) && lowerPos rs (i + 1)

/-- `C` is a symmetric `k × k` matrix, `T` is lower triangular with positive diagonal, and
`Tᵀ * C * T` is diagonally dominant. -/
def checkSDD (k : Nat) (C T : IMat) : Bool :=
  C.length == k && C.all (fun r => r.length == k) && C == transpose k C && T.length == k &&
    lowerPos T 0 && rowsDD (mulT (mulT (transpose k T) C) (transpose k T)) 0

/-- Matrices of polynomials as lists of rows. -/
abbrev PMat := List (List ZPoly)

/-- The entry at `(i, j)`, zero outside the matrix. -/
def pentry (N : PMat) (i j : Nat) : ZPoly := (N.getD i []).getD j []

/-- The matrix of the coefficients of degree `r`. -/
def coefMat (r : Nat) (N : PMat) : IMat := N.map (List.map fun p => p.getD r 0)

/-- All entries have at most `D` coefficients. -/
def degLE (D : Nat) (N : PMat) : Bool := N.all fun r => r.all fun p => Nat.ble p.length D

/-! ### Word patterns -/

/-- The labels of the letters of a word, when the letters of `s` were seen before. -/
def canonFrom : List β → List β → List Nat
  | _, [] => []
  | s, x :: w => s.idxOf x :: canonFrom (if x ∈ s then s else s ++ [x]) w

/-- The restricted growth string of a word. -/
def canon (w : List Nat) : List Nat := canonFrom [] w

/-- The label strings of length `L` when `k` labels are in use. -/
def rgsFrom : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | L + 1, k => (List.range (k + 1)).flatMap fun x =>
      (rgsFrom L (if x < k then k else k + 1)).map (List.cons x)

/-- The restricted growth strings of length `L`. -/
def allRGS (L : Nat) : List (List Nat) := rgsFrom L 0

/-- A numerical key of a pair of label strings, in base eight. -/
def code (u v : List Nat) : Nat :=
  v.foldl (fun c x => Nat.add (Nat.mul 8 c) (Nat.succ x))
    (Nat.mul 8 (u.foldl (fun c x => Nat.add (Nat.mul 8 c) (Nat.succ x)) 0))

/-- A binary search tree with polynomial values. -/
inductive IntTree where
  /-- The empty tree. -/
  | leaf : IntTree
  /-- A node with key, value and two subtrees. -/
  | node : Nat → ZPoly → IntTree → IntTree → IntTree

/-- The value stored at a key, or `0`. -/
def IntTree.find : IntTree → Nat → ZPoly
  | .leaf, _ => []
  | .node k p l r, x => bif Nat.beq x k then p else bif Nat.blt x k then l.find x else r.find x

/-- The value of a kernel at two words. It depends only on the labels, so it is invariant under
renaming of letters. -/
def kval (t : IntTree) (b u v : List β) : ZPoly :=
  t.find (code ((canonFrom b (u ++ v)).take u.length) ((canonFrom b (u ++ v)).drop u.length))

/-- `none` if some `X i` equals some `Y j` with `i ≠ j`; otherwise the number of `i` with
`X i ≠ Y i`. -/
def gramQ : List β → List β → Option Nat
  | [], [] => some 0
  | x :: X, y :: Y => if x ∈ Y ∨ y ∈ X then none else
      match gramQ X Y with
      | none => none
      | some q => some (if x = y then q else q + 1)
  | _, _ => none

/-! ### Features and the frame identity -/

/-- A pattern and a formal combination of position lists. -/
structure Feat where
  /-- The labels of the words on which the feature is supported. -/
  pat : List Nat
  /-- Coefficients and position lists. -/
  terms : List (Int × List Nat)

/-- A family of features at frames of length `c`, a scalar factor and a matrix. -/
structure Fam where
  /-- The number of pairs in a frame. -/
  c : Nat
  /-- The features. -/
  feats : List Feat
  /-- The scalar factor. -/
  E : ZPoly
  /-- The matrix, indexed by the features. -/
  M : PMat

/-- The letters of a word at the given positions. -/
def pick (u : List β) : List Nat → List β
  | [] => []
  | i :: pos => match u[i]? with
    | some x => x :: pick u pos
    | none => pick u pos

/-- The sign `(-1) ^ q`. -/
def sgn : Nat → Int
  | 0 => 1
  | q + 1 => Int.neg (sgn q)

/-- The sum over frames of the product of two frame values, as a polynomial in `s`, when the number
of letters outside the base is `s + a`. -/
def gramZ (a : Int) (X Y : List β) : ZPoly :=
  match gramQ X Y with
  | none => []
  | some q => ZPoly.smul (Int.mul (sgn q) (Int.ofNat (Nat.pow 2 X.length)))
      (ZPoly.ffact (a - Int.ofNat (X.length + q)) (X.length - q))

/-- The contribution of one position list on the left. -/
def termZ (a : Int) (X v : List β) : List (Int × List Nat) → ZPoly
  | [] => []
  | t :: ts => ZPoly.add (ZPoly.smul t.1 (gramZ a X (pick v t.2))) (termZ a X v ts)

/-- The Gram polynomial of two features at two words that have their patterns. -/
def termsZ (a : Int) (u v : List β) (tb : List (Int × List Nat)) : List (Int × List Nat) → ZPoly
  | [] => []
  | t :: ts => ZPoly.add (ZPoly.smul t.1 (termZ a (pick u t.2) v tb)) (termsZ a u v tb ts)

/-- One row of the matrix against the features of the second word. -/
def rowZ (a : Int) (pv : List Nat) (u v : List β) (ta : List (Int × List Nat)) :
    List Feat → List ZPoly → ZPoly
  | g :: gs, m :: ms => if g.pat = pv then
      ZPoly.add (ZPoly.mul (termsZ a u v g.terms ta) m) (rowZ a pv u v ta gs ms)
    else rowZ a pv u v ta gs ms
  | _, _ => []

/-- The sum over all pairs of features. -/
def matZ (a : Int) (pu pv : List Nat) (u v : List β) (gs : List Feat) : List Feat → PMat → ZPoly
  | f :: fs, r :: rs => if f.pat = pu then
      ZPoly.add (rowZ a pv u v f.terms gs r) (matZ a pu pv u v gs fs rs)
    else matZ a pu pv u v gs fs rs
  | _, _ => []

/-- The right-hand side of the frame identity. -/
def starRHS (a : Int) (b u v : List β) : List Fam → ZPoly
  | [] => []
  | F :: Fs => ZPoly.add
      (ZPoly.mul F.E (matZ a (canonFrom b u) (canonFrom b v) u v F.feats F.feats F.M))
      (starRHS a b u v Fs)

/-- Every position list of the feature selects `c` different letters that are not marked. -/
def Feat.wf (h c : Nat) (f : Feat) : Bool :=
  f.terms.all fun t => (pick f.pat t.2).length == c &&
    (pick f.pat t.2).all (fun x => Nat.ble h x) && decide (pick f.pat t.2).Nodup

/-- All features of the family are well formed. -/
def Fam.wf (h : Nat) (F : Fam) : Bool := F.feats.all (Feat.wf h F.c)

/-- The frame identity at one pair of label strings. -/
def starCheck (t : IntTree) (D : ZPoly) (Fs : List Fam) (n₀ : Int) (h : Nat) (u v : List Nat) : Bool :=
  ZPoly.eqv (ZPoly.mul D (kval t (List.range h) u v))
    (starRHS (n₀ - Int.ofNat h) (List.range h) u v Fs)

/-- The frame identity for a list of label strings, cut after `i` letters. -/
def starAll (t : IntTree) (D : ZPoly) (Fs : List Fam) (n₀ : Int) (h i : Nat) (ws : List (List Nat)) :
    Bool :=
  ws.all fun w => starCheck t D Fs n₀ h (w.take i) (w.drop i)

/-- The frame identity on all patterns of pairs of words of length at most `L`. -/
def StarOk (t : IntTree) (D : ZPoly) (Fs : List Fam) (n₀ : Int) (h L : Nat) : Prop :=
  ∀ i ≤ L, ∀ j ≤ L, starAll t D Fs n₀ h i (rgsFrom (i + j) h) = true

/-! ### Singular and shifted matrices -/

/-- The matrix in the variable `s - a`. -/
def shiftMat (a : Int) (N : PMat) : PMat := N.map (List.map (ZPoly.shift a))

/-- The matrix without the first row and column. -/
def minorMat (N : PMat) : PMat := N.tail.map List.tail

/-- The product of a row with a vector. -/
def dotZ : List ZPoly → List ZPoly → ZPoly
  | p :: r, q :: y => ZPoly.add (ZPoly.mul p q) (dotZ r y)
  | _, _ => []

/-- The `k × k` matrix is symmetric, `y` is in its kernel, and `y 0` is positive for `s ≥ 0`. -/
def kerCheck (k : Nat) (N : PMat) (y : List ZPoly) : Bool :=
  y.length == k && ZPoly.isPos (y.getD 0 []) &&
    (List.range k).all fun i => ZPoly.isZero (dotZ (N.getD i []) y) &&
      (List.range k).all fun j => Nat.ble j i || ZPoly.eqv (pentry N i j) (pentry N j i)

/-! ### The word identity -/

/-- The polynomial `p` if both words have length at most `L`, and `0` otherwise. -/
def gate (L : Nat) (u v : List β) (p : ZPoly) : ZPoly :=
  bif Nat.ble u.length L && Nat.ble v.length L then p else []

/-- The contribution of the cut in front of a word `v`, with reversed left part `u`, and the letter
after the cut in the middle. -/
def coefMid (t₀ t₁ : IntTree) (L : Nat) (u : List β) : List β → ZPoly
  | [] => []
  | x :: v => gate L u v (ZPoly.add (kval t₁ [x] u v) (ZPoly.smul (-1) (kval t₀ [] u v)))

/-- The coefficient of a word. -/
def coefZ (t₀ t₁ : IntTree) (L : Nat) (w : List β) : ZPoly :=
  (List.range (w.length + 1)).foldr (fun i p => ZPoly.add
    (ZPoly.add (gate L (w.take i).reverse (w.drop i) (kval t₀ [] (w.take i).reverse (w.drop i)))
      (coefMid t₀ t₁ L (w.take i).reverse (w.drop i))) p) []

/-- The coefficients of `Q + R • distinctSum m A` at a label string. -/
def targetZ (m : Nat) (Q R : ZPoly) (w : List Nat) : ZPoly :=
  if w = [] then Q else if w = List.range m then R else []

/-- The identity for a list of label strings. -/
def wordsAll (t₀ t₁ : IntTree) (L m : Nat) (Q R : ZPoly) (ws : List (List Nat)) : Bool :=
  ws.all fun w => ZPoly.eqv (coefZ t₀ t₁ L w) (targetZ m Q R w)

/-- The identity on all patterns. -/
def WordsOk (t₀ t₁ : IntTree) (L m : Nat) (Q R : ZPoly) : Prop :=
  ∀ l ≤ 2 * L + 1, wordsAll t₀ t₁ L m Q R (allRGS l) = true

/-! ### Scalars -/

/-- Powers of a polynomial. -/
def ZPoly.pow (p : ZPoly) : Nat → ZPoly
  | 0 => [1]
  | k + 1 => ZPoly.mul p (ZPoly.pow p k)

/-- The checks on the families that do not involve positive matrices. -/
def famsCheck (h n₀ : Nat) (Fs : List Fam) : Bool :=
  Fs.all fun F => F.wf h && Nat.ble (h + 2 * F.c) n₀ && ZPoly.allNonneg F.E

end RechtReAMGM.DegreeSix.Core
