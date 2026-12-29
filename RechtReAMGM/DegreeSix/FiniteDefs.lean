module

public import RechtReAMGM.DegreeSix.Core.Defs

/-!
# Finite checks for a degree-six certificate

The two trees and the matrix witnesses are data. This module defines the Boolean
tests without importing the analytic theory or evaluating a particular witness.
-/

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core

/-- An ordinary family uses only `ts`. A singular family also supplies a kernel
vector `y` and a witness `pt` for its principal minor at the endpoint. -/
structure NamedFam where
  fam : Fam
  ts : List IMat
  y : List ZPoly
  pt : IMat

/-- The length bound is on the stored polynomials, including any trailing zeros. -/
def NamedFam.coeffs (k : Nat) (M : PMat) (ts : List IMat) : Bool :=
  degLE ts.length M && (List.range ts.length).all fun r =>
    checkSDD k (coefMat r M) (ts.getD r [])

/-- In the singular case, use the point check at zero and the shifted minor
on the remaining integer arguments. -/
def NamedFam.ok (F : NamedFam) : Bool :=
  if F.y.isEmpty then
    NamedFam.coeffs F.fam.feats.length F.fam.M F.ts
  else
    decide (0 < F.fam.feats.length) &&
      kerCheck F.fam.feats.length F.fam.M F.y &&
      checkSDD (F.fam.feats.length - 1) (coefMat 0 (minorMat F.fam.M)) F.pt &&
      NamedFam.coeffs (F.fam.feats.length - 1) (shiftMat 1 (minorMat F.fam.M)) F.ts

/-- The two kernels, four scalar polynomials and two lists of witnessed families. -/
structure FiniteData where
  t₀ : IntTree
  t₁ : IntTree
  Q : ZPoly
  R : ZPoly
  D₀ : ZPoly
  D₁ : ZPoly
  a : List NamedFam
  b : List NamedFam

/-- All word lengths from zero through seven. -/
def wordGrid (t₀ t₁ : IntTree) (Q R : ZPoly) : Bool :=
  (List.range 8).all fun l => wordsAll t₀ t₁ 3 6 Q R (allRGS l)

/-- All sixteen ordered pairs of lengths, with the frame's base labels in use. -/
def frameGrid (t : IntTree) (D : ZPoly) (Fs : List Fam) (n₀ : Int) (h : Nat) : Bool :=
  (List.range 4).all fun i => (List.range 4).all fun j =>
    starAll t D Fs n₀ h i (rgsFrom (i + j) h)

/-- Positive denominators and the polynomial identity for the requested sign. -/
def FiniteData.scalars (W : FiniteData) (n₀ : Nat) (σ : Int) : Bool :=
  ZPoly.isPos W.Q && ZPoly.isPos W.D₀ && ZPoly.isPos W.D₁ &&
    ZPoly.eqv (ZPoly.mul W.R (ZPoly.ffact (Int.ofNat n₀) 6))
      (ZPoly.smul σ (ZPoly.mul W.Q (ZPoly.pow [Int.ofNat n₀, 1] 6)))

/-- Sufficient finite conditions for the signed certificate with cut length three. -/
def FiniteData.ok (W : FiniteData) (n₀ : Nat) (σ : Int) : Bool :=
  (W.scalars n₀ σ &&
    famsCheck 0 n₀ (W.a.map NamedFam.fam) &&
    famsCheck 1 n₀ (W.b.map NamedFam.fam)) &&
  (W.a.all NamedFam.ok && W.b.all NamedFam.ok) &&
  (wordGrid W.t₀ W.t₁ W.Q W.R &&
    frameGrid W.t₀ W.D₀ (W.a.map NamedFam.fam) (Int.ofNat n₀) 0 &&
    frameGrid W.t₁ W.D₁ (W.b.map NamedFam.fam) (Int.ofNat n₀) 1)

end RechtReAMGM.DegreeSix.Core
