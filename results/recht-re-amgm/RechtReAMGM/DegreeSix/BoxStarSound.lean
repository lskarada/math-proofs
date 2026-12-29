module

public import RechtReAMGM.DegreeSix.BoxStar
public import RechtReAMGM.DegreeSix.KroneckerSound

/-!
# Transport of boxed frame checks

At each step of the evaluator the box represents the original polynomial.
The base and the coefficient bound are compared only at the final equality.
-/

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core.Box

variable {β : Type _} [DecidableEq β]

theorem good_rowZ (b : Nat) (a : Int) (pv : List Nat) (u v : List β)
    (ta : List (Int × List Nat)) (gs : List Feat) (ms : List ZPoly) :
    Good b (Core.rowZ a pv u v ta gs ms) (Box.rowZ b a pv u v ta gs ms) := by
  induction gs generalizing ms with
  | nil => cases ms <;> exact good_zero b
  | cons g gs ih =>
    cases ms with
    | nil => exact good_zero b
    | cons m ms =>
      by_cases e : g.pat = pv
      · simp only [Core.rowZ, Box.rowZ, ite_eq_left e]
        exact ((good_ofPoly b (termsZ a u v g.terms ta)).mul (good_ofPoly b m)).add (ih ms)
      · simp only [Core.rowZ, Box.rowZ, ite_eq_right e]
        exact ih ms

theorem good_matZ (b : Nat) (a : Int) (pu pv : List Nat) (u v : List β)
    (gs fs : List Feat) (rs : PMat) :
    Good b (Core.matZ a pu pv u v gs fs rs) (Box.matZ b a pu pv u v gs fs rs) := by
  induction fs generalizing rs with
  | nil => cases rs <;> exact good_zero b
  | cons f fs ih =>
    cases rs with
    | nil => exact good_zero b
    | cons r rs =>
      by_cases e : f.pat = pu
      · simp only [Core.matZ, Box.matZ, ite_eq_left e]
        exact (good_rowZ b a pv u v f.terms gs r).add (ih rs)
      · simp only [Core.matZ, Box.matZ, ite_eq_right e]
        exact ih rs

theorem good_starRHS (b : Nat) (a : Int) (bs u v : List β) (Fs : List Fam) :
    Good b (Core.starRHS a bs u v Fs) (Box.starRHS b a bs u v Fs) := by
  induction Fs with
  | nil => exact good_zero b
  | cons F Fs ih =>
    rw [Core.starRHS, Box.starRHS]
    exact ((good_ofPoly b F.E).mul
      (good_matZ b a (canonFrom bs u) (canonFrom bs v) u v F.feats F.feats F.M)).add ih

theorem starCheck_sound {b : Nat} {t : IntTree} {D : ZPoly} {Fs : List Fam} {n₀ : Int}
    {h : Nat} {u v : List Nat} (ht : Box.starCheck b t D Fs n₀ h u v = true) :
    Core.starCheck t D Fs n₀ h u v = true :=
  test_sound ((good_ofPoly b D).mul (good_ofPoly b (kval t (List.range h) u v)))
    (good_starRHS b (n₀ - Int.ofNat h) (List.range h) u v Fs) ht

/-- A passing boxed check certifies the original list of frame identities. -/
theorem starAll_sound {b : Nat} {t : IntTree} {D : ZPoly} {Fs : List Fam} {n₀ : Int}
    {h i : Nat} {ws : List (List Nat)} (ht : Box.starAll b t D Fs n₀ h i ws = true) :
    Core.starAll t D Fs n₀ h i ws = true := by
  rw [Box.starAll, List.all_eq_true] at ht
  rw [Core.starAll, List.all_eq_true]
  intro w hw
  exact starCheck_sound (ht w hw)

end RechtReAMGM.DegreeSix.Core.Box
