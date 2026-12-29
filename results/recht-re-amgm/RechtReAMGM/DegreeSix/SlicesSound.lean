module

public import RechtReAMGM.DegreeSix.Slices
public import RechtReAMGM.DegreeSix.BoxStarSound

/-!
# Reassembling the finite checks

The induction joins each verified slice to a verified tail. The empty-tail
check supplies the initial tail even when the last slice has fewer than w rows.
-/

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core

def Every (p : Nat → Bool) (k : Nat) : Prop := ∀ i < k, p i = true

theorem every0 (p : Nat → Bool) : Every p 0 :=
  fun i hi => absurd hi (Nat.not_lt_zero i)

theorem Every.next {p : Nat → Bool} {k : Nat} (h : Every p k) (a : p k = true) :
    Every p (k + 1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
  · exact h i hlt
  · exact a

theorem all_of_parts {xs : List (List Nat)} {w k : Nat} (f : List Nat → Bool)
    (he : doneSlices xs w k = true)
    (hp : Every (fun r => (slice xs w r).all f) k) : xs.all f = true := by
  have ht : (xs.drop (k * w)).all f = true := by
    unfold doneSlices at he
    rw [List.isEmpty_iff.mp he, List.all_nil]
  clear he
  revert hp ht
  induction k with
  | zero =>
    intro _ ht
    simpa only [Nat.zero_mul, List.drop_zero] using ht
  | succ k ih =>
    intro hp ht
    apply ih (fun r hr => hp r (Nat.lt_succ_of_lt hr))
    have hc : ((xs.drop (k * w)).take w).all f = true := hp k (Nat.lt_succ_self k)
    rw [← List.take_append_drop w (xs.drop (k * w)), List.all_append,
      List.drop_drop, ← Nat.succ_mul, ht, hc]
    rfl

theorem words_of_parts {W : FiniteData} {l w k : Nat}
    (he : doneSlices (allRGS l) w k = true) (hp : Every (wordPart W l w) k) :
    wordsAll W.t₀ W.t₁ 3 6 W.Q W.R (allRGS l) = true := by
  unfold wordsAll
  refine all_of_parts _ he ?_
  exact hp

theorem frames_of_parts {b : Nat} {t : IntTree} {D : ZPoly} {Fs : List Fam} {n₀ : Int}
    {h i j w k : Nat} (he : doneSlices (rgsFrom (i + j) h) w k = true)
    (hp : Every (framePart b t D Fs n₀ h i j w) k) :
    starAll t D Fs n₀ h i (rgsFrom (i + j) h) = true := by
  apply Box.starAll_sound (b := b)
  unfold Box.starAll
  refine all_of_parts _ he ?_
  exact hp

end RechtReAMGM.DegreeSix.Core
