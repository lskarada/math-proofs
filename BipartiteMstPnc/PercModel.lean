module

public import BipartiteMstPnc.PercolationDefs
public import Mathlib.Data.Fintype.Sum

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace CorePerc

abbrev Small (m : ℕ) := Fin m × Fin m → Bool
abbrev Full (m : ℕ) := Option (Fin m) × Option (Fin m) → Bool
abbrev Vert (m : ℕ) := Fin m ⊕ Fin m
abbrev Part (m : ℕ) := Finset (Vert m)
abbrev Bits (m : ℕ) := Fin m → Bool
variable {m : ℕ}

def left (C : Part m) := Finset.univ.filter fun i : Fin m => Sum.inl i ∈ C
def right (C : Part m) := Finset.univ.filter fun j : Fin m => Sum.inr j ∈ C
def block (H : Small m) (z : Vert m) : Part m := Finset.univ.filter (linked H z)
def hit (s : Finset (Fin m)) (u : Bits m) : Prop := ∃ j ∈ s, u j = true

def bit (P : Prop) : ℝ := if P then 1 else 0

def clean (H : Small m) (u v : Bits m) : Prop :=
  ∀ C ∈ coreParts H, ¬ (hit (right C) u ∧ hit (left C) v)

def diff (C : Part m) : ℝ := ((left C).card : ℝ) - (right C).card

def score (H : Small m) (u v : Bits m) : ℝ :=
  bit (clean H u v) *
    ∑ C ∈ coreParts H, diff C * (bit (hit (left C) v) - bit (hit (right C) u))

def factor (q : ℝ) (C : Part m) : ℝ :=
  q ^ (left C).card + q ^ (right C).card - q ^ ((left C).card + (right C).card)

def payment (q : ℝ) (H : Small m) : ℝ :=
  ∑ C ∈ coreParts H, diff C * (q ^ (right C).card - q ^ (left C).card) *
    ∏ F ∈ (coreParts H).erase C, factor q F

def joinGraph (H : Small m) (u v : Bits m) (b : Bool) : Full m
  | (none, none) => b
  | (none, some j) => u j
  | (some i, none) => v i
  | (some i, some j) => H (i,j)

def markScore (w : Full m) : ℝ :=
  bit (¬linked w (.inl none) (.inr none)) *
    ((∑ i : Fin m, (bit (linked w (.inl (some i)) (.inr none)) -
        bit (linked w (.inl (some i)) (.inl none)))) +
     ∑ j : Fin m, (bit (linked w (.inr (some j)) (.inl none)) -
        bit (linked w (.inr (some j)) (.inr none))))

end CorePerc
