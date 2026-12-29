module

public import BipartiteMstPnc.RectDefs
public import BipartiteMstPnc.WeightDefs
public import BipartiteMstPnc.PercolationDefs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
open BipartiteMST MeasureTheory
open scoped Classical
namespace Rect
variable {A B : Type} [Fintype A] [Fintype B]

abbrev Graph (A B : Type) := A × B → Bool
abbrev Part (A B : Type) := Finset (A ⊕ B)
abbrev Forest (A B : Type) := Finset (A × B)

def pool {E : Type} [Fintype E] (w : E → Bool) : Finset E :=
  Finset.univ.filter fun e => w e = false

def reveal {E : Type} (w : E → Bool) (e : E) : E → Bool :=
  fun f => if f = e then true else w f

def flow {E : Type} [Fintype E] (f : (E → Bool) → ℝ) (t : ℝ) : ℝ :=
  ∑ w, (∏ e, if w e then 1 - Real.exp (-t) else Real.exp (-t)) * f w

def value {E : Type} [Fintype E] (f : (E → Bool) → ℝ) : ℝ := ∫ t in Set.Ioi (0 : ℝ), flow f t

def left (C : Part A B) := Finset.univ.filter fun i : A => Sum.inl i ∈ C
def right (C : Part A B) := Finset.univ.filter fun j : B => Sum.inr j ∈ C
def a (C : Part A B) : ℝ := (left C).card
def b (C : Part A B) : ℝ := (right C).card
def comp (S : Graph A B) (x : A ⊕ B) : Part A B := Finset.univ.filter (linked S x)
def cross (S : Graph A B) (e : A × B) : Prop := ¬ linked S (.inl e.1) (.inr e.2)

def K (S : Graph A B) : ℝ := ((rectParts S).card : ℝ) - 1
def Z (S : Graph A B) : ℝ := ∑ e, if cross S e then (1 : ℝ) else 0
def W (S : Graph A B) : ℝ := ∑ C ∈ rectParts S,
  ((Fintype.card B : ℝ) * a C - (Fintype.card A : ℝ) * b C) ^ 2

def deg (T : Forest A B) (v : A ⊕ B) : ℝ :=
  (T.filter fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v).card

def phi (T : Forest A B) : ℝ :=
  (Fintype.card A : ℝ)^2 * (∑ i, deg T (.inl i) * (deg T (.inl i) - 1)) +
  (Fintype.card B : ℝ)^2 * (∑ j, deg T (.inr j) * (deg T (.inr j) - 1))

def reward (S : Graph A B) : ℝ :=
  let r : ℝ := Fintype.card A
  let s : ℝ := Fintype.card B
  2 * (r+s)^2 * Z S - 2*r*s*(r+s)*K S - 2*W S

def takeEdge (S : Graph A B) (F : Forest A B) (e : A × B) : Forest A B :=
  if cross S e then insert e F else F

structure Inv (S : Graph A B) (F : Forest A B) : Prop where
  seen : ∀ e ∈ F, S e = true
  rows : ∀ C ∈ rectParts S, ∑ i ∈ left C, deg F (.inl i) = a C + b C - 1
  cols : ∀ C ∈ rectParts S, ∑ j ∈ right C, deg F (.inr j) = a C + b C - 1

end Rect
