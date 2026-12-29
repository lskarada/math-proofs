module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

namespace BipartiteMST

open scoped Classical

/-- The vertex sets of all components of a rectangular bipartite graph. -/
noncomputable def rectParts {A B : Type} [Fintype A] [Fintype B] (w : A × B → Bool) :
    Finset (Finset (A ⊕ B)) :=
  Finset.univ.image fun x => Finset.univ.filter fun y =>
    ∀ c : A ⊕ B → Prop, (∀ i j, w (i, j) = true → (c (.inl i) ↔ c (.inr j))) → (c x ↔ c y)

end BipartiteMST
