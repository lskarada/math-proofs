module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

namespace BipartiteMST

/-- Two vertices are connected exactly when no cut stable on the open edges separates them. -/
def linked {A B : Type} (w : A × B → Bool) (x y : A ⊕ B) : Prop :=
  ∀ c : A ⊕ B → Prop, (∀ i j, w (i, j) = true → (c (.inl i) ↔ c (.inr j))) → (c x ↔ c y)

open scoped Classical

/-- The distinct vertex sets of the connected components, including isolated vertices. -/
noncomputable def coreParts {m : ℕ} (w : Fin m × Fin m → Bool) :
    Finset (Finset (Fin m ⊕ Fin m)) :=
  Finset.univ.image fun v => Finset.univ.filter (linked w v)

/-- Product mass of a Boolean edge assignment. -/
noncomputable def edgeMass {E : Type} [Fintype E] (p : ℝ) (w : E → Bool) : ℝ :=
  ∏ e, if w e then p else 1 - p

end BipartiteMST
