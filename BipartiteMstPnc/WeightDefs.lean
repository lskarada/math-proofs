module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

namespace BipartiteMST

/-- A spanning tree has one fewer edge than vertices and connects every nontrivial cut. -/
def spanningTree {A B : Type} [Fintype A] [Fintype B] (T : Finset (A × B)) : Prop :=
  T.card + 1 = Fintype.card A + Fintype.card B ∧
  ∀ c : A ⊕ B → Prop, (∀ e ∈ T, (c (.inl e.1) ↔ c (.inr e.2))) → ∀ a b, c a ↔ c b

/-- Minimum total weight among all spanning trees, allowing ties. -/
def isMinimumTree {A B : Type} [Fintype A] [Fintype B] (w : A × B → ℝ)
    (T : Finset (A × B)) : Prop :=
  spanningTree T ∧ ∀ S, spanningTree S → (∑ e ∈ T, w e) ≤ ∑ e ∈ S, w e

end BipartiteMST
