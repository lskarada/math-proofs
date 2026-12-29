module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

namespace BipartiteMST

/-- Strict ordering cell, including the cheaper side even in the doubled column. -/
def twoRowCell {n : ℕ} (ω : Fin n × (Fin n → Bool)) (w : Bool × Fin n → ℝ) : Prop :=
  Function.Injective w ∧
  (∀ j, w (ω.2 j, j) < w (!ω.2 j, j)) ∧
  ∀ k, k ≠ ω.1 → max (w (true, ω.1)) (w (false, ω.1)) < max (w (true, k)) (w (false, k))

end BipartiteMST
