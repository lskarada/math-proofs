module

public import BipartiteMstPnc.WeightDefs

@[expose] public section

namespace BipartiteMST.WeightSanity

def square (b : Bool) : Finset (Bool × Bool) :=
  {(false, false), (false, true), (true, b)}

theorem square_tree (b : Bool) : spanningTree (square b) := by
  refine ⟨by cases b <;> decide, ?_⟩
  intro c h a d
  have r : ∀ i, c (.inl false) ↔ c (.inr i) := by
    intro i
    apply h (false, i)
    cases i <;> simp [square]
  have t : c (.inl true) ↔ c (.inr b) := h (true, b) (by simp [square])
  have aux : ∀ x, c (.inl false) ↔ c x := by
    rintro (i | i)
    · cases i
      · exact Iff.rfl
      · exact (r b).trans t.symm
    · exact r i
  exact (aux a).symm.trans (aux d)

theorem square_zero (b : Bool) : isMinimumTree (fun _ => 0) (square b) := by
  exact ⟨square_tree b, by intros; simp⟩

/-- At a constant weight, as under a point mass, uniqueness fails on the square. -/
theorem target_not_trivial :
    ¬ ∃! T : Finset (Bool × Bool), isMinimumTree (fun _ => 0) T := by
  intro h
  have bad : square true = square false := h.unique (square_zero true) (square_zero false)
  exact (by decide : square true ≠ square false) bad

end BipartiteMST.WeightSanity
