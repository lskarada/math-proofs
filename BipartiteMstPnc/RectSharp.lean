module

public import BipartiteMstPnc.PercValue
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open BipartiteMST
open CorePerc (Vert Small payment factor diff left right)
open scoped Classical

namespace Rect

private def singleEdge : Bool ≃ Small 1 where
  toFun b := fun _ => b
  invFun w := w (0, 0)
  left_inv _ := rfl
  right_inv w := by
    funext e
    exact congrArg w (Subsingleton.elim _ _)

private theorem vertices_one :
    (Finset.univ : Finset (Vert 1)) = {.inl 0, .inr 0} := by
  ext v
  cases v with
  | inl i => simp [Subsingleton.elim i 0]
  | inr i => simp [Subsingleton.elim i 0]

private theorem closed_payment (p : ℝ) :
    payment (1-p) (singleEdge false) = 2 * p := by
  have h (x y : Vert 1) : linked (singleEdge false) x y ↔ x = y := by
    constructor
    · exact fun g => (g (fun z => x = z) (by simp [singleEdge])).mp rfl
    · rintro rfl _ _
      exact Iff.rfl
  have hc : coreParts (singleEdge false) = {{.inl 0}, {.inr 0}} := by
    simp [coreParts, vertices_one, h, Finset.filter_insert, Finset.filter_singleton]
  simp [payment, hc, diff, factor, left, right, Finset.filter_singleton,
    Finset.erase_insert_of_ne]
  ring

private theorem open_payment (p : ℝ) :
    payment (1-p) (singleEdge true) = 0 := by
  have h (x y : Vert 1) : linked (singleEdge true) x y := by
    intro c hc
    have hz (z : Vert 1) : c z ↔ c (.inl 0) := by
      cases z with
      | inl i => rw [Subsingleton.elim i 0]
      | inr j => exact (hc 0 j rfl).symm
    exact (hz x).trans (hz y).symm
  have hc : coreParts (singleEdge true) = {Finset.univ} := by
    simp [coreParts, h, Finset.image_const Finset.univ_nonempty]
  simp [payment, hc, diff, left, right]

/-- The two possible cores give a polynomial identity on the whole probability interval. -/
theorem gap_one (x : Fin 1) (p : ℝ) (_hp : 0 ≤ p) (_hp' : p ≤ 1) :
    CorePerc.expct p (CorePerc.gap x) = p * (1-p)^2 := by
  rw [CorePerc.value le_rfl, ← Equiv.sum_comp singleEdge, Fintype.sum_bool,
    closed_payment, open_payment]
  simp [edgeMass, singleEdge]
  ring

end Rect
