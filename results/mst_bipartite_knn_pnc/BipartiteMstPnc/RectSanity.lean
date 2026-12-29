module

import BipartiteMstPnc.RectDefs
import BipartiteMstPnc.WeightSanity

open scoped Classical
namespace BipartiteMST.RectSanity

lemma initial (A B : Type) [Fintype A] [Fintype B] :
    (rectParts (fun _ : A × B => false)).card = Fintype.card A + Fintype.card B := by
  have heq : rectParts (fun _ : A × B => false) =
      Finset.univ.image (fun i : A ⊕ B => ({i} : Finset _)) := by
    unfold rectParts
    refine Finset.image_congr fun x _ => ?_
    ext y
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), Finset.mem_singleton]
    constructor
    · exact fun h => (h (fun z => z = x) (by simp)).mp rfl
    · rintro rfl _ _
      exact Iff.rfl
  rw [heq, Finset.card_image_of_injective _ (by intro x y h; simpa using h)]
  simp

theorem four_parts :
    (rectParts (fun _ : Option (Fin 1) × Option (Fin 1) => false)).card = 4 := by
  rw [initial]
  simp

theorem target_not_trivial :
    ¬ ∃! T : Finset (Bool × Bool), isMinimumTree (fun _ => 0) T :=
  WeightSanity.target_not_trivial

end BipartiteMST.RectSanity
