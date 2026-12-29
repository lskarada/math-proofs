module

import BipartiteMstPnc.PercolationDefs
import Mathlib.Tactic.NormNum

namespace BipartiteMST.PercolationSanity
open scoped Classical

def closedCore : Fin 1 × Fin 1 → Bool := fun _ => false

theorem closed_iff (x y : Fin 1 ⊕ Fin 1) : linked closedCore x y ↔ x = y := by
  constructor
  · exact fun h => (h (fun z => x = z) (by simp [closedCore])).mp rfl
  · rintro rfl _ _
    exact Iff.rfl

/-- For a one-edge core at p = 1/2, isolation occurs with probability 1/2. -/
theorem test_core :
    (coreParts closedCore).card = 2 ∧ edgeMass (1/2) closedCore = 1/2 := by
  constructor
  · have h : (fun x => Finset.univ.filter (linked closedCore x)) =
        fun x : Fin 1 ⊕ Fin 1 => ({x} : Finset _) := by
      funext x
      ext y
      simp [closed_iff, eq_comm]
    rw [coreParts, h, Finset.card_image_of_injective _ (by intro x y hxy; simpa using hxy)]
    simp
  · norm_num [edgeMass, closedCore]

/-- With p = 0 all nonempty assignments have mass zero, and neither mark is reached. -/
theorem target_not_trivial (x : Fin 1) :
    ¬ (0 < ∑ w : Option (Fin 1) × Option (Fin 1) → Bool, edgeMass 0 w *
      ((if linked w (.inl none) (.inr none) then (1 : ℝ) else 0) -
       (if linked w (.inl none) (.inl (some x)) then (1 : ℝ) else 0))) := by
  apply not_lt.mpr
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro w _
  by_cases h : ∃ e, w e = true
  · obtain ⟨e, he⟩ := h
    have hz : edgeMass 0 w = 0 := Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])
    simp [hz]
  · have hc : ¬ linked w (.inl none) (.inr none) := by
      intro ht
      have g := ht (fun z => z = .inl none) (fun i j hij => (h ⟨(i,j), hij⟩).elim)
      exact Sum.inr_ne_inl (g.mp rfl)
    have hd : ¬ linked w (.inl none) (.inl (some x)) := by
      intro ht
      have g := ht (fun z => z = .inl none) (fun i j hij => (h ⟨(i,j), hij⟩).elim)
      cases g.mp rfl
    simp [hc, hd]

end BipartiteMST.PercolationSanity
