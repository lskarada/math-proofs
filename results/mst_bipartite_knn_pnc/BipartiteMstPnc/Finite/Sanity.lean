module

public import BipartiteMstPnc.Finite.Defs
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MstDisjoint

private theorem pairs₂ (f : Fin 2 × Fin 2 → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2), f p) = f (0, 1) := by
  simp +decide [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem pairs₃ (f : Fin 3 × Fin 3 → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2), f p) =
      f (0, 1) + f (0, 2) + f (1, 2) := by
  simp +decide [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three]

private theorem pairs₄ (f : Fin 4 × Fin 4 → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2), f p) =
      f (0, 1) + f (0, 2) + f (0, 3) + (f (1, 2) + f (1, 3)) + f (2, 3) := by
  simp +decide [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_four]

private theorem two (n : ℕ) (v : Fin 2 → ℕ × ℕ) :
    E n 2 v =
      let s (i : Fin 2) : ℝ := ((v i).1 : ℝ) + (v i).2
      2 * ((2 * (n : ℝ) - s 0) * (s 0 - 1) + (2 * (n : ℝ) - s 1) * (s 1 - 1)) /
        ↑((v 0).1 * (v 1).2 + (v 0).2 * (v 1).1 : ℕ) := by
  rw [E]
  simp [pairs₂, E]

-- The first merge gives one mixed pair and two singleton components.
private theorem three (v : Fin 3 → ℕ × ℕ)
    (h : (∀ i, v i = if i = 0 then (1, 1) else if i = 1 then (1, 0) else (0, 1)) ∨
         (∀ i, v i = if i = 0 then (1, 0) else if i = 1 then (1, 1) else (0, 1))) :
    E 2 3 v = 4 := by
  rw [E]
  simp only [Nat.reduceAdd, pairs₃, Fin.sum_univ_three, two]
  rcases h with hp | hp <;> simp +decide [hp] <;> norm_num

private theorem four :
    E 2 4 (fun i => if i.val < 2 then (1, 0) else (0, 1)) = 4 := by
  rw [E]
  simp only [Nat.reduceAdd, pairs₄, Fin.sum_univ_four]
  simp (disch := decide) only [three]
  simp +decide; norm_num

theorem benchmark :
    E 2 4 (fun i => if i.val < 2 then (1, 0) else (0, 1)) = 4 ∧ pDisj 2 = 1 / 2 := by
  refine ⟨four, ?_⟩
  norm_num [pDisj]
  change (6 - E 2 4 (fun i => if i.val < 2 then (1, 0) else (0, 1))) / 4 = (1 : ℝ) / 2
  rw [four]
  norm_num

theorem nonvacuity :
    ∃ n : ℕ, 3 ≤ n ∧ n ≤ 16 ∧ 0 < (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 ∧ p0 n = 5 / 9 := by
  exact ⟨3, by norm_num [p0]⟩

-- Starting after three valid merges loses cost needed for the inequality at n = 3.
theorem target_not_trivial :
    let e := E 3 2 (fun i => if i = 0 then (2, 1) else (1, 2))
    e = 24 / 5 ∧ ¬ (((2 * (3 : ℝ) - 1) * (2 * (3 : ℝ) - 2) - e) /
      ((3 : ℝ) ^ 2 * ((3 : ℝ) - 1) ^ 2) < (p0 3) ^ 2) := by
  simp +decide [two, p0]; norm_num

end MstDisjoint
