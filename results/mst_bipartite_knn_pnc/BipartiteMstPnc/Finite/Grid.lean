module

public import BipartiteMstPnc.Finite.Binomial
public import BipartiteMstPnc.Finite.Resolvent

/-!
# Scaled values on the grid of singleton counts

Index the offset by its predecessor, so shifting the offset by a cut weight
shifts the index by exactly the same amount. The only division on the
right of the recurrence is exact when the offset divides the scale.
-/

@[expose] public section

namespace MstDisjoint

noncomputable def cell (L a b r : ℕ) : ℝ :=
  (L : ℝ) * (↑a + (b : ℝ)) * U (initial a b) (r + 1)

theorem cell_nonneg (L a b r : ℕ) : 0 ≤ cell L a b r :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (U_nonneg _ _)

/-- The total over all selections is the scaled size divided by the offset. -/
theorem cell_sum (L a b r : ℕ) (hd : r + 1 ∣ L) :
    (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      (mult a b i j : ℝ) * cell L i j (r + boundary a b i j)) =
      (((a + b) * (L / (r + 1)) : ℕ) : ℝ) := by
  calc
    _ = (L : ℝ) * potential (fun x => (x.1 : ℝ) + x.2) (r + 1) (initial a b) := by
      rw [potential, splitSum_initial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [cell, initial_mass, initial_cut, Nat.add_right_comm r 1, mul_assoc (L : ℝ)]
      exact mul_left_comm _ _ _
    _ = _ := by
      have hn : (↑(r + 1) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.succ_pos r))
      rw [potential_size _ (Nat.succ_pos r), initial_mass, Nat.cast_mul, Nat.cast_add a b,
        ← mul_div_assoc, div_eq_iff hn, mul_assoc (↑a + (b : ℝ)), ← Nat.cast_mul,
        Nat.div_mul_cancel hd, mul_comm]

/-- Extract the corner even when one or both sides of the grid have length one. -/
theorem sum_grid_full (a b : ℕ) (f : ℕ → ℕ → ℝ) :
    f a b + (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      if i = a ∧ j = b then (0 : ℝ) else f i j) =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), f i j := by
  have h : (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      if j = b then (if i = a then f i j else 0) else 0) = f a b := by
    simp [Finset.sum_ite_eq']
  rw [← h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj]

/-- The full selection has multiplicity one and shifts the index by zero. -/
theorem cell_step (L a b r : ℕ) (hd : r + 1 ∣ L) :
    cell L a b r + (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      if i = a ∧ j = b then (0 : ℝ) else
        (mult a b i j : ℝ) * cell L i j (r + boundary a b i j)) =
      (((a + b) * (L / (r + 1)) : ℕ) : ℝ) := by
  let f (i j : ℕ) := (mult a b i j : ℝ) * cell L i j (r + boundary a b i j)
  have hf : f a b = cell L a b r := by simp [f, mult, boundary]
  rw [← hf]
  exact (sum_grid_full a b f).trans (cell_sum L a b r hd)

end MstDisjoint
