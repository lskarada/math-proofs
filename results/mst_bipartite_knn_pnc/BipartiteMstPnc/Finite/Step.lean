module

public import BipartiteMstPnc.Finite.Grid
public import BipartiteMstPnc.Finite.Radix

/-!
# One packed step of the grid recurrence

A child contributes a consecutive block of digits shifted by the boundary
of its rectangle. At each position the real recurrence bounds the sum of
all contributions by the initial coefficient. This rules out borrowing
in the subtraction of packed natural numbers.
-/

@[expose] public section

namespace MstDisjoint

/-- Evaluate a single rectangle using the previously computed proper subrectangles. -/
def step (N L z : ℕ) (T : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  let k := N - a * b
  (a + b) * box z k (fun r => L / (r + 1)) -
    ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      if i = a ∧ j = b then 0 else mult a b i j * slice z k (boundary a b i j) (T i j)

theorem step_correct (N L z : ℕ) (T : ℕ → ℕ → ℕ) (a b : ℕ)
    (hd : ∀ r < N, r + 1 ∣ L) (hz : (a + b) * L < z)
    (ih : ∀ i ≤ a, ∀ j ≤ b, ¬(i = a ∧ j = b) → ∀ r < N - i * j,
      (digit z (T i j) r : ℝ) = cell L i j r)
    (r : ℕ) (hr : r < N - a * b) :
    (digit z (step N L z T a b) r : ℝ) = cell L a b r := by
  let k := N - a * b
  let f (s : ℕ) := (a + b) * (L / (s + 1))
  let g (i j s : ℕ) := if i = a ∧ j = b then 0 else
    mult a b i j * digit z (T i j) (s + boundary a b i j)
  let G (s : ℕ) := ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), g i j s
  have hz' : 0 < z := Nat.lt_of_le_of_lt (Nat.zero_le _) hz
  have hy : (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      if i = a ∧ j = b then 0 else mult a b i j * slice z k (boundary a b i j) (T i j)) =
      box z k G := by
    refine Eq.trans ?_ (box_sum z k (Finset.range (a + 1))
      (fun i s => ∑ j ∈ Finset.range (b + 1), g i j s))
    apply Finset.sum_congr rfl
    intro i _
    refine Eq.trans ?_ (box_sum z k (Finset.range (b + 1)) (g i))
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = a ∧ j = b
    · simp only [g, ite_eq_left h, box, Nat.zero_mul, Finset.sum_const_zero]
    · simp only [g, ite_eq_right h, slice_eq z k _ _ hz', box_mul]
  have he (s : ℕ) (hs : s < k) : cell L a b s + (G s : ℝ) = (f s : ℝ) := by
    have hs' : s < N := Nat.lt_of_lt_of_le hs (Nat.sub_le N (a * b))
    refine Eq.trans ?_ (cell_step L a b s (hd s hs'))
    apply congrArg (cell L a b s + ·)
    simp only [G, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : i = a ∧ j = b
    · simp only [g, ite_eq_left h, Nat.cast_zero]
    · have hi' : i ≤ a := Finset.mem_range_succ_iff.mp hi
      have hj' : j ≤ b := Finset.mem_range_succ_iff.mp hj
      have ht : s + boundary a b i j < N - i * j := by
        rw [Nat.lt_sub_iff_add_lt, Nat.add_assoc]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (boundary_bound a b i j hi' hj') s)
          (Nat.add_lt_of_lt_sub hs)
      simp only [g, ite_eq_right h, Nat.cast_mul, ih i hi' j hj' h _ ht]
  have hg (s : ℕ) (hs : s < k) : G s ≤ f s := by
    have h : (G s : ℝ) ≤ (f s : ℝ) := by
      rw [← he s hs]
      exact le_add_of_nonneg_left (cell_nonneg L a b s)
    exact Nat.cast_le.mp h
  have hf (s : ℕ) (_ : s < k) : f s < z :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (a + b) (Nat.div_le_self L (s + 1))) hz
  have hstep : digit z (step N L z T a b) r = f r - G r :=
    digit_sub z k _ _ f G hz' (box_mul z k (a + b) (fun s => L / (s + 1))) hy hf hg r hr
  rw [hstep, Nat.cast_sub (hg r hr), ← he r hr, add_sub_cancel_right]

end MstDisjoint
