module

public import BipartiteMstPnc.Finite.Counted

/-!
# Splitting the initial bipartite state

For each color, grouping the ordered splits by the number of occurrences
placed on the first side gives Pascal's recurrence. The two groups of
choices contribute independent binomial factors.
-/

@[expose] public section

namespace MstDisjoint

def initial (a b : ℕ) : Bag :=
  Multiset.replicate a (1, 0) + Multiset.replicate b (0, 1)

def boundary (a b i j : ℕ) : ℕ := i * (b - j) + j * (a - i)

def mult (a b i j : ℕ) : ℕ := a.choose i * b.choose j

theorem initial_mass (a b : ℕ) : mass (initial a b) = (a, b) :=
  mass_replicate_pair a b

theorem initial_cut (a b i j : ℕ) :
    cut (initial i j) (initial (a - i) (b - j)) = boundary a b i j := by
  rw [cut, initial_mass, initial_mass, boundary]
  exact congrArg (i * (b - j) + ·) (Nat.mul_comm (a - i) j)

/-- The selected and crossing edges together use at most the entire rectangle. -/
theorem boundary_bound (a b i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    boundary a b i j + i * j ≤ a * b := by
  calc
    boundary a b i j + i * j = i * b + (a - i) * j := by
      rw [boundary, Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hj, Nat.mul_comm j]
    _ ≤ i * b + (a - i) * b := Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hj)
    _ = a * b := by rw [← Nat.add_mul, Nat.add_sub_of_le hi]

/-- Separate the two choices of side for the last occurrence. -/
theorem sum_choose_succ (a : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ Finset.range (a + 1 + 1), ((a + 1).choose i : ℝ) * g i) =
      (∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * g i) +
      (∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * g (i + 1)) := by
  have h : (∑ i ∈ Finset.range (a + 1), (a.choose (i + 1) : ℝ) * g (i + 1)) + g 0 =
      ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * g i := by
    rw [Finset.sum_range_succ _ a, Finset.sum_range_succ' _ a,
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [Finset.sum_range_succ' _ (a + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [add_assoc, h, add_comm]

/-- Group the choices for a block of identical components, leaving the remaining
components free to split on either side. -/
theorem splitSum_replicate_add (a : ℕ) (x : Comp) (s : Bag) (f : Bag → Bag → ℝ) :
    splitSum (Multiset.replicate a x + s) f =
      ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) *
        splitSum s (fun t u =>
          f (Multiset.replicate i x + t) (Multiset.replicate (a - i) x + u)) := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    rw [Multiset.replicate_succ, Multiset.cons_add, splitSum_cons,
      ih (fun t u => f t (x ::ₘ u)), ih (fun t u => f (x ::ₘ t) u), sum_choose_succ]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ a := Finset.mem_range_succ_iff.mp hi
      have h : a + 1 - i = a - i + 1 := by
        rw [Nat.add_comm a 1, Nat.add_sub_assoc hi', Nat.add_comm 1]
      simp only [h, Multiset.replicate_succ, Multiset.cons_add]
    · simp only [Nat.add_sub_add_right, Multiset.replicate_succ, Multiset.cons_add]

theorem splitSum_replicate (a : ℕ) (x : Comp) (f : Bag → Bag → ℝ) :
    splitSum (Multiset.replicate a x) f =
      ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) *
        f (Multiset.replicate i x) (Multiset.replicate (a - i) x) := by
  simpa only [add_zero, splitSum_zero] using splitSum_replicate_add a x 0 f

theorem splitSum_initial (a b : ℕ) (f : Bag → Bag → ℝ) :
    splitSum (initial a b) f =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        (mult a b i j : ℝ) * f (initial i j) (initial (a - i) (b - j)) := by
  unfold initial
  rw [splitSum_replicate_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [splitSum_replicate, Finset.mul_sum]
  simp only [mult, Nat.cast_mul, mul_assoc]

end MstDisjoint
