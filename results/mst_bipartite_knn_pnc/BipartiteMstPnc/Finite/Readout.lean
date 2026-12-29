module

public import BipartiteMstPnc.Finite.Reward
public import BipartiteMstPnc.Finite.Grid
public import BipartiteMstPnc.Finite.Radix

/-!
# Reading the initial expectation from packed cells

The digit at position `c - 1` includes a factor equal to the selected
mass. Multiplication by `D / s` replaces this factor by the common scale
`D`. Empty and full selections need no digit.
-/

@[expose] public section

namespace MstDisjoint

def readTerm (D z : ℕ) (T : ℕ → ℕ → ℕ) (n i j : ℕ) : ℕ :=
  let s := i + j
  let c := boundary n n i j
  if c = 0 then 0 else
    mult n n i j * 2 * (2 * n - s) * (s - 1) * (D / s) * digit z (T i j) (c - 1)

def readout (D z : ℕ) (T : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), readTerm D z T n i j

theorem readTerm_eq (N L D z : ℕ) (T : ℕ → ℕ → ℕ) (n i j : ℕ)
    (hn : n * n ≤ N) (hd : ∀ s, 0 < s → s ≤ 2 * n → s ∣ D)
    (hi : i ≤ n) (hj : j ≤ n)
    (ht : ∀ r < N - i * j, (digit z (T i j) r : ℝ) = cell L i j r) :
    (readTerm D z T n i j : ℝ) = ((L * D : ℕ) : ℝ) *
      ((mult n n i j : ℝ) * (reward n (i, j) * U (initial i j) (boundary n n i j))) := by
  by_cases hc : boundary n n i j = 0
  · simp only [readTerm, ite_eq_left hc, Nat.cast_zero]
    have hm : mass (initial i j + initial (n - i) (n - j)) = (n, n) := by
      rw [mass_add, initial_mass, initial_mass]
      exact Prod.ext (Nat.add_sub_of_le hi) (Nat.add_sub_of_le hj)
    rcases mass_eq_zero_or_of_cut_eq_zero hm ((initial_cut n n i j).trans hc) with ht₀ | hu₀
    · rw [eq_zero_of_mass_zero ht₀ (zero_notMem_replicate_pair i j), U_zero,
        mul_zero, mul_zero, mul_zero]
    · rw [mass_add, hu₀, add_zero, initial_mass] at hm
      rw [hm, reward_full, zero_mul, mul_zero, mul_zero]
  have hpos := Nat.pos_of_ne_zero hc
  have hs : 1 ≤ i + j := by
    apply Nat.pos_of_ne_zero
    intro he
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp he
    exact hc (by simp [boundary])
  have hs' : i + j ≤ 2 * n := by
    rw [Nat.two_mul]
    exact Nat.add_le_add hi hj
  have hlt : boundary n n i j - 1 < N - i * j :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hpos (Nat.succ_pos 0))
      (Nat.le_sub_of_add_le ((boundary_bound n n i j hi hj).trans hn))
  have hscale : (↑(D / (i + j)) : ℝ) * ((i : ℝ) + j) = (D : ℝ) := by
    rw [← Nat.cast_add, ← Nat.cast_mul, Nat.div_mul_cancel (hd _ hs hs')]
  have hcell : (↑(D / (i + j)) : ℝ) * (digit z (T i j) (boundary n n i j - 1) : ℝ) =
      ((L * D : ℕ) : ℝ) * U (initial i j) (boundary n n i j) := by
    rw [ht _ hlt, cell, Nat.sub_add_cancel hpos, ← mul_assoc, mul_left_comm _ (L : ℝ),
      hscale, Nat.cast_mul]
  have hmul : (↑(mult n n i j * 2 * (2 * n - (i + j)) * (i + j - 1) : ℕ) : ℝ) =
      (mult n n i j : ℝ) * reward n (i, j) := by
    simp only [Nat.cast_mul, Nat.cast_sub hs', Nat.cast_sub hs, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one, reward, mul_assoc]
  simp only [readTerm, ite_eq_right hc]
  rw [Nat.cast_mul, Nat.cast_mul _ (D / (i + j)), hmul, mul_assoc, hcell, mul_left_comm,
    mul_assoc (mult n n i j : ℝ)]

/-- The readout identity needs only cells in the square of side `n`. -/
theorem readout_eq (N L D z : ℕ) (T : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : n * n ≤ N) (hd : ∀ s, 0 < s → s ≤ 2 * n → s ∣ D)
    (ht : ∀ i ≤ n, ∀ j ≤ n, ∀ r < N - i * j, (digit z (T i j) r : ℝ) = cell L i j r) :
    (readout D z T n : ℝ) = ((L * D : ℕ) : ℝ) *
      E n (n + n) (fun i => if i.val < n then (1, 0) else (0, 1)) := by
  rw [E_initial_eq_potential]
  change (readout D z T n : ℝ) = ((L * D : ℕ) : ℝ) * potential (reward n) 0 (initial n n)
  rw [potential, splitSum_initial]
  simp only [readout, Nat.cast_sum, Finset.mul_sum, initial_mass, initial_cut, Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi' := Finset.mem_range_succ_iff.mp hi
  have hj' := Finset.mem_range_succ_iff.mp hj
  exact readTerm_eq N L D z T n i j hn hd hi' hj' (ht i hi' j hj')

end MstDisjoint
