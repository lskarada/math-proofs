module

public import BipartiteMstPnc.Finite.Fast
public import BipartiteMstPnc.Finite.Step
public import BipartiteMstPnc.Finite.Readout

/-!
# Correctness of the natural number folds

All identities are independent of the table. In particular, neither the
radix bounds nor the divisibility assumptions are needed for this layer.
-/

@[expose] public section

namespace MstDisjoint

theorem fastSum_eq (f : ℕ → ℕ) (n : ℕ) :
    fastSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => exact (Finset.sum_range_zero f).symm
  | succ n ih =>
    change fastSum f n + f n = ∑ i ∈ Finset.range (n + 1), f i
    rw [Finset.sum_range_succ, ih]

theorem fastAll_iff (f : ℕ → Bool) (n : ℕ) :
    fastAll f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => exact ⟨fun _ i hi => (Nat.not_lt_zero i hi).elim, fun _ => rfl⟩
  | succ n ih =>
    change (fastAll f n && f n) = true ↔ ∀ i < n + 1, f i = true
    rw [Bool.and_eq_true_iff, ih, Nat.forall_lt_succ_right]

theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => exact (Nat.choose_zero_right n).symm
  | succ k ih =>
    change fastChoose n k * (n - k) / (k + 1) = n.choose (k + 1)
    rw [ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

theorem fastBox_eq (L z k : ℕ) :
    fastBox L z k = box z k (fun r => L / (r + 1)) :=
  fastSum_eq (fastBoxTerm L z) k

theorem fastMult_eq (a b i j : ℕ) : fastMult a b i j = mult a b i j :=
  congrArg₂ Nat.mul (fastChoose_eq a i) (fastChoose_eq b j)

theorem fastGrid_eq (f : ℕ → ℕ → ℕ) (a b : ℕ) :
    fastSum (fun i => fastSum (f i) (Nat.succ b)) (Nat.succ a) =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), f i j := by
  rw [fastSum_eq]
  exact Finset.sum_congr rfl fun i _ => fastSum_eq (f i) (b + 1)

/-- Masking the low k digits is ordinary remainder, also at k = 0. -/
theorem fastSlice_eq (z k c x : ℕ) : fastSlice z k c x = slice z k c x := by
  simp only [fastSlice, Bool.cond_eq_ite, Nat.beq_eq]
  split
  next h =>
    have hz : z = 2 ^ (2 * 184) := by rw [Nat.pow_mul]; exact h
    rw [hz]
    change (x >>> (368 * c)) &&& ((1 <<< (368 * k)) - 1) =
      x / (2 ^ (2 * 184)) ^ c % (2 ^ (2 * 184)) ^ k
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, ← Nat.pow_mul,
      Nat.and_two_pow_sub_one_eq_mod]
  next => rfl

theorem fastDigit_eq (z x r : ℕ) : fastDigit z x r = digit z x r := by
  unfold fastDigit
  rw [fastSlice_eq]
  simp [slice, digit]

theorem fastChild_eq (z k : ℕ) (T : ℕ → ℕ → ℕ) (a b i j : ℕ) :
    fastChild z k T a b i j =
      if i = a ∧ j = b then 0 else mult a b i j * slice z k (boundary a b i j) (T i j) := by
  simp only [fastChild, Bool.cond_eq_ite, Bool.and_eq_true_iff, Nat.beq_eq, fastMult_eq,
    fastSlice_eq]
  rfl

theorem fastStep_eq (N L z : ℕ) (T : ℕ → ℕ → ℕ) (a b : ℕ) :
    fastStep N L z T a b = step N L z T a b := by
  unfold fastStep step
  refine congrArg₂ Nat.sub ?_ ?_
  · exact congrArg (Nat.mul (a + b)) (fastBox_eq L z (N - a * b))
  · rw [fastGrid_eq]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact fastChild_eq z (N - a * b) T a b i j

theorem fastReadTerm_eq (D z : ℕ) (T : ℕ → ℕ → ℕ) (n i j : ℕ) :
    fastReadTerm D z T n i j = readTerm D z T n i j := by
  simp only [fastReadTerm, readTerm, Bool.cond_eq_ite, Nat.beq_eq, fastMult_eq, fastDigit_eq]
  rfl

theorem fastReadout_eq (D z : ℕ) (T : ℕ → ℕ → ℕ) (n : ℕ) :
    fastReadout D z T n = readout D z T n := by
  unfold fastReadout readout
  rw [fastGrid_eq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact fastReadTerm_eq D z T n i j

end MstDisjoint
