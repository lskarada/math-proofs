module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Nat

@[expose] public section

namespace MstDisjoint

/-- Position zero is the least significant digit. -/
def digit (z x i : ℕ) : ℕ := x / z ^ i % z

/-- Pack the first `k` coefficients. This operation itself needs no digit bound. -/
def box (z k : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range k, f i * z ^ i

/-- Select `k` consecutive digits starting at position `c`. -/
def slice (z k c x : ℕ) : ℕ := (x / z ^ c) % z ^ k

theorem slice_eq (z k c x : ℕ) (hz : 0 < z) :
    slice z k c x = box z k (fun i => digit z x (i + c)) := by
  unfold slice box digit
  induction k with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    have h := Nat.mod_lt (x / z ^ c) (Nat.pow_pos (n := 0) hz)
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  | succ k ih =>
    rw [Nat.mod_pow_succ, ih, Finset.sum_range_succ]
    dsimp only
    rw [Nat.pow_add' z k c, ← Nat.div_div_eq_div_mul, Nat.mul_comm (z ^ k)]

theorem box_succ (z k : ℕ) (f : ℕ → ℕ) :
    box z (k + 1) f = f 0 + box z k (fun i => f (i + 1)) * z := by
  rw [box, Finset.sum_range_succ', Nat.add_comm, Nat.pow_zero, Nat.mul_one, box,
    Finset.sum_mul]
  simp only [Nat.pow_add_one, Nat.mul_assoc]

theorem digit_box (z k : ℕ) (f : ℕ → ℕ) (hz : 0 < z) (hf : ∀ i < k, f i < z)
    (i : ℕ) (hi : i < k) : digit z (box z k f) i = f i := by
  induction k generalizing f i with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ k ih =>
    have h0 := hf 0 (Nat.succ_pos k)
    rw [box_succ]
    cases i with
    | zero =>
      rw [digit, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [digit, Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hz,
        Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih (f := fun j => f (j + 1)) (i := i)
        (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj)) (Nat.lt_of_succ_lt_succ hi)

theorem box_mul (z k c : ℕ) (f : ℕ → ℕ) :
    c * box z k f = box z k (fun i => c * f i) := by
  simp only [box, Finset.mul_sum, Nat.mul_assoc]

theorem box_sum {α : Type*} (z k : ℕ) (s : Finset α) (f : α → ℕ → ℕ) :
    (∑ a ∈ s, box z k (f a)) = box z k (fun i => ∑ a ∈ s, f a i) := by
  unfold box
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

theorem box_sub (z k : ℕ) (f g : ℕ → ℕ) (hg : ∀ i < k, g i ≤ f i) :
    box z k f - box z k g = box z k (fun i => f i - g i) := by
  simp only [box, Nat.sub_mul]
  symm
  apply Finset.sum_tsub_distrib
  intro i hi
  exact Nat.mul_le_mul_right _ (hg i (Finset.mem_range.mp hi))

/-- Pointwise domination prevents a borrow from another position. -/
theorem digit_sub (z k x y : ℕ) (f g : ℕ → ℕ) (hz : 0 < z)
    (hx : x = box z k f) (hy : y = box z k g) (hf : ∀ i < k, f i < z)
    (hg : ∀ i < k, g i ≤ f i) (i : ℕ) (hi : i < k) :
    digit z (x - y) i = f i - g i := by
  rw [hx, hy, box_sub z k f g hg]
  exact digit_box z k (fun j => f j - g j) hz
    (fun j hj => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hf j hj)) i hi

end MstDisjoint
