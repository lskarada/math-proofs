module

public import BipartiteMstPnc.Finite.Step
public import BipartiteMstPnc.Finite.Readout
import Mathlib.Tactic.Ring

/-!
# From a packed grid to the disjoint-pair inequality

A certificate consists of the step equalities on the square and one strict
integer comparison. The two scales disappear upon reading the expectation.
-/

@[expose] public section

namespace MstDisjoint

/-- Every proper subrectangle has a strictly smaller sum of side lengths. -/
theorem table_correct (N L z : ℕ) (T : ℕ → ℕ → ℕ) (n : ℕ)
    (hz : (n + n) * L < z) (hL : ∀ r < N, r + 1 ∣ L)
    (ht : ∀ a ≤ n, ∀ b ≤ n, T a b = step N L z T a b) :
    ∀ a ≤ n, ∀ b ≤ n, ∀ r < N - a * b, (digit z (T a b) r : ℝ) = cell L a b r := by
  have aux (d : ℕ) : ∀ a ≤ n, ∀ b ≤ n, a + b = d →
      ∀ r < N - a * b, (digit z (T a b) r : ℝ) = cell L a b r := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro a ha b hb hab r hr
      have hz' : (a + b) * L < z :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right L (Nat.add_le_add ha hb)) hz
      rw [ht a ha b hb]
      refine step_correct N L z T a b hL hz' ?_ r hr
      intro i hi j hj hproper
      have hij : i + j < d := by omega
      exact ih (i + j) hij i (hi.trans ha) j (hj.trans hb) rfl
  exact fun a ha b hb => aux (a + b) a ha b hb rfl

/-- After clearing both positive denominators the difference factors into
the scaled expectation gap and a positive square. -/
theorem disjoint_of_scaled (n : ℕ) (hn : 2 ≤ n)
    (hgap : (2 * (n : ℝ) - 1) * (n - 1 : ℝ) * (3 * (n : ℝ) - 1) <
      (n : ℝ) * n * E n (n + n) (fun i => if i.val < n then (1, 0) else (0, 1))) :
    pDisj n < (p0 n) ^ 2 := by
  have h1 : 1 < n := hn
  have hx : 1 < (n : ℝ) := Nat.one_lt_cast.mpr h1
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans hx
  have hsq := pow_pos hn' 2
  have hfactor (x y : ℝ) :
      ((2 * x - 1) * (2 * x - 2) - y) * (x * x) ^ 2 -
        (x + x - 1) ^ 2 * (x ^ 2 * (x - 1) ^ 2) =
      x ^ 2 * ((2 * x - 1) * (x - 1) * (3 * x - 1) - x * x * y) := by ring
  simp only [pDisj, ite_eq_left h1.le, p0, div_pow]
  rw [div_lt_div_iff₀ (mul_pos hsq (pow_pos (sub_pos.mpr hx) 2))
    (pow_pos (mul_pos hn' hn') 2), ← sub_neg, hfactor]
  exact mul_neg_of_pos_of_neg hsq (sub_neg.mpr hgap)

/-- The numerical hypotheses concern natural numbers only. -/
theorem disjoint_of_table (N L D z : ℕ) (T : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : 2 ≤ n) (hs : n * n ≤ N) (hl : 0 < L) (hp : 0 < D)
    (hz : (n + n) * L < z) (hL : ∀ r < N, r + 1 ∣ L)
    (hD : ∀ s, 0 < s → s ≤ 2 * n → s ∣ D)
    (ht : ∀ a ≤ n, ∀ b ≤ n, T a b = step N L z T a b)
    (hgap : L * D * (2 * n - 1) * (n - 1) * (3 * n - 1) < n * n * readout D z T n) :
    pDisj n < (p0 n) ^ 2 := by
  have hread := readout_eq N L D z T n hs hD (table_correct N L z T n hz hL ht)
  have h1 : 1 ≤ n := Nat.le_of_lt (show 1 < n from hn)
  have h2 : 1 ≤ 2 * n := Nat.mul_pos (Nat.succ_pos 1) h1
  have h3 : 1 ≤ 3 * n := Nat.mul_pos (Nat.succ_pos 2) h1
  have hscale : 0 < ((L * D : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hl hp)
  have h := (Nat.cast_lt (α := ℝ)).mpr hgap
  rw [Nat.cast_mul _ (readout D z T n), hread, mul_left_comm _ ((L * D : ℕ) : ℝ)] at h
  apply disjoint_of_scaled n hn
  apply (mul_lt_mul_iff_right₀ hscale).mp
  simpa only [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, mul_assoc] using h

end MstDisjoint
