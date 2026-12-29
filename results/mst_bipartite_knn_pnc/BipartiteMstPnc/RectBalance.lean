module

public import BipartiteMstPnc.RectDrift
public import BipartiteMstPnc.PercExchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open BipartiteMST
open CorePerc (Node Full u0 v0 xi bit expct gap expct_congr expct_perm expct_add expct_sub)
open scoped Classical

namespace Rect
variable {m : ℕ}

/-- Count ordered connected pairs on the indicated sides, including diagonal pairs. -/
private def pairs (s t : Option (Fin m) → Node m) (w : Full m) : ℝ :=
  ∑ i, ∑ j, bit (linked w (s i) (t j))

private theorem count_left (w : Full m) (x : Node m) :
    (∑ j, bit (linked w x (.inl j))) = a (comp w x) := by
  simp only [a, left, mem_comp, bit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one]

private theorem count_right (w : Full m) (x : Node m) :
    (∑ j, bit (linked w x (.inr j))) = b (comp w x) := by
  simp only [b, right, mem_comp, bit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one]

private theorem cross_pairs (w : Full m) :
    pairs Sum.inl Sum.inr w = ∑ C ∈ rectParts w, a C * b C := by
  unfold pairs
  simp_rw [count_right]
  exact sum_left w b

private theorem Z_pairs (w : Full m) :
    Z w = ((m : ℝ) + 1)^2 - pairs Sum.inl Sum.inr w := by
  rw [Z_eq, cross_pairs, sq]
  simp

private theorem W_pairs (w : Full m) :
    W w = ((m : ℝ) + 1)^2 *
      (pairs Sum.inl Sum.inl w + pairs Sum.inr Sum.inr w - 2 * pairs Sum.inl Sum.inr w) := by
  have hl : pairs Sum.inl Sum.inl w = ∑ C ∈ rectParts w, a C * a C := by
    unfold pairs
    simp_rw [count_left]
    exact sum_left w a
  have hr : pairs Sum.inr Sum.inr w = ∑ C ∈ rectParts w, b C * b C := by
    unfold pairs
    simp_rw [count_right]
    exact sum_right w b
  rw [W, hl, hr, cross_pairs, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  ring

private def connection (p : ℝ) (u v : Node m) : ℝ := expct p (fun w => bit (linked w u v))

private theorem connection_left (p : ℝ) (σ : Equiv.Perm (Option (Fin m))) (u v : Node m) :
    connection p u v = connection p (u.map σ id) (v.map σ id) := by
  unfold connection
  rw [← expct_perm p (σ.prodCongr (Equiv.refl _))]
  exact expct_congr p fun w => congrArg bit (propext (CorePerc.perm_left σ w u v))

private theorem connection_swap (p : ℝ) (u v : Node m) :
    connection p u v = connection p u.swap v.swap := by
  unfold connection
  rw [← expct_perm p (Equiv.prodComm _ _)]
  exact expct_congr p fun w => congrArg bit (propext (CorePerc.transpose w u v))

private theorem connection_cross (p : ℝ) (i j : Option (Fin m)) :
    connection p (.inl i) (.inr j) = connection p (u0 (m := m)) v0 := by
  rw [connection_left p (Equiv.swap i none), connection_swap,
    connection_left p (Equiv.swap j none), connection_swap]
  simp [u0, v0]

private theorem connection_distinct (p : ℝ) (x i : Fin m) :
    connection p u0 (xi i) = connection p (u0 (m := m)) v0 - expct p (gap x) := by
  rw [CorePerc.expct_gap p x i]
  unfold gap connection
  rw [expct_sub, sub_sub_cancel]

private theorem connection_row (p : ℝ) (x : Fin m) (i : Option (Fin m)) :
    (∑ j, connection p (.inl i) (.inl j)) =
      expct p (fun _ : Full m => 1) +
        m * (connection p (u0 (m := m)) v0 - expct p (gap x)) := by
  have hdiag : connection p (u0 (m := m)) u0 = expct p (fun _ : Full m => 1) := by
    refine expct_congr p fun w => ?_
    have h : linked w u0 u0 := fun _ _ => Iff.rfl
    simp [bit, h]
  calc
    _ = ∑ j, connection p u0 (.inl (j : Option (Fin m))) := by
      refine Fintype.sum_equiv (Equiv.swap i none) _ _ fun j => ?_
      rw [connection_left p (Equiv.swap i none)]
      simp [u0]
    _ = _ := by
      rw [Fintype.sum_option]
      change connection p (u0 (m := m)) u0 + (∑ j : Fin m, connection p u0 (xi j)) = _
      simp_rw [hdiag, connection_distinct p x]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem expct_pairs (p : ℝ) (s t : Option (Fin m) → Node m) :
    expct p (pairs s t) = ∑ i, ∑ j, connection p (s i) (t j) := by
  simp only [pairs, connection, expct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem same_transposed (p : ℝ) :
    expct p (pairs (m := m) Sum.inr Sum.inr) = expct p (pairs (m := m) Sum.inl Sum.inl) := by
  rw [expct_pairs, expct_pairs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact connection_swap p (.inr i) (.inr j)

private theorem same_pairs_avg (p : ℝ) (x : Fin m) :
    expct p (pairs (m := m) Sum.inl Sum.inl) =
      ((m : ℝ) + 1) * (expct p (fun _ : Full m => 1) +
        m * (connection p (u0 (m := m)) v0 - expct p (gap x))) := by
  rw [expct_pairs]
  simp_rw [connection_row p x]
  simp [mul_add]

private theorem cross_pairs_avg (p : ℝ) :
    expct p (pairs (m := m) Sum.inl Sum.inr) =
      ((m : ℝ) + 1)^2 * connection p (u0 (m := m)) v0 := by
  rw [expct_pairs]
  simp_rw [connection_cross]
  simp [sq, mul_assoc]

private theorem expct_scale (p c : ℝ) (f : Full m → ℝ) :
    expct p (fun w => c * f w) = c * expct p f := by
  unfold expct
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Collect the two diagonal contributions with the cross-pair total in Z. -/
private theorem balanced_expct (x : Fin m) (p : ℝ) :
    expct p (W (A := Option (Fin m)) (B := Option (Fin m))) =
      ((m : ℝ) + 1)^2 * ((2 / ((m : ℝ) + 1)) *
        expct p (Z (A := Option (Fin m)) (B := Option (Fin m))) -
          2 * ((m : ℝ) + 1) * m * expct p (gap x)) := by
  have hconst : expct p (fun _ : Full m => ((m : ℝ) + 1)^2) =
      ((m : ℝ) + 1)^2 * expct p (fun _ : Full m => 1) := by
    simpa only [mul_one] using expct_scale p (((m : ℝ) + 1)^2) (fun _ : Full m => 1)
  rw [expct_congr p (W_pairs (m := m)), expct_scale, expct_sub, expct_add, expct_scale,
    same_transposed, same_pairs_avg p x, cross_pairs_avg, expct_congr p (Z_pairs (m := m)),
    expct_sub, hconst, cross_pairs_avg]
  have hne : (m : ℝ) + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one).ne'
  field_simp
  ring

theorem balanced_flow (x : Fin m) (t : ℝ) :
    flow (W (A := Option (Fin m)) (B := Option (Fin m))) t =
      ((m : ℝ) + 1)^2 * ((2 / ((m : ℝ) + 1)) *
        flow (Z (A := Option (Fin m)) (B := Option (Fin m))) t -
          2 * ((m : ℝ) + 1) * m * CorePerc.expct (1 - Real.exp (-t)) (CorePerc.gap x)) := by
  have hflow (f : Full m → ℝ) : flow f t = expct (1 - Real.exp (-t)) f := by
    simp only [flow, expct, edgeMass, sub_sub_cancel]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [hflow, hflow]
  exact balanced_expct x _

end Rect
