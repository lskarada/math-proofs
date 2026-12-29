module

public import BipartiteMstPnc.Finite.Defs
public import BipartiteMstPnc.Defs
import Mathlib.Tactic.Ring

/-!
This module compares the two coalescent recurrences directly. The reference is
BipartiteMstPnc.Defs at b3d6efce0ddc09d79d05053c76ac756a2fc50308.
Only the definitions are needed. In particular we do not assume positivity
of the total weight, since the fraction identities hold even at zero.
-/

namespace MstDisjoint

open BipartiteMST

private theorem skip_eq_succAbove {k : ℕ} (j : Fin (k + 1)) (r : Fin k) :
    skipIdx j r = j.succAbove r := by
  by_cases h : r.val < j.val
  · rw [Fin.succAbove_of_castSucc_lt j r h, skipIdx, dite_eq_left h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc j r (Nat.le_of_not_lt h), skipIdx, dite_eq_right h]
    rfl

private theorem merge_eq {k : ℕ} (i j : Fin (k + 1)) (a b : Fin (k + 1) → ℕ) :
    (fun r : Fin k => if j.succAbove r = i then (a i + a j, b i + b j)
      else (a (j.succAbove r), b (j.succAbove r))) =
    (fun r : Fin k => (mergeVec i j a r, mergeVec i j b r)) := by
  funext r
  unfold mergeVec
  rw [skip_eq_succAbove]
  split <;> rfl

private noncomputable def cost {n : ℕ} (S : BipState n n) : ℝ :=
  2 * ∑ i, (2 * (n : ℝ) - ((S.a i : ℝ) + S.b i)) * ((S.a i : ℝ) + S.b i - 1)

private theorem cost_div {n : ℕ} (S : BipState n n) :
    cost S / Z S = expectedDeltaPhi S := by
  unfold cost expectedDeltaPhi expectedDeltaPhiL expectedDeltaPhiR
  rw [← mul_add, ← Finset.sum_add_distrib, mul_div_right_comm]
  refine congrArg (2 / Z S * ·) (Finset.sum_congr rfl ?_)
  intro i _
  ring

private noncomputable def continuation {n : ℕ} (S : BipState n n) : ℝ :=
  ∑ p ∈ pairs S.k, w S p.1 p.2 *
    E n (S.k - 1) (fun r => (mergeVec p.1 p.2 S.a r, mergeVec p.1 p.2 S.b r))

private theorem expand_E {n : ℕ} (S : BipState n n) (hk : 2 ≤ S.k) :
    E n S.k (fun i => (S.a i, S.b i)) = (cost S + continuation S) / Z S := by
  rcases S with ⟨k, a, b, h⟩
  change 2 ≤ k at hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change E n (k + 2) (fun i => (a i, b i)) = _
  rw [E]
  simp only [merge_eq]
  rfl

private theorem continuation_div {n t : ℕ} (S : BipState n n)
    (ht : S.k - 1 = t + 1)
    (ih : ∀ T : BipState n n, T.k - 1 = t →
      E n T.k (fun i => (T.a i, T.b i)) = coalescentExpectAux expectedDeltaPhi t T) :
    continuation S / Z S = stepExpect (coalescentExpectAux expectedDeltaPhi t) S := by
  unfold continuation stepExpect
  rw [div_eq_mul_inv, one_div, mul_comm, ← Finset.sum_attach]
  refine congrArg ((Z S)⁻¹ * ·) (Finset.sum_congr rfl ?_)
  intro p _
  split
  · rename_i hw
    exact congrArg (w S p.1.1 p.1.2 * ·)
      (ih (mergeState S p.1.1 p.1.2 (by simpa [pairs] using p.2) hw)
        (by change S.k - 1 - 1 = t; omega))
  · rename_i hw
    have hz : wNat S p.1.1 p.1.2 = 0 := Nat.eq_zero_of_not_pos hw
    simp only [w, hz, Nat.cast_zero, zero_mul]

private theorem E_eq_aux {n t : ℕ} (S : BipState n n) (ht : S.k - 1 = t) :
    E n S.k (fun i => (S.a i, S.b i)) = coalescentExpectAux expectedDeltaPhi t S := by
  induction t generalizing S with
  | zero =>
    rcases S with ⟨k, a, b, h⟩
    change k - 1 = 0 at ht
    have hk : 1 ≤ k := h.1
    have h1 : k = 1 := by omega
    subst k
    change E n 1 (fun i => (a i, b i)) = _
    rw [E]
    rfl
  | succ t ih =>
    have hk : 2 ≤ S.k := by omega
    rw [expand_E S hk, add_div, cost_div, continuation_div S ht ih,
      coalescentExpectAux.eq_def expectedDeltaPhi (t + 1) S]
    simp only [dite_eq_left hk]

/-- The two costs agree on every balanced state, including the terminal state. -/
public theorem E_eq_expectedPhi {n : ℕ} (S : BipState n n) :
    E n S.k (fun i => (S.a i, S.b i)) = expectedPhi S :=
  E_eq_aux S rfl

public theorem p0_eq (n : ℕ) : MstDisjoint.p0 n = BipartiteMST.p0 n n := rfl

/-- The paired initial counts are exactly those of the isolated-vertex state. -/
public theorem E_init {n : ℕ} (hn : 1 ≤ n) :
    E n (n + n) (fun i => if i.val < n then (1, 0) else (0, 1)) =
    expectedPhi (initState n n hn hn) := by
  rw [← E_eq_expectedPhi]
  refine congrArg (E n (n + n)) ?_
  funext i
  change (if i.val < n then (1, 0) else (0, 1)) =
    (if i.val < n then 1 else 0, if i.val < n then 0 else 1)
  split <;> rfl

public theorem pDisj_eq (n : ℕ) : MstDisjoint.pDisj n = BipartiteMST.pDisj n := by
  unfold MstDisjoint.pDisj BipartiteMST.pDisj
  by_cases hn : 1 ≤ n
  · simp only [ite_eq_left hn, dite_eq_left hn, E_init hn]
  · rw [ite_eq_right hn, dite_eq_right hn]

/-- Transfer any strict comparison to the pinned coalescent probabilities. -/
public theorem pinned_of_compact {n : ℕ} (h : MstDisjoint.pDisj n < (MstDisjoint.p0 n) ^ 2) :
    BipartiteMST.pDisj n < (BipartiteMST.p0 n n) ^ 2 := by
  rwa [← pDisj_eq, ← p0_eq]

end MstDisjoint
