module

import BipartiteMstPnc.RankDefs
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.Basic

namespace BipartiteMST.RankCheck
open scoped Classical

private theorem pool :
    (Finset.univ : Finset (Fin 2 × Fin 2)) = {(0,0), (0,1), (1,0), (1,1)} := by
  decide

set_option maxHeartbeats 3000000 in
theorem test_square :
    kruskalMarg 2 (0,0) = 3/4 ∧ kruskalJoint 2 (0,0) (0,1) = 1/2 ∧
    kruskalJoint 2 (0,0) (1,1) = 1/2 ∧ kruskalJoint 2 (0,0) (0,0) = 3/4 := by
  simp (config := {maxSteps := 250000}) [kruskalMarg, kruskalJoint, pool, rankDraw, Finset.sum_insert,
    Finset.erase_insert_of_ne, Finset.card_insert_of_notMem, Prod.mk.injEq]
  norm_num

theorem target_not_trivial
    (h : ∀ (n : ℕ), 2 ≤ n → ∀ e f : Fin n × Fin n,
      kruskalJoint n e f < kruskalMarg n e * kruskalMarg n f) : False := by
  have bad := h 2 le_rfl (0,0) (0,0)
  rw [test_square.1, test_square.2.2.2] at bad
  norm_num at bad

end BipartiteMST.RankCheck
