module

public import BipartiteMstPnc.PercSplit
public import BipartiteMstPnc.PercBlocks
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace CorePerc
variable {m : ℕ}

/-- Exact conditional expectation, with the marked edge and both stars integrated out. -/
theorem value (hm : 1 ≤ m) (p : ℝ) (x : Fin m) :
    expct p (gap x) = (1-p) / (2 * (m : ℝ)) * ∑ H : Small m,
      edgeMass p H * payment (1-p) H := by
  rw [gap_split hm]
  simp_rw [score_sum]

end CorePerc
