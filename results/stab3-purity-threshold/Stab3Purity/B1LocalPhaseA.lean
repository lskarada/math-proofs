module

public import Stab3Purity.B1RowOrbits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity.B1

/-! ### Part 4: Local Phase Consistency (`checkLocalPhase`) & Distinctness (`pairSigNatFast`) -/

def checkLocalPhaseChunk (q : ℕ) : Bool :=
  allRangePow2 4 (16 * q) (min M_raw (16 * (q + 1))) fun k =>
    forceNatCE (rawInfoTree.get k) fun ri =>
    forceListNatCE (basisMonNat (orbRepNat (ri / 16777216))) fun m1 =>
    forceListNatCE (basisMonNat ((ri / 4096) % 4096)) fun m2 =>
    checkLocalPhase fz m1 m2

lemma checkLocalPhase_0 : checkLocalPhaseChunk 0 = true := by rfl
lemma checkLocalPhase_1 : checkLocalPhaseChunk 1 = true := by rfl
lemma checkLocalPhase_2 : checkLocalPhaseChunk 2 = true := by rfl
lemma checkLocalPhase_3 : checkLocalPhaseChunk 3 = true := by rfl
lemma checkLocalPhase_4 : checkLocalPhaseChunk 4 = true := by rfl
lemma checkLocalPhase_5 : checkLocalPhaseChunk 5 = true := by rfl
lemma checkLocalPhase_6 : checkLocalPhaseChunk 6 = true := by rfl
lemma checkLocalPhase_7 : checkLocalPhaseChunk 7 = true := by rfl
lemma checkLocalPhase_8 : checkLocalPhaseChunk 8 = true := by rfl
lemma checkLocalPhase_9 : checkLocalPhaseChunk 9 = true := by rfl
lemma checkLocalPhase_10 : checkLocalPhaseChunk 10 = true := by rfl
lemma checkLocalPhase_11 : checkLocalPhaseChunk 11 = true := by rfl
lemma checkLocalPhase_12 : checkLocalPhaseChunk 12 = true := by rfl
lemma checkLocalPhase_13 : checkLocalPhaseChunk 13 = true := by rfl
lemma checkLocalPhase_14 : checkLocalPhaseChunk 14 = true := by rfl
lemma checkLocalPhase_15 : checkLocalPhaseChunk 15 = true := by rfl
lemma checkLocalPhase_16 : checkLocalPhaseChunk 16 = true := by rfl
lemma checkLocalPhase_17 : checkLocalPhaseChunk 17 = true := by rfl
lemma checkLocalPhase_18 : checkLocalPhaseChunk 18 = true := by rfl
lemma checkLocalPhase_19 : checkLocalPhaseChunk 19 = true := by rfl
lemma checkLocalPhase_20 : checkLocalPhaseChunk 20 = true := by rfl
lemma checkLocalPhase_21 : checkLocalPhaseChunk 21 = true := by rfl
lemma checkLocalPhase_22 : checkLocalPhaseChunk 22 = true := by rfl
lemma checkLocalPhase_23 : checkLocalPhaseChunk 23 = true := by rfl
lemma checkLocalPhase_24 : checkLocalPhaseChunk 24 = true := by rfl
lemma checkLocalPhase_25 : checkLocalPhaseChunk 25 = true := by rfl
lemma checkLocalPhase_26 : checkLocalPhaseChunk 26 = true := by rfl
lemma checkLocalPhase_27 : checkLocalPhaseChunk 27 = true := by rfl
lemma checkLocalPhase_28 : checkLocalPhaseChunk 28 = true := by rfl
lemma checkLocalPhase_29 : checkLocalPhaseChunk 29 = true := by rfl
lemma checkLocalPhase_30 : checkLocalPhaseChunk 30 = true := by rfl
lemma checkLocalPhase_31 : checkLocalPhaseChunk 31 = true := by rfl

end Stab3Purity.B1
