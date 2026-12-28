module

public import Stab3Purity.B1RowChecksA
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity.B1

lemma checkRowBFS_8_0 : checkRowBFSRange 8 0 512 = true := by rfl
lemma checkRowBFS_8_1 : checkRowBFSRange 8 512 1024 = true := by rfl
lemma checkRowBFS_8_2 : checkRowBFSRange 8 1024 1536 = true := by rfl
lemma checkRowBFS_8_3 : checkRowBFSRange 8 1536 2048 = true := by rfl
lemma checkRowBFS_8_4 : checkRowBFSRange 8 2048 2300 = true := by rfl
lemma checkRowBFS_9_0 : checkRowBFSRange 9 0 512 = true := by rfl
lemma checkRowBFS_9_1 : checkRowBFSRange 9 512 1024 = true := by rfl
lemma checkRowBFS_9_2 : checkRowBFSRange 9 1024 1536 = true := by rfl
lemma checkRowBFS_9_3 : checkRowBFSRange 9 1536 2048 = true := by rfl
lemma checkRowBFS_9_4 : checkRowBFSRange 9 2048 2300 = true := by rfl
lemma checkRowBFS_10_0 : checkRowBFSRange 10 0 512 = true := by rfl
lemma checkRowBFS_10_1 : checkRowBFSRange 10 512 1024 = true := by rfl
lemma checkRowBFS_10_2 : checkRowBFSRange 10 1024 1536 = true := by rfl
lemma checkRowBFS_10_3 : checkRowBFSRange 10 1536 2048 = true := by rfl
lemma checkRowBFS_10_4 : checkRowBFSRange 10 2048 2300 = true := by rfl
lemma checkRowBFS_11_0 : checkRowBFSRange 11 0 512 = true := by rfl
lemma checkRowBFS_11_1 : checkRowBFSRange 11 512 1024 = true := by rfl
lemma checkRowBFS_11_2 : checkRowBFSRange 11 1024 1536 = true := by rfl
lemma checkRowBFS_11_3 : checkRowBFSRange 11 1536 2048 = true := by rfl
lemma checkRowBFS_11_4 : checkRowBFSRange 11 2048 2300 = true := by rfl
lemma checkRowBFS_12_0 : checkRowBFSRange 12 0 512 = true := by rfl
lemma checkRowBFS_12_1 : checkRowBFSRange 12 512 1024 = true := by rfl
lemma checkRowBFS_12_2 : checkRowBFSRange 12 1024 1536 = true := by rfl
lemma checkRowBFS_12_3 : checkRowBFSRange 12 1536 2048 = true := by rfl
lemma checkRowBFS_12_4 : checkRowBFSRange 12 2048 2300 = true := by rfl
lemma checkRowBFS_13_0 : checkRowBFSRange 13 0 512 = true := by rfl
lemma checkRowBFS_13_1 : checkRowBFSRange 13 512 1024 = true := by rfl
lemma checkRowBFS_13_2 : checkRowBFSRange 13 1024 1536 = true := by rfl
lemma checkRowBFS_13_3 : checkRowBFSRange 13 1536 2048 = true := by rfl
lemma checkRowBFS_13_4 : checkRowBFSRange 13 2048 2300 = true := by rfl
lemma checkRowBFS_14_0 : checkRowBFSRange 14 0 512 = true := by rfl
lemma checkRowBFS_14_1 : checkRowBFSRange 14 512 1024 = true := by rfl
lemma checkRowBFS_14_2 : checkRowBFSRange 14 1024 1536 = true := by rfl
lemma checkRowBFS_14_3 : checkRowBFSRange 14 1536 2048 = true := by rfl
lemma checkRowBFS_14_4 : checkRowBFSRange 14 2048 2300 = true := by rfl
lemma checkRowBFS_15_0 : checkRowBFSRange 15 0 512 = true := by rfl
lemma checkRowBFS_15_1 : checkRowBFSRange 15 512 1024 = true := by rfl
lemma checkRowBFS_15_2 : checkRowBFSRange 15 1024 1536 = true := by rfl
lemma checkRowBFS_15_3 : checkRowBFSRange 15 1536 2048 = true := by rfl
lemma checkRowBFS_15_4 : checkRowBFSRange 15 2048 2300 = true := by rfl

end Stab3Purity.B1
