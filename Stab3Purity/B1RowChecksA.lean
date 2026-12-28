module

public import Stab3Purity.B1RowData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity.B1

lemma checkRowBFS_0_0 : checkRowBFSRange 0 0 512 = true := by rfl
lemma checkRowBFS_0_1 : checkRowBFSRange 0 512 1024 = true := by rfl
lemma checkRowBFS_0_2 : checkRowBFSRange 0 1024 1536 = true := by rfl
lemma checkRowBFS_0_3 : checkRowBFSRange 0 1536 2048 = true := by rfl
lemma checkRowBFS_0_4 : checkRowBFSRange 0 2048 2300 = true := by rfl
lemma checkRowBFS_1_0 : checkRowBFSRange 1 0 512 = true := by rfl
lemma checkRowBFS_1_1 : checkRowBFSRange 1 512 1024 = true := by rfl
lemma checkRowBFS_1_2 : checkRowBFSRange 1 1024 1536 = true := by rfl
lemma checkRowBFS_1_3 : checkRowBFSRange 1 1536 2048 = true := by rfl
lemma checkRowBFS_1_4 : checkRowBFSRange 1 2048 2300 = true := by rfl
lemma checkRowBFS_2_0 : checkRowBFSRange 2 0 512 = true := by rfl
lemma checkRowBFS_2_1 : checkRowBFSRange 2 512 1024 = true := by rfl
lemma checkRowBFS_2_2 : checkRowBFSRange 2 1024 1536 = true := by rfl
lemma checkRowBFS_2_3 : checkRowBFSRange 2 1536 2048 = true := by rfl
lemma checkRowBFS_2_4 : checkRowBFSRange 2 2048 2300 = true := by rfl
lemma checkRowBFS_3_0 : checkRowBFSRange 3 0 512 = true := by rfl
lemma checkRowBFS_3_1 : checkRowBFSRange 3 512 1024 = true := by rfl
lemma checkRowBFS_3_2 : checkRowBFSRange 3 1024 1536 = true := by rfl
lemma checkRowBFS_3_3 : checkRowBFSRange 3 1536 2048 = true := by rfl
lemma checkRowBFS_3_4 : checkRowBFSRange 3 2048 2300 = true := by rfl
lemma checkRowBFS_4_0 : checkRowBFSRange 4 0 512 = true := by rfl
lemma checkRowBFS_4_1 : checkRowBFSRange 4 512 1024 = true := by rfl
lemma checkRowBFS_4_2 : checkRowBFSRange 4 1024 1536 = true := by rfl
lemma checkRowBFS_4_3 : checkRowBFSRange 4 1536 2048 = true := by rfl
lemma checkRowBFS_4_4 : checkRowBFSRange 4 2048 2300 = true := by rfl
lemma checkRowBFS_5_0 : checkRowBFSRange 5 0 512 = true := by rfl
lemma checkRowBFS_5_1 : checkRowBFSRange 5 512 1024 = true := by rfl
lemma checkRowBFS_5_2 : checkRowBFSRange 5 1024 1536 = true := by rfl
lemma checkRowBFS_5_3 : checkRowBFSRange 5 1536 2048 = true := by rfl
lemma checkRowBFS_5_4 : checkRowBFSRange 5 2048 2300 = true := by rfl
lemma checkRowBFS_6_0 : checkRowBFSRange 6 0 512 = true := by rfl
lemma checkRowBFS_6_1 : checkRowBFSRange 6 512 1024 = true := by rfl
lemma checkRowBFS_6_2 : checkRowBFSRange 6 1024 1536 = true := by rfl
lemma checkRowBFS_6_3 : checkRowBFSRange 6 1536 2048 = true := by rfl
lemma checkRowBFS_6_4 : checkRowBFSRange 6 2048 2300 = true := by rfl
lemma checkRowBFS_7_0 : checkRowBFSRange 7 0 512 = true := by rfl
lemma checkRowBFS_7_1 : checkRowBFSRange 7 512 1024 = true := by rfl
lemma checkRowBFS_7_2 : checkRowBFSRange 7 1024 1536 = true := by rfl
lemma checkRowBFS_7_3 : checkRowBFSRange 7 1536 2048 = true := by rfl
lemma checkRowBFS_7_4 : checkRowBFSRange 7 2048 2300 = true := by rfl

end Stab3Purity.B1
