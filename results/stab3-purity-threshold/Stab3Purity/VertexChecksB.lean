module

public import Stab3Purity.VertexChecksA
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Perm

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity

lemma checkGenPerm1080_6 : checkGenPerm1080_r 6 = true := by rfl
lemma checkGenPerm1080_7 : checkGenPerm1080_r 7 = true := by rfl
lemma checkGenPerm1080_8 : checkGenPerm1080_r 8 = true := by rfl
lemma checkGenPerm1080_9 : checkGenPerm1080_r 9 = true := by rfl
lemma checkGenPerm1080_10 : checkGenPerm1080_r 10 = true := by rfl
lemma checkGenPerm1080_11 : checkGenPerm1080_r 11 = true := by rfl

end Stab3Purity
