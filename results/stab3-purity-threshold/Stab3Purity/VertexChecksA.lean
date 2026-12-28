module

public import Stab3Purity.CliffordGenerators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Perm

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity

lemma checkGenPerm1080_0 : checkGenPerm1080_r 0 = true := by rfl
lemma checkGenPerm1080_1 : checkGenPerm1080_r 1 = true := by rfl
lemma checkGenPerm1080_2 : checkGenPerm1080_r 2 = true := by rfl
lemma checkGenPerm1080_3 : checkGenPerm1080_r 3 = true := by rfl
lemma checkGenPerm1080_4 : checkGenPerm1080_r 4 = true := by rfl
lemma checkGenPerm1080_5 : checkGenPerm1080_r 5 = true := by rfl

end Stab3Purity
