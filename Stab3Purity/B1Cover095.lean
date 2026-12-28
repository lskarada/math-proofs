module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 95 through 100. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_95 : checkCoverVert 95 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_96 : checkCoverVert 96 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_97 : checkCoverVert 97 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_98 : checkCoverVert 98 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_99 : checkCoverVert 99 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_100 : checkCoverVert 100 = true := by rfl

end Stab3Purity.B1
