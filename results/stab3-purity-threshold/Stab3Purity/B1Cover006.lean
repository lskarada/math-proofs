module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 6 through 11. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_6 : checkCoverVert 6 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_7 : checkCoverVert 7 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_8 : checkCoverVert 8 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_9 : checkCoverVert 9 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_10 : checkCoverVert 10 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_11 : checkCoverVert 11 = true := by rfl

end Stab3Purity.B1
