module

public import Stab3Purity.B0KronData

@[expose] public section

namespace Stab3Purity.B0

/-! Exact checks for covering vertices 12 through 17. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_12 : checkCoverVert 12 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_13 : checkCoverVert 13 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_14 : checkCoverVert 14 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_15 : checkCoverVert 15 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_16 : checkCoverVert 16 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_17 : checkCoverVert 17 = true := by rfl

end Stab3Purity.B0
