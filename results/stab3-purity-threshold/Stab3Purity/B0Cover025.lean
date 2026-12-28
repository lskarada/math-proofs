module

public import Stab3Purity.B0KronData

@[expose] public section

namespace Stab3Purity.B0

/-! Exact checks for covering vertices 25 through 30. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_25 : checkCoverVert 25 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_26 : checkCoverVert 26 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_27 : checkCoverVert 27 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_28 : checkCoverVert 28 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_29 : checkCoverVert 29 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_30 : checkCoverVert 30 = true := by rfl

end Stab3Purity.B0
