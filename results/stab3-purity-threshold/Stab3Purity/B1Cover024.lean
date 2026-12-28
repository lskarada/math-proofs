module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 24 through 29. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_24 : checkCoverVert 24 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_25 : checkCoverVert 25 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_26 : checkCoverVert 26 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_27 : checkCoverVert 27 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_28 : checkCoverVert 28 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_29 : checkCoverVert 29 = true := by rfl

end Stab3Purity.B1
