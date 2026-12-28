module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 18 through 23. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_18 : checkCoverVert 18 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_19 : checkCoverVert 19 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_20 : checkCoverVert 20 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_21 : checkCoverVert 21 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_22 : checkCoverVert 22 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_23 : checkCoverVert 23 = true := by rfl

end Stab3Purity.B1
