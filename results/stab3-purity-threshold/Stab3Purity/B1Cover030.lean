module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 30 through 35. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_30 : checkCoverVert 30 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_31 : checkCoverVert 31 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_32 : checkCoverVert 32 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_33 : checkCoverVert 33 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_34 : checkCoverVert 34 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_35 : checkCoverVert 35 = true := by rfl

end Stab3Purity.B1
