module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 45 through 50. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_45 : checkCoverVert 45 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_46 : checkCoverVert 46 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_47 : checkCoverVert 47 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_48 : checkCoverVert 48 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_49 : checkCoverVert 49 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_50 : checkCoverVert 50 = true := by rfl

end Stab3Purity.B1
