module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 81 through 86. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_81 : checkCoverVert 81 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_82 : checkCoverVert 82 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_83 : checkCoverVert 83 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_84 : checkCoverVert 84 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_85 : checkCoverVert 85 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_86 : checkCoverVert 86 = true := by rfl

end Stab3Purity.B1
