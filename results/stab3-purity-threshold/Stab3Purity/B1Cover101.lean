module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 101 through 106. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_101 : checkCoverVert 101 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_102 : checkCoverVert 102 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_103 : checkCoverVert 103 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_104 : checkCoverVert 104 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_105 : checkCoverVert 105 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_106 : checkCoverVert 106 = true := by rfl

end Stab3Purity.B1
