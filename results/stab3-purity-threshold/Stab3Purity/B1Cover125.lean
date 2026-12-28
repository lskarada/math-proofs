module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 125 through 130. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_125 : checkCoverVert 125 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_126 : checkCoverVert 126 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_127 : checkCoverVert 127 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_128 : checkCoverVert 128 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_129 : checkCoverVert 129 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_130 : checkCoverVert 130 = true := by rfl

end Stab3Purity.B1
