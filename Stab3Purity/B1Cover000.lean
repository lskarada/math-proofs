module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 0 through 5. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_0 : checkCoverVert 0 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_1 : checkCoverVert 1 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_2 : checkCoverVert 2 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_3 : checkCoverVert 3 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_4 : checkCoverVert 4 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_5 : checkCoverVert 5 = true := by rfl

end Stab3Purity.B1
