module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 63 through 68. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_63 : checkCoverVert 63 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_64 : checkCoverVert 64 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_65 : checkCoverVert 65 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_66 : checkCoverVert 66 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_67 : checkCoverVert 67 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_68 : checkCoverVert 68 = true := by rfl

end Stab3Purity.B1
