module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 87 through 88. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_87 : checkCoverVert 87 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_88 : checkCoverVert 88 = true := by rfl

end Stab3Purity.B1
