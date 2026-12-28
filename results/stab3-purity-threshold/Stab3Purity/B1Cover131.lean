module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 131 through 132. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_131 : checkCoverVert 131 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_132 : checkCoverVert 132 = true := by rfl

end Stab3Purity.B1
