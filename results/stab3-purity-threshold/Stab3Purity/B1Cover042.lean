module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 42 through 44. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_42 : checkCoverVert 42 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_43 : checkCoverVert 43 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_44 : checkCoverVert 44 = true := by rfl

end Stab3Purity.B1
