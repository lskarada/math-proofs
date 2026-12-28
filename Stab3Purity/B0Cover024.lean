module

public import Stab3Purity.B0KronData

@[expose] public section

namespace Stab3Purity.B0

/-! Exact checks for covering vertices 24 through 24. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_24 : checkCoverVert 24 = true := by rfl

end Stab3Purity.B0
