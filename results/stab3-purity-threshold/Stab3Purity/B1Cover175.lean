module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 175 through 175. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_175 : checkCoverVert 175 = true := by rfl

end Stab3Purity.B1
