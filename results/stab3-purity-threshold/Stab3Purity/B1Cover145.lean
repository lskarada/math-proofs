module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 145 through 150. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_145 : checkCoverVert 145 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_146 : checkCoverVert 146 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_147 : checkCoverVert 147 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_148 : checkCoverVert 148 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_149 : checkCoverVert 149 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_150 : checkCoverVert 150 = true := by rfl

end Stab3Purity.B1
