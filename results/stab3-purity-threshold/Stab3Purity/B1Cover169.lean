module

public import Stab3Purity.B1KronData

@[expose] public section

namespace Stab3Purity.B1

/-! Exact checks for covering vertices 169 through 174. -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_169 : checkCoverVert 169 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_170 : checkCoverVert 170 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_171 : checkCoverVert 171 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_172 : checkCoverVert 172 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_173 : checkCoverVert 173 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_174 : checkCoverVert 174 = true := by rfl

end Stab3Purity.B1
