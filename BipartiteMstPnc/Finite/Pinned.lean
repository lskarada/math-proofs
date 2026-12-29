module

public import BipartiteMstPnc.Finite.Correspondence
import BipartiteMstPnc.Finite.Proof

namespace MstDisjoint

/-- The strict inequality for the pinned coalescent probabilities at all fourteen sizes. -/
public theorem pinned_disjoint (n : ℕ) (hl : 3 ≤ n) (hu : n ≤ 16) :
    BipartiteMST.pDisj n < (BipartiteMST.p0 n n) ^ 2 :=
  pinned_of_compact (mst_bipartite_disjoint_3_16_impl n hl hu)

end MstDisjoint
