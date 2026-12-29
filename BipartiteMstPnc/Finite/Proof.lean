module

public import BipartiteMstPnc.Finite.Defs
import BipartiteMstPnc.Finite.CompleteData
import BipartiteMstPnc.Finite.RangeSound
import BipartiteMstPnc.Finite.TopHalf
import BipartiteMstPnc.Finite.TriangleSound

namespace MstDisjoint

/-- The shared triangular table certifies the strict inequality at all fourteen sizes. -/
public theorem mst_bipartite_disjoint_3_16_impl (n : ℕ) (hl : 3 ≤ n) (hu : n ≤ 16) :
    pDisj n < (p0 n) ^ 2 :=
  disjoint_of_range Complete.N Complete.L Complete.D Complete.z Complete.T 3 16
    (scales_of_upper_half 128 Complete.L Complete.D Complete.z 16
      Complete.sizes Complete.upperL Complete.allD)
    (Triangle.grid Complete.N Complete.L Complete.z 16) Complete.gaps
    n (by omega) hl hu

end MstDisjoint
