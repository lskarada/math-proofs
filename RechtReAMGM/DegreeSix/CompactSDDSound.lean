module

public import RechtReAMGM.DegreeSix.CompactSDD
public import RechtReAMGM.DegreeSix.BilinearSound
public import RechtReAMGM.DegreeSix.BalancedSound
public import RechtReAMGM.DegreeSix.Core.SDD

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core.Box

/-- Symmetry converts the first transposed product into the row action.
Decoding then recovers the full congruence, including trailing zeros. -/
theorem sdd_sound {h k : ℕ} {C T : IMat} (hv : sdd h k C T = true) :
    checkSDD k C T = true := by
  simp only [sdd, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Nat.blt_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hlC, hwC⟩, hsym⟩, hlT⟩, hwT⟩, hpos⟩, hb⟩, hdd⟩ := hv
  simp only [checkSDD, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨hlC, hwC⟩, hsym⟩, hlT⟩, hpos⟩, ?_⟩
  have heq : mulT (mulT (transpose k T) C) (transpose k T) =
      ((transpose k T).map (action (Nat.mul 2 h) C T)).map (fun x => decode h k x.1) := by
    conv_lhs => rw [hsym]
    simp only [mulT, List.map_map]
    apply List.map_congr_left
    intro r hr
    have hg := action_good (Nat.mul 2 h) k C T r hwC hwT
    have hbound : (action (Nat.mul 2 h) C T r).2 < h := hb _ (List.mem_map_of_mem hr)
    exact (decode_sound (k := k) hg hbound (by rw [List.length_map, length_transpose])).symm
  rw [heq]
  exact hdd

end RechtReAMGM.DegreeSix.Core.Box
