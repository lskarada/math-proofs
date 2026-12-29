module

public import BipartiteMstPnc.Finite.Range
public import BipartiteMstPnc.Finite.TestSound

@[expose] public section

namespace MstDisjoint

/-- The scale bounds and all step equalities restrict to each smaller square.
Only the final gap comparison depends on the requested size. -/
theorem disjoint_of_range (N L D z : ℕ) (T : ℕ → ℕ → ℕ) (lo hi : ℕ)
    (hs : scalesOK N L D z hi = true) (ht : gridOK N L z T hi = true)
    (hg : gapsOK L D z T lo hi = true) (n : ℕ) (h2 : 2 ≤ n)
    (hl : lo ≤ n) (hu : n ≤ hi) : pDisj n < (p0 n) ^ 2 := by
  obtain ⟨_, hN, hLp, hDp, hz, hL, hD⟩ := scalesOK_sound N L D z hi hs
  have hgrid := gridOK_sound N L z T hi ht
  have hgap : gapOK L D z T n = true := by
    rw [gapsOK, fastAll_iff] at hg
    have h := hg (n - lo) (Nat.lt_succ_of_le (Nat.sub_le_sub_right hu lo))
    change gapOK L D z T (n - lo + lo) = true at h
    rw [Nat.sub_add_cancel hl] at h
    exact h
  exact disjoint_of_table N L D z T n h2
    ((Nat.mul_le_mul hu hu).trans hN) hLp hDp
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right L (Nat.add_le_add hu hu)) hz) hL
    (fun s hpos hle => hD s hpos (hle.trans (Nat.mul_le_mul_left 2 hu)))
    (fun a ha b hb => hgrid a (ha.trans hu) b (hb.trans hu))
    (gapOK_sound L D z T n hgap)

end MstDisjoint
