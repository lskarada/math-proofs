module

public import BipartiteMstPnc.Finite.Test
public import BipartiteMstPnc.Finite.Certificate
public import BipartiteMstPnc.Finite.FastSound

/-!
# Soundness of the Boolean table checks

The proof is uniform in `T`. Its construction plays no part in the implication
from successful checks to the strict inequality.
-/

@[expose] public section

namespace MstDisjoint

theorem scalesOK_sound (N L D z n : ℕ) (h : scalesOK N L D z n = true) :
    2 ≤ n ∧ n * n ≤ N ∧ 0 < L ∧ 0 < D ∧ (n + n) * L < z ∧
    (∀ r < N, r + 1 ∣ L) ∧ (∀ s, 0 < s → s ≤ 2 * n → s ∣ D) := by
  simp only [scalesOK, Bool.and_eq_true, and_assoc, Nat.ble_eq, Nat.blt_eq,
    fastAll_iff, Nat.beq_eq] at h
  obtain ⟨hn, hs, hl, hp, hz, hL, hD⟩ := h
  refine ⟨hn, hs, hl, hp, hz, ?_, ?_⟩
  · exact fun r hr => Nat.dvd_of_mod_eq_zero (hL r hr)
  · intro s hpos hle
    cases s with
    | zero => exact (Nat.lt_irrefl 0 hpos).elim
    | succ r => exact Nat.dvd_of_mod_eq_zero (hD r (Nat.lt_of_succ_le hle))

theorem rowOK_sound (N L z : ℕ) (T : ℕ → ℕ → ℕ) (n a : ℕ)
    (h : rowOK N L z T n a = true) :
    ∀ b ≤ n, T a b = step N L z T a b := by
  simp only [rowOK, fastAll_iff, Nat.beq_eq, fastStep_eq] at h
  exact fun b hb => h b (Nat.lt_succ_of_le hb)

theorem gridOK_sound (N L z : ℕ) (T : ℕ → ℕ → ℕ) (n : ℕ)
    (h : gridOK N L z T n = true) :
    ∀ a ≤ n, ∀ b ≤ n, T a b = step N L z T a b := by
  rw [gridOK, fastAll_iff] at h
  exact fun a ha => rowOK_sound N L z T n a (h a (Nat.lt_succ_of_le ha))

theorem gapOK_sound (L D z : ℕ) (T : ℕ → ℕ → ℕ) (n : ℕ)
    (h : gapOK L D z T n = true) :
    L * D * (2 * n - 1) * (n - 1) * (3 * n - 1) < n * n * readout D z T n := by
  simp only [gapOK, Nat.blt_eq, fastReadout_eq] at h
  exact h

/-- Any table passing the finite checks certifies the coalescent inequality. -/
theorem disjoint_of_checks (N L D z : ℕ) (T : ℕ → ℕ → ℕ) (n : ℕ)
    (h : certificateOK N L D z T n = true) : pDisj n < (p0 n) ^ 2 := by
  simp only [certificateOK, Bool.and_eq_true] at h
  obtain ⟨⟨hscale, hgrid⟩, hgap⟩ := h
  obtain ⟨hn, hs, hl, hp, hz, hL, hD⟩ := scalesOK_sound N L D z n hscale
  exact disjoint_of_table N L D z T n hn hs hl hp hz hL hD
    (gridOK_sound N L z T n hgrid) (gapOK_sound L D z T n hgap)

end MstDisjoint
