module

public import BipartiteMstPnc.Finite.TestSound

@[expose] public section

namespace MstDisjoint

/-- For each positive s ≤ m, the first multiple of s above m is at most 2m. -/
theorem dvd_of_upper_half (m L : ℕ)
    (upper : ∀ t, m < t → t ≤ 2 * m → t ∣ L)
    (s : ℕ) (hs : 0 < s) (ht : s ≤ 2 * m) : s ∣ L := by
  by_cases h : m < s
  · exact upper s h ht
  have hr := Nat.mod_lt m hs
  have hq := Nat.mod_add_div m s
  have hd : s ∣ s * (m / s) + s :=
    ⟨m / s + 1, (Nat.mul_succ s (m / s)).symm⟩
  exact Nat.dvd_trans hd (upper _ (by omega) (by omega))

/-- Only the upper half of the large denominator test needs to be evaluated. -/
theorem scales_of_upper_half (m L D z n : ℕ)
    (hsize : (Nat.ble 2 n &&
      Nat.ble (Nat.mul n n) (2 * m) &&
      Nat.blt 0 L &&
      Nat.blt 0 D &&
      Nat.blt (Nat.mul (Nat.add n n) L) z) = true)
    (hL : fastAll (fun r => Nat.beq (Nat.mod L (Nat.succ (Nat.add m r))) 0) m = true)
    (hD : fastAll (fun r => Nat.beq (Nat.mod D (Nat.succ r)) 0) (Nat.mul 2 n) = true) :
    scalesOK (2 * m) L D z n = true := by
  unfold scalesOK
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff]
  refine ⟨⟨hsize, ?_⟩, hD⟩
  simp only [fastAll_iff, Nat.beq_eq] at hL ⊢
  have upper (t : ℕ) (hlo : m < t) (hhi : t ≤ 2 * m) : t ∣ L := by
    have h := Nat.dvd_of_mod_eq_zero (hL (t - m - 1) (by omega))
    change m + (t - m - 1) + 1 ∣ L at h
    rwa [show m + (t - m - 1) + 1 = t by omega] at h
  intro r hr
  exact Nat.mod_eq_zero_of_dvd (dvd_of_upper_half m L upper r.succ (Nat.succ_pos r) hr)

end MstDisjoint
