import MathStudio.Solutions.PS1D_Part7b

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

set_option maxHeartbeats 1600000 in
/-- Tier 4c of Lemma 8: `d = 7`, `p_i ≤ 161 / 1000`. -/
private lemma lemma8_d7
    (p : Fin 8 → ℝ) (y : Fin 8 → Fin 7 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp_hi : ∀ i, p i ≤ 161 / 1000) :
    ∃ J : Fin 3 → Fin 8,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤
        (5 / 21 : ℝ) * ∑ i, p i * normSq (y i) := by
  have hp_lt : ∀ i, p i < 1 / 6 := fun i => by linarith [hp_hi i]
  obtain ⟨lam, hlam0, hlam1, hPhi_ge, hPhi_eq⟩ := lemma8_choose_lambda (d := 7) (by omega) p hp hp_sum hp_lt
  have hCm7 : (((7 + 1 : ℕ) : ℝ) / (((7 + 1 : ℕ) : ℝ) - 6)) = (4 : ℝ) := by norm_num
  have hPhi_ge' : (4 : ℝ) ≤ ∑ i, phiVal (p i) ((1 - lam) * p i + lam * qtM 8 (p i)) := by
    rw [← hCm7]; exact hPhi_ge
  let qhat : Fin 8 → ℝ := fun i => (1 - lam) * p i + lam * qtM 8 (p i)
  have hq_ge : ∀ i, p i ≤ qhat i := fun i => by
    dsimp only [qhat]; have := (qtM_bounds (m := 8) (by omega) (hp i) (hp_lt i)).1; nlinarith only [hlam0, hlam1, this]
  have hq_cap : ∀ i, (1 - 6 * p i) * qhat i ≤ p i := fun i => by
    dsimp only [qhat]
    have h1 := (qtM_bounds (m := 8) (by omega) (hp i) (hp_lt i)).2
    have h16 : 0 < 1 - 6 * p i := by linarith [hp_lt i]
    have h2 : (1 - 6 * p i) * qtM 8 (p i) ≤ p i := (le_div_iff₀' h16).mp h1
    have h3 : (1 - 6 * p i) * p i ≤ p i := by nlinarith only [hp i]
    nlinarith only [hlam0, hlam1, h2, h3]
  have hq_zero : ∀ i, p i = 0 → qhat i = 0 := fun i hi => by
    dsimp only [qhat]; rw [hi]; rw [qtM_eq_lo (by norm_num)]; norm_num
  obtain ⟨g, _, hMg⟩ := lemma8_spd_solve p qhat hp hp_lt hq_zero
  have h521 : (((7 : ℕ) : ℝ) - 2) / (3 * ((7 : ℕ) : ℝ)) = 5 / 21 := by norm_num
  rw [← h521]
  refine lemma8_from_g_pair_nonneg (d := 7) (by omega) p y qhat g hp hp_sum hcenter hp_lt hq_cap hPhi_ge hMg ?_
  -- Prove `g i + g j ≥ 0` for all distinct active `i, j`:
  -- Case 1: `|Im| ≥ 2` → contradiction via `lemma8_d7_km{2..6}`!
  -- Case 2: `|Im| = 1`, `Im = {a}` → if `g a + g b < 0` for some `b ≠ a`, contradiction via `lemma8_d7_km1`!
  let Im := Finset.univ.filter (fun i => 0 < p i ∧ g i < 0)
  let Ip := Finset.univ.filter (fun i => 0 < p i ∧ 0 ≤ g i)
  have hdisj : Disjoint Ip Im := by
    rw [Finset.disjoint_left]; intro i h1 h2; linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
  have hpart : ∀ i : Fin 8, 0 < p i → i ∈ Ip ∨ i ∈ Im := fun i hpos => by
    by_cases hgi : 0 ≤ g i
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, hgi⟩
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, lt_of_not_ge hgi⟩
  have hIm_le1 : Im.card ≤ 1 := by
    by_contra hge2; push_neg at hge2
    have hIm_ne : Im.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨kstar, hkstar, hkstar_max⟩ := Finset.exists_max_image Im p hIm_ne
    obtain ⟨istar, histar, hlt⟩ := lemma8_eq1_eq2 p qhat g hp hp_lt hq_ge hMg Im Ip rfl rfl kstar hkstar hkstar_max
    have hpart_p : (∑ i ∈ Ip, p i) + (∑ k ∈ Im, p k) = 1 := by
      rw [← Finset.sum_union hdisj, ← hp_sum]
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hnot => ?_)
      by_contra hne; rcases hpart i (lt_of_le_of_ne (hp i) (Ne.symm hne)) with h1 | h2
      · exact hnot (Finset.mem_union_left _ h1)
      · exact hnot (Finset.mem_union_right _ h2)
    let P := ∑ i ∈ Ip, p i
    let yv := p kstar
    have hyv_pos : 0 < yv := (Finset.mem_filter.mp hkstar).2.1
    have hyv_hi : yv ≤ 161 / 1000 := hp_hi kstar
    have hyv_le_1P : yv ≤ 1 - P := by
      have := Finset.single_le_sum (fun k _ => hp k) hkstar; dsimp only [P, yv]; linarith
    have hP_le1 : P ≤ 1 := by have : 0 ≤ ∑ k ∈ Im, p k := Finset.sum_nonneg (fun k _ => hp k); dsimp only [P]; linarith
    by_cases hP_small : P ≤ 161 / 1000
    · exact lemma8_small_P (d := 7) (by omega) p qhat lam hlam0 hlam1 hp hp_sum hp_hi
        (fun _ => rfl) Im Ip hdisj hpart_p hP_small kstar hkstar hyv_pos istar histar hlt
    push_neg at hP_small
    have hA_le : ∑ i, phiVal (p i) (p i) ≤ 7 / 5 := by
      have h1 := phiVal_self_sum_le p hp hp_sum (τ := 161 / 1000) (by norm_num) hp_hi; linarith
    have hPhi_lin : ∑ i, phiVal (p i) (qhat i) =
        (1 - lam) * (∑ i, phiVal (p i) (p i)) + lam * (∑ i, phiVal (p i) (qtM 8 (p i))) := by
      have hpt : ∀ i, phiVal (p i) (qhat i) = (1 - lam) * phiVal (p i) (p i) + lam * phiVal (p i) (qtM 8 (p i)) := by
        intro i; dsimp only [qhat]; unfold phiVal
        have h49 : 4 - 9 * p i ≠ 0 := by linarith [hp_lt i]
        have h49r : 4 - p i * 9 ≠ 0 := by linarith [hp_lt i]
        field_simp [h49, h49r]; ring
      rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hlam_pos : 0 < lam := by
      by_contra h; have h0 : lam = 0 := le_antisymm (not_lt.mp h) hlam0
      have hge : (4 : ℝ) ≤ (1 - lam) * (∑ i, phiVal (p i) (p i)) + lam * (∑ i, phiVal (p i) (qtM 8 (p i))) := by
        rw [← hPhi_lin]; exact hPhi_ge'
      rw [h0] at hge; linarith
    have hR1 := lemma8_R1_identity (d := 7) (by omega) p qhat lam 4 hp hp_lt (fun _ => rfl)
      (by rw [← hCm7]; exact hPhi_eq hlam_pos) Im Ip hdisj hpart
    have hphi1_nn : 0 ≤ ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) :=
      Finset.sum_nonneg (fun i _ => phiVal_sub_nonneg (by linarith [hp_lt i])
        ((le_div_iff₀' (by linarith [hp_lt i])).mp (qtM_bounds (m := 8) (by omega) (hp i) (hp_lt i)).2))
    have hcard_sum : Ip.card + Im.card ≤ 8 := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact le_trans (Finset.card_le_univ _) (by simp)
    have hIp_ne : Ip.Nonempty := ⟨istar, histar⟩
    have hIp_ge2 : 2 ≤ Ip.card := by
      by_contra h; have hle1 : Ip.card ≤ 1 := by omega
      have hP1 : P ≤ (Ip.card : ℝ) * (161 / 1000 : ℝ) := by
        have := Finset.sum_le_sum (fun i (_ : i ∈ Ip) => hp_hi i)
        rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
      have : (Ip.card : ℝ) ≤ 1 := by exact_mod_cast hle1
      nlinarith only [hP1, this, hP_small]
    have hIm_range : Im.card = 2 ∨ Im.card = 3 ∨ Im.card = 4 ∨ Im.card = 5 ∨ Im.card = 6 := by omega
    rcases hIm_range with hkm | hkm | hkm | hkm | hkm
    · have hIp_le : (Ip.card : ℝ) ≤ 6 := by exact_mod_cast (by omega : Ip.card ≤ 6)
      have hrem_ne : (Im.erase kstar).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have : (Im.erase kstar).card = 0 := by rw [he]; simp
        rw [Finset.card_erase_of_mem hkstar] at this; omega
      have hrem_le : ((Im.erase kstar).card : ℝ) ≤ 1 := by
        rw [Finset.card_erase_of_mem hkstar]; exact_mod_cast (by omega : Im.card - 1 ≤ 1)
      have hP_lo_km : 1 - 2 * (161 / 1000 : ℝ) ≤ P := by
        have h1 : ∑ k ∈ Im, p k ≤ 2 * (161 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun k (_ : k ∈ Im) => hp_hi k)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this ⊢; linarith
        dsimp only [P]; linarith
      have hP_hi_km : P ≤ 6 * (161 / 1000 : ℝ) := by
        have h1 : ∑ i ∈ Ip, p i ≤ (Ip.card : ℝ) * (161 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun i (_ : i ∈ Ip) => hp_hi i)
          rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
        dsimp only [P]; nlinarith only [h1, hIp_le]
      have hyv_lo : (1 - P) / 2 ≤ yv := by
        have h1 : 1 - P ≤ 2 * yv := by
          have := Finset.sum_le_sum (fun k hk => hkstar_max k hk)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this; dsimp only [P]; linarith
        linarith
      have hphi0_ge : (3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1) ≤
          ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
        have h1 := sum_phi0_ge_quad p hp hp_lt Ip hIp_ne hIp_le
        have h2 : (3 / 2 : ℝ) * yv ^ 2 ≤ 6 * yv ^ 2 / (4 - 9 * yv) := by
          rw [le_div_iff₀ (by linarith)]; nlinarith only [sq_nonneg yv, hyv_pos]
        have h3 := sum_phi0_ge_quad p hp hp_lt (Im.erase kstar) hrem_ne hrem_le
        have hSrem : ∑ k ∈ Im.erase kstar, p k = 1 - P - yv := by
          have := Finset.add_sum_erase Im p hkstar; dsimp only [P, yv]; linarith
        rw [hSrem] at h3
        have hIm_sp := Finset.add_sum_erase Im (fun k => 6 * (p k) ^ 2 / (4 - 9 * p k)) hkstar
        have h4 : (∑ i ∈ Ip, 6 * (p i) ^ 2 / (4 - 9 * p i)) + (∑ k ∈ Im, 6 * (p k) ^ 2 / (4 - 9 * p k)) ≤
            ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_univ_sum_of_nonneg (fun i => div_nonneg (by positivity) (by linarith [hp_lt i]))
        linarith
      have hdQm_ge : (qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1 ≤ ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
        have h1 := sum_dQm_ge (d := 7) (by omega) (by omega) p hp hp_hi Im kstar hkstar hrem_ne hrem_le
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        rw [hSm] at h1; exact h1
      have hphi1_fn : (6 : ℝ) / 8 ≤ P → (4 / 7 : ℝ) * (8 * P - 6) ^ 2 / 6 ≤ ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) := by
        intro hP_ge
        have h1 := sum_phi1_d7_ge p hp hp_lt Ip hIp_ne hIp_le hP_ge
        have h2 : ∑ i ∈ Ip, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) ≤
            ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) :=
          Finset.sum_le_univ_sum_of_nonneg (fun i => phiVal_sub_nonneg (by linarith [hp_lt i])
            ((le_div_iff₀' (by linarith [hp_lt i])).mp (qtM_bounds (m := 8) (by omega) (hp i) (hp_lt i)).2))
        linarith
      have hRHS_km : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
          (1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
          lam * (4 - 2 * (1 - P) - 2 * ((qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1) - ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i))) := by
        have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
          have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by dsimp only [qhat]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
        have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
        have h3 := mul_le_mul_of_nonneg_left hdQm_ge hlam0
        linarith only [hR1, hQm_eq, h1, h3]
      have hbase_km : (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) ≤
          (1 - 2 * p istar - 2 * yv) * (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) := by
        have hr_le : ((Ip.erase istar).card : ℝ) ≤ 5 := by
          rw [Finset.card_erase_of_mem histar]
          have : 1 ≤ Ip.card := Finset.card_pos.mpr hIp_ne
          exact_mod_cast (by omega : Ip.card - 1 ≤ 5)
        have hF1 := lemma8_F_lower p hp hp_lt Ip istar histar (by linarith [hp_hi istar]) hr_le
        have hmono := lemma8_F_mono_x (hp istar) (hp_hi istar) (by norm_num) (le_of_lt hyv_pos) hyv_hi
          (by norm_num : (1 : ℝ) ≤ 5) (le_of_lt hP_small) hP_le1 (by linarith)
        have h12 : 0 < 1 - 2 * p istar - 2 * yv := by linarith [hp_hi istar, hyv_hi]
        dsimp only [] at hF1; nlinarith only [hmono, hF1, h12]
      have hbt_nn : 0 ≤ qhat kstar / yv := div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
      have hL_lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbase_km hbt_nn) (by rw [mul_assoc] at hlt; exact lt_of_lt_of_le hlt hRHS_km)
      have hB_le' : ∑ i, phiVal (p i) (qtM 8 (p i)) ≤ (67 / 10 : ℝ) * P + (phiVal yv (qtM 8 yv) / yv) * (1 - P) := by
        have h1 := phiVal_d7_B_bound p hp hp_hi Im Ip hdisj hpart kstar hkstar hkstar_max hyv_pos
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        dsimp only [P, yv] at h1 ⊢; rw [hSm] at h1; exact h1
      by_cases hkm2_lam : 839 / 1000 ≤ P ∧ yv ≤ 1 / 8
      · rcases hkm2_lam with ⟨hP_839, hyv_18⟩
        have hIp_card6 : Ip.card = 6 := by
          by_contra hne
          have hIp_le5 : Ip.card ≤ 5 := by omega
          have hP_le5 : P ≤ 5 * (161 / 1000 : ℝ) := by
            have h1 : ∑ i ∈ Ip, p i ≤ (Ip.card : ℝ) * (161 / 1000 : ℝ) := by
              have := Finset.sum_le_sum (fun i (_ : i ∈ Ip) => hp_hi i)
              rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
            have h2 : (Ip.card : ℝ) ≤ 5 := by exact_mod_cast hIp_le5
            dsimp only [P]; nlinarith only [h1, h2]
          linarith
        have hbt_nn : 0 ≤ qhat kstar / yv := div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
        have hlt_base := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbase_km hbt_nn) (by rw [mul_assoc] at hlt; exact hlt)
        exact lemma8_d7_km2_lam p qhat lam hlam0 hlam1 hp hp_hi (fun _ => rfl) Im Ip hdisj hpart_p
          hIp_card6 hkm kstar hkstar hP_839 (by linarith) hyv_pos hyv_lo hyv_18 hyv_le_1P hR1 hlt_base
      · have hnot_lo : P ≤ 839 / 1000 ∨ 1 / 8 < yv := by
          by_contra h; push_neg at h; exact hkm2_lam ⟨le_of_lt h.1, h.2⟩
        have hP_le78 : P ≤ 7 / 8 := by
          rcases hnot_lo with h | h
          · linarith
          · linarith [hyv_le_1P]
        exact lemma8_d7_km2_comb hlam0 hlam1 hA_le hB_le' (by rw [← hPhi_lin]; exact hPhi_ge')
          (by linarith) hP_le78 hyv_pos hyv_lo hyv_hi hyv_le_1P hnot_lo rfl hphi1_nn hphi1_fn hL_lt
    · have hIp_le : (Ip.card : ℝ) ≤ 5 := by exact_mod_cast (by omega : Ip.card ≤ 5)
      have hrem_ne : (Im.erase kstar).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have : (Im.erase kstar).card = 0 := by rw [he]; simp
        rw [Finset.card_erase_of_mem hkstar] at this; omega
      have hrem_le : ((Im.erase kstar).card : ℝ) ≤ 2 := by
        rw [Finset.card_erase_of_mem hkstar]; exact_mod_cast (by omega : Im.card - 1 ≤ 2)
      have hP_lo_km : 1 - 3 * (161 / 1000 : ℝ) ≤ P := by
        have h1 : ∑ k ∈ Im, p k ≤ 3 * (161 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun k (_ : k ∈ Im) => hp_hi k)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this ⊢; linarith
        dsimp only [P]; linarith
      have hP_hi_km : P ≤ 5 * (161 / 1000 : ℝ) := by
        have h1 : ∑ i ∈ Ip, p i ≤ (Ip.card : ℝ) * (161 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun i (_ : i ∈ Ip) => hp_hi i)
          rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
        dsimp only [P]; nlinarith only [h1, hIp_le]
      have hyv_lo : (1 - P) / 3 ≤ yv := by
        have h1 : 1 - P ≤ 3 * yv := by
          have := Finset.sum_le_sum (fun k hk => hkstar_max k hk)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this; dsimp only [P]; linarith
        linarith
      have hphi0_ge : (3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2) ≤
          ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
        have h1 := sum_phi0_ge_quad p hp hp_lt Ip hIp_ne hIp_le
        have h2 : (3 / 2 : ℝ) * yv ^ 2 ≤ 6 * yv ^ 2 / (4 - 9 * yv) := by
          rw [le_div_iff₀ (by linarith)]; nlinarith only [sq_nonneg yv, hyv_pos]
        have h3 := sum_phi0_ge_quad p hp hp_lt (Im.erase kstar) hrem_ne hrem_le
        have hSrem : ∑ k ∈ Im.erase kstar, p k = 1 - P - yv := by
          have := Finset.add_sum_erase Im p hkstar; dsimp only [P, yv]; linarith
        rw [hSrem] at h3
        have hIm_sp := Finset.add_sum_erase Im (fun k => 6 * (p k) ^ 2 / (4 - 9 * p k)) hkstar
        have h4 : (∑ i ∈ Ip, 6 * (p i) ^ 2 / (4 - 9 * p i)) + (∑ k ∈ Im, 6 * (p k) ^ 2 / (4 - 9 * p k)) ≤
            ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_univ_sum_of_nonneg (fun i => div_nonneg (by positivity) (by linarith [hp_lt i]))
        linarith
      have hdQm_ge : (qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2 ≤ ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
        have h1 := sum_dQm_ge (d := 7) (by omega) (by omega) p hp hp_hi Im kstar hkstar hrem_ne hrem_le
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        rw [hSm] at h1; exact h1
      have hphi1_fn : (5 : ℝ) / 8 ≤ P → (4 / 7 : ℝ) * (8 * P - 5) ^ 2 / 5 ≤ ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) := by
        intro hP_ge
        have h1 := sum_phi1_d7_ge p hp hp_lt Ip hIp_ne hIp_le hP_ge
        have h2 : ∑ i ∈ Ip, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) ≤
            ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) :=
          Finset.sum_le_univ_sum_of_nonneg (fun i => phiVal_sub_nonneg (by linarith [hp_lt i])
            ((le_div_iff₀' (by linarith [hp_lt i])).mp (qtM_bounds (m := 8) (by omega) (hp i) (hp_lt i)).2))
        linarith
      have hRHS_km : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
          (1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
          lam * (4 - 2 * (1 - P) - 2 * ((qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2) - ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i))) := by
        have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
          have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by dsimp only [qhat]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
        have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
        have h3 := mul_le_mul_of_nonneg_left hdQm_ge hlam0
        linarith only [hR1, hQm_eq, h1, h3]
      have hbase_km : (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 4)) ≤
          (1 - 2 * p istar - 2 * yv) * (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) := by
        have hr_le : ((Ip.erase istar).card : ℝ) ≤ 4 := by
          rw [Finset.card_erase_of_mem histar]
          have : 1 ≤ Ip.card := Finset.card_pos.mpr hIp_ne
          exact_mod_cast (by omega : Ip.card - 1 ≤ 4)
        have hF1 := lemma8_F_lower p hp hp_lt Ip istar histar (by linarith [hp_hi istar]) hr_le
        have hmono := lemma8_F_mono_x (hp istar) (hp_hi istar) (by norm_num) (le_of_lt hyv_pos) hyv_hi
          (by norm_num : (1 : ℝ) ≤ 4) (le_of_lt hP_small) hP_le1 (by linarith)
        have h12 : 0 < 1 - 2 * p istar - 2 * yv := by linarith [hp_hi istar, hyv_hi]
        dsimp only [] at hF1; nlinarith only [hmono, hF1, h12]
      have hbt_nn : 0 ≤ qhat kstar / yv := div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
      have hL_lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbase_km hbt_nn) (by rw [mul_assoc] at hlt; exact lt_of_lt_of_le hlt hRHS_km)
      have hB_le' : ∑ i, phiVal (p i) (qtM 8 (p i)) ≤ (67 / 10 : ℝ) * P + (phiVal yv (qtM 8 yv) / yv) * (1 - P) := by
        have h1 := phiVal_d7_B_bound p hp hp_hi Im Ip hdisj hpart kstar hkstar hkstar_max hyv_pos
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        dsimp only [P, yv] at h1 ⊢; rw [hSm] at h1; exact h1
      exact lemma8_d7_km3_comb hlam0 hlam1 hA_le hB_le' (by rw [← hPhi_lin]; exact hPhi_ge')
        (by linarith) (by linarith) hyv_pos hyv_lo hyv_hi hyv_le_1P rfl hphi1_nn hphi1_fn hL_lt
    · have hIp_le : (Ip.card : ℝ) ≤ 4 := by exact_mod_cast (by omega : Ip.card ≤ 4)
      have hrem_ne : (Im.erase kstar).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have : (Im.erase kstar).card = 0 := by rw [he]; simp
        rw [Finset.card_erase_of_mem hkstar] at this; omega
      have hrem_le : ((Im.erase kstar).card : ℝ) ≤ 3 := by
        rw [Finset.card_erase_of_mem hkstar]; exact_mod_cast (by omega : Im.card - 1 ≤ 3)
      have hP_lo_km : 1 - 4 * (161 / 1000 : ℝ) ≤ P := by
        have h1 : ∑ k ∈ Im, p k ≤ 4 * (161 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun k (_ : k ∈ Im) => hp_hi k)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this ⊢; linarith
        dsimp only [P]; linarith
      have hP_hi_km : P ≤ 4 * (161 / 1000 : ℝ) := by
        have h1 : ∑ i ∈ Ip, p i ≤ (Ip.card : ℝ) * (161 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun i (_ : i ∈ Ip) => hp_hi i)
          rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
        dsimp only [P]; nlinarith only [h1, hIp_le]
      have hyv_lo : (1 - P) / 4 ≤ yv := by
        have h1 : 1 - P ≤ 4 * yv := by
          have := Finset.sum_le_sum (fun k hk => hkstar_max k hk)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this; dsimp only [P]; linarith
        linarith
      have hphi0_ge : (3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3) ≤
          ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
        have h1 := sum_phi0_ge_quad p hp hp_lt Ip hIp_ne hIp_le
        have h2 : (3 / 2 : ℝ) * yv ^ 2 ≤ 6 * yv ^ 2 / (4 - 9 * yv) := by
          rw [le_div_iff₀ (by linarith)]; nlinarith only [sq_nonneg yv, hyv_pos]
        have h3 := sum_phi0_ge_quad p hp hp_lt (Im.erase kstar) hrem_ne hrem_le
        have hSrem : ∑ k ∈ Im.erase kstar, p k = 1 - P - yv := by
          have := Finset.add_sum_erase Im p hkstar; dsimp only [P, yv]; linarith
        rw [hSrem] at h3
        have hIm_sp := Finset.add_sum_erase Im (fun k => 6 * (p k) ^ 2 / (4 - 9 * p k)) hkstar
        have h4 : (∑ i ∈ Ip, 6 * (p i) ^ 2 / (4 - 9 * p i)) + (∑ k ∈ Im, 6 * (p k) ^ 2 / (4 - 9 * p k)) ≤
            ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_univ_sum_of_nonneg (fun i => div_nonneg (by positivity) (by linarith [hp_lt i]))
        linarith
      have hdQm_ge : (qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 3 ≤ ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
        have h1 := sum_dQm_ge (d := 7) (by omega) (by omega) p hp hp_hi Im kstar hkstar hrem_ne hrem_le
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        rw [hSm] at h1; exact h1
      have hphi1_fn : (4 : ℝ) / 8 ≤ P → (4 / 7 : ℝ) * (8 * P - 4) ^ 2 / 4 ≤ ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) := by
        intro hP_ge
        have h1 := sum_phi1_d7_ge p hp hp_lt Ip hIp_ne hIp_le hP_ge
        have h2 : ∑ i ∈ Ip, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) ≤
            ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) :=
          Finset.sum_le_univ_sum_of_nonneg (fun i => phiVal_sub_nonneg (by linarith [hp_lt i])
            ((le_div_iff₀' (by linarith [hp_lt i])).mp (qtM_bounds (m := 8) (by omega) (hp i) (hp_lt i)).2))
        linarith
      have hRHS_km : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
          (1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) +
          lam * (4 - 2 * (1 - P) - 2 * ((qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 3) - ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i))) := by
        have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
          have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by dsimp only [qhat]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
        have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
        have h3 := mul_le_mul_of_nonneg_left hdQm_ge hlam0
        linarith only [hR1, hQm_eq, h1, h3]
      have hbase_km : (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 3)) ≤
          (1 - 2 * p istar - 2 * yv) * (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) := by
        have hr_le : ((Ip.erase istar).card : ℝ) ≤ 3 := by
          rw [Finset.card_erase_of_mem histar]
          have : 1 ≤ Ip.card := Finset.card_pos.mpr hIp_ne
          exact_mod_cast (by omega : Ip.card - 1 ≤ 3)
        have hF1 := lemma8_F_lower p hp hp_lt Ip istar histar (by linarith [hp_hi istar]) hr_le
        have hmono := lemma8_F_mono_x (hp istar) (hp_hi istar) (by norm_num) (le_of_lt hyv_pos) hyv_hi
          (by norm_num : (1 : ℝ) ≤ 3) (le_of_lt hP_small) hP_le1 (by linarith)
        have h12 : 0 < 1 - 2 * p istar - 2 * yv := by linarith [hp_hi istar, hyv_hi]
        dsimp only [] at hF1; nlinarith only [hmono, hF1, h12]
      have hbt_nn : 0 ≤ qhat kstar / yv := div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
      have hL_lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbase_km hbt_nn) (by rw [mul_assoc] at hlt; exact lt_of_lt_of_le hlt hRHS_km)
      have hB_le' : ∑ i, phiVal (p i) (qtM 8 (p i)) ≤ (67 / 10 : ℝ) * P + (phiVal yv (qtM 8 yv) / yv) * (1 - P) := by
        have h1 := phiVal_d7_B_bound p hp hp_hi Im Ip hdisj hpart kstar hkstar hkstar_max hyv_pos
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        dsimp only [P, yv] at h1 ⊢; rw [hSm] at h1; exact h1
      exact lemma8_d7_km4_comb hlam0 hlam1 hA_le hB_le' (by rw [← hPhi_lin]; exact hPhi_ge')
        (by linarith) (by linarith) hyv_pos hyv_lo hyv_hi hyv_le_1P rfl hphi1_nn hphi1_fn hL_lt
    · have hIp_le : (Ip.card : ℝ) ≤ 3 := by exact_mod_cast (by omega : Ip.card ≤ 3)
      have hrem_ne : (Im.erase kstar).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have : (Im.erase kstar).card = 0 := by rw [he]; simp
        rw [Finset.card_erase_of_mem hkstar] at this; omega
      have hrem_le : ((Im.erase kstar).card : ℝ) ≤ 4 := by
        rw [Finset.card_erase_of_mem hkstar]; exact_mod_cast (by omega : Im.card - 1 ≤ 4)
      have hP_lo_km : 1 - 5 * (161 / 1000 : ℝ) ≤ P := by
        have h1 : ∑ k ∈ Im, p k ≤ 5 * (161 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun k (_ : k ∈ Im) => hp_hi k)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this ⊢; linarith
        dsimp only [P]; linarith
      have hP_hi_km : P ≤ 3 * (161 / 1000 : ℝ) := by
        have h1 : ∑ i ∈ Ip, p i ≤ (Ip.card : ℝ) * (161 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun i (_ : i ∈ Ip) => hp_hi i)
          rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
        dsimp only [P]; nlinarith only [h1, hIp_le]
      have hyv_lo : (1 - P) / 5 ≤ yv := by
        have h1 : 1 - P ≤ 5 * yv := by
          have := Finset.sum_le_sum (fun k hk => hkstar_max k hk)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this; dsimp only [P]; linarith
        linarith
      have hphi0_ge : (3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4) ≤
          ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
        have h1 := sum_phi0_ge_quad p hp hp_lt Ip hIp_ne hIp_le
        have h2 : (3 / 2 : ℝ) * yv ^ 2 ≤ 6 * yv ^ 2 / (4 - 9 * yv) := by
          rw [le_div_iff₀ (by linarith)]; nlinarith only [sq_nonneg yv, hyv_pos]
        have h3 := sum_phi0_ge_quad p hp hp_lt (Im.erase kstar) hrem_ne hrem_le
        have hSrem : ∑ k ∈ Im.erase kstar, p k = 1 - P - yv := by
          have := Finset.add_sum_erase Im p hkstar; dsimp only [P, yv]; linarith
        rw [hSrem] at h3
        have hIm_sp := Finset.add_sum_erase Im (fun k => 6 * (p k) ^ 2 / (4 - 9 * p k)) hkstar
        have h4 : (∑ i ∈ Ip, 6 * (p i) ^ 2 / (4 - 9 * p i)) + (∑ k ∈ Im, 6 * (p k) ^ 2 / (4 - 9 * p k)) ≤
            ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_univ_sum_of_nonneg (fun i => div_nonneg (by positivity) (by linarith [hp_lt i]))
        linarith
      have hdQm_ge : (qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 4 ≤ ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
        have h1 := sum_dQm_ge (d := 7) (by omega) (by omega) p hp hp_hi Im kstar hkstar hrem_ne hrem_le
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        rw [hSm] at h1; exact h1
      have hphi1_fn : (3 : ℝ) / 8 ≤ P → (4 / 7 : ℝ) * (8 * P - 3) ^ 2 / 3 ≤ ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) := by
        intro hP_ge
        have h1 := sum_phi1_d7_ge p hp hp_lt Ip hIp_ne hIp_le hP_ge
        have h2 : ∑ i ∈ Ip, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) ≤
            ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) :=
          Finset.sum_le_univ_sum_of_nonneg (fun i => phiVal_sub_nonneg (by linarith [hp_lt i])
            ((le_div_iff₀' (by linarith [hp_lt i])).mp (qtM_bounds (m := 8) (by omega) (hp i) (hp_lt i)).2))
        linarith
      have hRHS_km : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
          (1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) +
          lam * (4 - 2 * (1 - P) - 2 * ((qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 4) - ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i))) := by
        have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
          have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by dsimp only [qhat]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
        have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
        have h3 := mul_le_mul_of_nonneg_left hdQm_ge hlam0
        linarith only [hR1, hQm_eq, h1, h3]
      have hbase_km : (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 2)) ≤
          (1 - 2 * p istar - 2 * yv) * (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) := by
        have hr_le : ((Ip.erase istar).card : ℝ) ≤ 2 := by
          rw [Finset.card_erase_of_mem histar]
          have : 1 ≤ Ip.card := Finset.card_pos.mpr hIp_ne
          exact_mod_cast (by omega : Ip.card - 1 ≤ 2)
        have hF1 := lemma8_F_lower p hp hp_lt Ip istar histar (by linarith [hp_hi istar]) hr_le
        have hmono := lemma8_F_mono_x (hp istar) (hp_hi istar) (by norm_num) (le_of_lt hyv_pos) hyv_hi
          (by norm_num : (1 : ℝ) ≤ 2) (le_of_lt hP_small) hP_le1 (by linarith)
        have h12 : 0 < 1 - 2 * p istar - 2 * yv := by linarith [hp_hi istar, hyv_hi]
        dsimp only [] at hF1; nlinarith only [hmono, hF1, h12]
      have hbt_nn : 0 ≤ qhat kstar / yv := div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
      have hL_lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbase_km hbt_nn) (by rw [mul_assoc] at hlt; exact lt_of_lt_of_le hlt hRHS_km)
      have hB_le' : ∑ i, phiVal (p i) (qtM 8 (p i)) ≤ (67 / 10 : ℝ) * P + (phiVal yv (qtM 8 yv) / yv) * (1 - P) := by
        have h1 := phiVal_d7_B_bound p hp hp_hi Im Ip hdisj hpart kstar hkstar hkstar_max hyv_pos
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        dsimp only [P, yv] at h1 ⊢; rw [hSm] at h1; exact h1
      exact lemma8_d7_km5_comb hlam0 hlam1 hA_le hB_le' (by rw [← hPhi_lin]; exact hPhi_ge')
        (by linarith) (by linarith) hyv_pos hyv_lo hyv_hi hyv_le_1P rfl hphi1_nn hphi1_fn hL_lt
    · have hIp_le : (Ip.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : Ip.card ≤ 2)
      have hrem_ne : (Im.erase kstar).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have : (Im.erase kstar).card = 0 := by rw [he]; simp
        rw [Finset.card_erase_of_mem hkstar] at this; omega
      have hrem_le : ((Im.erase kstar).card : ℝ) ≤ 5 := by
        rw [Finset.card_erase_of_mem hkstar]; exact_mod_cast (by omega : Im.card - 1 ≤ 5)
      have hP_lo_km : 1 - 6 * (161 / 1000 : ℝ) ≤ P := by
        have h1 : ∑ k ∈ Im, p k ≤ 6 * (161 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun k (_ : k ∈ Im) => hp_hi k)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this ⊢; linarith
        dsimp only [P]; linarith
      have hP_hi_km : P ≤ 2 * (161 / 1000 : ℝ) := by
        have h1 : ∑ i ∈ Ip, p i ≤ (Ip.card : ℝ) * (161 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun i (_ : i ∈ Ip) => hp_hi i)
          rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
        dsimp only [P]; nlinarith only [h1, hIp_le]
      have hyv_lo : (1 - P) / 6 ≤ yv := by
        have h1 : 1 - P ≤ 6 * yv := by
          have := Finset.sum_le_sum (fun k hk => hkstar_max k hk)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this; dsimp only [P]; linarith
        linarith
      have hphi0_ge : (3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5) ≤
          ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
        have h1 := sum_phi0_ge_quad p hp hp_lt Ip hIp_ne hIp_le
        have h2 : (3 / 2 : ℝ) * yv ^ 2 ≤ 6 * yv ^ 2 / (4 - 9 * yv) := by
          rw [le_div_iff₀ (by linarith)]; nlinarith only [sq_nonneg yv, hyv_pos]
        have h3 := sum_phi0_ge_quad p hp hp_lt (Im.erase kstar) hrem_ne hrem_le
        have hSrem : ∑ k ∈ Im.erase kstar, p k = 1 - P - yv := by
          have := Finset.add_sum_erase Im p hkstar; dsimp only [P, yv]; linarith
        rw [hSrem] at h3
        have hIm_sp := Finset.add_sum_erase Im (fun k => 6 * (p k) ^ 2 / (4 - 9 * p k)) hkstar
        have h4 : (∑ i ∈ Ip, 6 * (p i) ^ 2 / (4 - 9 * p i)) + (∑ k ∈ Im, 6 * (p k) ^ 2 / (4 - 9 * p k)) ≤
            ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_univ_sum_of_nonneg (fun i => div_nonneg (by positivity) (by linarith [hp_lt i]))
        linarith
      have hdQm_ge : (qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 5 ≤ ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
        have h1 := sum_dQm_ge (d := 7) (by omega) (by omega) p hp hp_hi Im kstar hkstar hrem_ne hrem_le
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        rw [hSm] at h1; exact h1
      have hphi1_fn : (2 : ℝ) / 8 ≤ P → (4 / 7 : ℝ) * (8 * P - 2) ^ 2 / 2 ≤ ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) := by
        intro hP_ge
        have h1 := sum_phi1_d7_ge p hp hp_lt Ip hIp_ne hIp_le hP_ge
        have h2 : ∑ i ∈ Ip, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) ≤
            ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) :=
          Finset.sum_le_univ_sum_of_nonneg (fun i => phiVal_sub_nonneg (by linarith [hp_lt i])
            ((le_div_iff₀' (by linarith [hp_lt i])).mp (qtM_bounds (m := 8) (by omega) (hp i) (hp_lt i)).2))
        linarith
      have hRHS_km : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
          (1 - lam) * (4 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) +
          lam * (4 - 2 * (1 - P) - 2 * ((qtM 8 yv - yv) + 6 * (1 - P - yv) ^ 2 / 5) - ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i))) := by
        have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 8 (p k) - p k) := by
          have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 8 (p k) - p k) := fun k _ => by dsimp only [qhat]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
        have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
        have h3 := mul_le_mul_of_nonneg_left hdQm_ge hlam0
        linarith only [hR1, hQm_eq, h1, h3]
      have hbase_km : (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 1)) ≤
          (1 - 2 * p istar - 2 * yv) * (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) := by
        have hr_le : ((Ip.erase istar).card : ℝ) ≤ 1 := by
          rw [Finset.card_erase_of_mem histar]
          have : 1 ≤ Ip.card := Finset.card_pos.mpr hIp_ne
          exact_mod_cast (by omega : Ip.card - 1 ≤ 1)
        have hF1 := lemma8_F_lower p hp hp_lt Ip istar histar (by linarith [hp_hi istar]) hr_le
        have hmono := lemma8_F_mono_x (hp istar) (hp_hi istar) (by norm_num) (le_of_lt hyv_pos) hyv_hi
          (by norm_num : (1 : ℝ) ≤ 1) (le_of_lt hP_small) hP_le1 (by linarith)
        have h12 : 0 < 1 - 2 * p istar - 2 * yv := by linarith [hp_hi istar, hyv_hi]
        dsimp only [] at hF1; nlinarith only [hmono, hF1, h12]
      have hbt_nn : 0 ≤ qhat kstar / yv := div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
      have hL_lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbase_km hbt_nn) (by rw [mul_assoc] at hlt; exact lt_of_lt_of_le hlt hRHS_km)
      have hB_le' : ∑ i, phiVal (p i) (qtM 8 (p i)) ≤ (67 / 10 : ℝ) * P + (phiVal yv (qtM 8 yv) / yv) * (1 - P) := by
        have h1 := phiVal_d7_B_bound p hp hp_hi Im Ip hdisj hpart kstar hkstar hkstar_max hyv_pos
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        dsimp only [P, yv] at h1 ⊢; rw [hSm] at h1; exact h1
      exact lemma8_d7_km6_comb hlam0 hlam1 hA_le hB_le' (by rw [← hPhi_lin]; exact hPhi_ge')
        (by linarith) (by linarith) hyv_pos hyv_lo hyv_hi hyv_le_1P rfl hphi1_nn hphi1_fn hL_lt
  intro i j hpi hpj hij
  by_contra hneg; push_neg at hneg
  by_cases hgi : g i < 0
  · have hi_in : i ∈ Im := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi, hgi⟩
    have hothers : ∀ k, k ≠ i → 0 < p k → 0 ≤ g k := by
      intro k hki hpk; by_contra hgk; push_neg at hgk
      have hk_in : k ∈ Im := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpk, hgk⟩
      have h2 : 2 ≤ Im.card := Finset.one_lt_card.mpr ⟨k, hk_in, i, hi_in, hki⟩
      omega
    exact lemma8_d7_km1 p qhat g lam hlam0 hlam1 hp hp_sum hp_hi (fun _ => rfl) hq_ge hPhi_ge'
      (fun h => by rw [← hCm7]; exact hPhi_eq h) hMg i j hij hpi hpj hgi (hothers j hij.symm hpj) hneg hothers
  · push_neg at hgi
    have hgj : g j < 0 := by linarith
    have hj_in : j ∈ Im := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpj, hgj⟩
    have hothers : ∀ k, k ≠ j → 0 < p k → 0 ≤ g k := by
      intro k hkj hpk; by_contra hgk; push_neg at hgk
      have hk_in : k ∈ Im := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpk, hgk⟩
      have h2 : 2 ≤ Im.card := Finset.one_lt_card.mpr ⟨k, hk_in, j, hj_in, hkj⟩
      omega
    exact lemma8_d7_km1 p qhat g lam hlam0 hlam1 hp hp_sum hp_hi (fun _ => rfl) hq_ge hPhi_ge'
      (fun h => by rw [← hCm7]; exact hPhi_eq h) hMg j i hij.symm hpj hpi hgj hgi (by linarith) hothers

/-! ### Final Assembly: `d = 7, 8, 9`, `d ≥ 10`, and Spec Theorem `mean_selection_dge6_n3_upper` -/

private lemma lemma_d7_upper
    (p : Fin 8 → ℝ) (y : Fin 8 → Fin 7 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0) :
    ∃ J : Fin 3 → Fin 8,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (5 / 21 : ℝ) * ∑ i, p i * normSq (y i) := by
  have hV : 0 ≤ ∑ i, p i * normSq (y i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _)))
  by_cases hheavy : 4 / 9 ≤ p 0 ∨ 2 / 9 ≤ p 1
  · obtain ⟨J, hJ⟩ := lemma1_upward_star (d := 7) (by omega) p y hp hp_sum hsort hcenter hheavy
    exact ⟨J, le_trans hJ (by nlinarith)⟩
  · push_neg at hheavy
    rcases hheavy with ⟨hp0_49, hp1_29⟩
    by_cases hp1_ge : 1 / 6 ≤ p 1
    · by_cases hS : 4 / 9 ≤ p 0 + p 1
      · obtain ⟨J, hJ⟩ := lemma2_A2 (d := 7) (by omega) p y hp hp_sum hcenter hp0_49 hp1_ge hp1_29 hS
        exact ⟨J, le_trans hJ (by nlinarith)⟩
      · push_neg at hS
        by_cases hp2_ge : 1 / 6 ≤ p 2
        · obtain ⟨J, hJ⟩ := lemma4_A3 (d := 7) (by omega) p y hp hp_sum hsort hcenter hS hp2_ge
          exact ⟨J, le_trans hJ (by nlinarith)⟩
        · push_neg at hp2_ge
          have hρ := lemma5_Rd_bound_dge6 (d := 7) (by omega) (S := p 0 + p 1)
            (by linarith [hsort 0 1 (by decide)]) hS
          have h521 : (((7 : ℕ) : ℝ) - 2) / (3 * ((7 : ℕ) : ℝ)) = 5 / 21 := by norm_num
          rw [h521] at hρ
          exact lemma5_pin01 (d := 7) (by omega) p y hp hp_sum hsort hcenter hS hp1_ge hp2_ge hρ
    · push_neg at hp1_ge
      by_cases hp0_518 : 5 / 18 ≤ p 0
      · have hρ := Rd_bound_dge6 (d := 7) (by omega) (p0 := p 0) hp0_49
        have h521 : (((7 : ℕ) : ℝ) - 2) / (3 * ((7 : ℕ) : ℝ)) = 5 / 21 := by norm_num
        rw [h521] at hρ
        exact lemma3_uncapped_pin0 (d := 7) (by omega) p y hp hp_sum hsort hcenter hp0_518 hp0_49 hp1_ge hρ
      · push_neg at hp0_518
        by_cases hp0_162 : 162 / 1000 ≤ p 0
        · exact lemma6_d7 p y hp hp_sum hsort hcenter hp0_162 (le_of_lt hp0_518) hp1_ge
        · push_neg at hp0_162
          by_cases hp0_161 : 161 / 1000 ≤ p 0
          · exact lemma6_d7_extra p y hp hp_sum hsort hcenter hp0_161 (le_of_lt hp0_162) hp1_ge
          · push_neg at hp0_161
            exact lemma8_d7 p y hp hp_sum hcenter (fun i => le_trans (hsort 0 i (Fin.zero_le i)) (le_of_lt hp0_161))

private lemma lemma_d8_upper
    (p : Fin 9 → ℝ) (y : Fin 9 → Fin 8 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0) :
    ∃ J : Fin 3 → Fin 9,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (1 / 4 : ℝ) * ∑ i, p i * normSq (y i) := by
  have hV : 0 ≤ ∑ i, p i * normSq (y i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _)))
  by_cases hheavy : 4 / 9 ≤ p 0 ∨ 2 / 9 ≤ p 1
  · obtain ⟨J, hJ⟩ := lemma1_upward_star (d := 8) (by omega) p y hp hp_sum hsort hcenter hheavy
    exact ⟨J, le_trans hJ (by nlinarith)⟩
  · push_neg at hheavy
    rcases hheavy with ⟨hp0_49, hp1_29⟩
    by_cases hp1_ge : 1 / 6 ≤ p 1
    · by_cases hS : 4 / 9 ≤ p 0 + p 1
      · obtain ⟨J, hJ⟩ := lemma2_A2 (d := 8) (by omega) p y hp hp_sum hcenter hp0_49 hp1_ge hp1_29 hS
        exact ⟨J, le_trans hJ (by nlinarith)⟩
      · push_neg at hS
        by_cases hp2_ge : 1 / 6 ≤ p 2
        · obtain ⟨J, hJ⟩ := lemma4_A3 (d := 8) (by omega) p y hp hp_sum hsort hcenter hS hp2_ge
          exact ⟨J, le_trans hJ (by nlinarith)⟩
        · push_neg at hp2_ge
          have hρ := lemma5_Rd_bound_dge6 (d := 8) (by omega) (S := p 0 + p 1)
            (by linarith [hsort 0 1 (by decide)]) hS
          have h14 : (((8 : ℕ) : ℝ) - 2) / (3 * ((8 : ℕ) : ℝ)) = 1 / 4 := by norm_num
          rw [h14] at hρ
          exact lemma5_pin01 (d := 8) (by omega) p y hp hp_sum hsort hcenter hS hp1_ge hp2_ge hρ
    · push_neg at hp1_ge
      by_cases hp0_518 : 5 / 18 ≤ p 0
      · have hρ := Rd_bound_dge6 (d := 8) (by omega) (p0 := p 0) hp0_49
        have h14 : (((8 : ℕ) : ℝ) - 2) / (3 * ((8 : ℕ) : ℝ)) = 1 / 4 := by norm_num
        rw [h14] at hρ
        exact lemma3_uncapped_pin0 (d := 8) (by omega) p y hp hp_sum hsort hcenter hp0_518 hp0_49 hp1_ge hρ
      · push_neg at hp0_518
        by_cases hp0_158 : 158 / 1000 ≤ p 0
        · exact lemma6_d8 p y hp hp_sum hsort hcenter hp0_158 (le_of_lt hp0_518) hp1_ge
        · push_neg at hp0_158
          exact lemma8_d8 p y hp hp_sum hcenter (fun i => le_trans (hsort 0 i (Fin.zero_le i)) (le_of_lt hp0_158))

private lemma lemma_d9_upper
    (p : Fin 10 → ℝ) (y : Fin 10 → Fin 9 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0) :
    ∃ J : Fin 3 → Fin 10,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (7 / 27 : ℝ) * ∑ i, p i * normSq (y i) := by
  have hV : 0 ≤ ∑ i, p i * normSq (y i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _)))
  by_cases hheavy : 4 / 9 ≤ p 0 ∨ 2 / 9 ≤ p 1
  · obtain ⟨J, hJ⟩ := lemma1_upward_star (d := 9) (by omega) p y hp hp_sum hsort hcenter hheavy
    exact ⟨J, le_trans hJ (by nlinarith)⟩
  · push_neg at hheavy
    rcases hheavy with ⟨hp0_49, hp1_29⟩
    by_cases hp1_ge : 1 / 6 ≤ p 1
    · by_cases hS : 4 / 9 ≤ p 0 + p 1
      · obtain ⟨J, hJ⟩ := lemma2_A2 (d := 9) (by omega) p y hp hp_sum hcenter hp0_49 hp1_ge hp1_29 hS
        exact ⟨J, le_trans hJ (by nlinarith)⟩
      · push_neg at hS
        by_cases hp2_ge : 1 / 6 ≤ p 2
        · obtain ⟨J, hJ⟩ := lemma4_A3 (d := 9) (by omega) p y hp hp_sum hsort hcenter hS hp2_ge
          exact ⟨J, le_trans hJ (by nlinarith)⟩
        · push_neg at hp2_ge
          have hρ := lemma5_Rd_bound_dge6 (d := 9) (by omega) (S := p 0 + p 1)
            (by linarith [hsort 0 1 (by decide)]) hS
          have h727 : (((9 : ℕ) : ℝ) - 2) / (3 * ((9 : ℕ) : ℝ)) = 7 / 27 := by norm_num
          rw [h727] at hρ
          exact lemma5_pin01 (d := 9) (by omega) p y hp hp_sum hsort hcenter hS hp1_ge hp2_ge hρ
    · push_neg at hp1_ge
      by_cases hp0_518 : 5 / 18 ≤ p 0
      · have hρ := Rd_bound_dge6 (d := 9) (by omega) (p0 := p 0) hp0_49
        have h727 : (((9 : ℕ) : ℝ) - 2) / (3 * ((9 : ℕ) : ℝ)) = 7 / 27 := by norm_num
        rw [h727] at hρ
        exact lemma3_uncapped_pin0 (d := 9) (by omega) p y hp hp_sum hsort hcenter hp0_518 hp0_49 hp1_ge hρ
      · push_neg at hp0_518
        by_cases hp0_156 : 156 / 1000 ≤ p 0
        · exact lemma6_d9 p y hp hp_sum hsort hcenter hp0_156 (le_of_lt hp0_518) hp1_ge
        · push_neg at hp0_156
          exact lemma8_d9 p y hp hp_sum hcenter (fun i => le_trans (hsort 0 i (Fin.zero_le i)) (le_of_lt hp0_156))

private lemma lemma_dge10_upper {d : ℕ} (hd : 10 ≤ d)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤
        (((d : ℝ) - 2) / (3 * (d : ℝ))) * ∑ i, p i * normSq (y i) := by
  have hV : 0 ≤ ∑ i, p i * normSq (y i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _)))
  have hd_r : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h15_le : (1 / 5 : ℝ) ≤ ((d : ℝ) - 2) / (3 * (d : ℝ)) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  by_cases hp0_49 : 4 / 9 ≤ p ⟨0, by omega⟩
  · obtain ⟨J, hJ⟩ := lemma1_upward_star (by omega) p y hp hp_sum hsort hcenter (Or.inl hp0_49)
    exact ⟨J, le_trans hJ (mul_le_mul_of_nonneg_right h15_le hV)⟩
  · push_neg at hp0_49
    by_cases hd17 : 17 ≤ d
    · by_cases hp0_hi : p ⟨0, by omega⟩ ≤ 2 / 15
      · exact lemma8_dge17 hd17 p y hp hp_sum hcenter (fun i => le_trans (hsort ⟨0, by omega⟩ i (Fin.zero_le i)) hp0_hi)
      · push_neg at hp0_hi
        have hd17_r : (17 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd17
        have hcond : 1 ≤ ((d : ℝ) - 5) * p 0 ^ 2 + 6 * p 0 := by
          have hp0_gt : (2 / 15 : ℝ) < p 0 := hp0_hi
          have hsq : (2 / 15 : ℝ) ^ 2 ≤ p 0 ^ 2 := by nlinarith only [hp0_gt]
          nlinarith only [hd17_r, hp0_gt, hsq]
        exact lemma9_iid_tail hd p y hp hp_sum hcenter hp0_49 (Or.inr hcond)
    · by_cases hd12 : 12 ≤ d
      · by_cases hp0_hi : p ⟨0, by omega⟩ ≤ 1 / 7
        · exact lemma8_d12_16 hd12 (by omega) p y hp hp_sum hcenter (fun i => le_trans (hsort ⟨0, by omega⟩ i (Fin.zero_le i)) hp0_hi)
        · push_neg at hp0_hi
          have hd12_r : (12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd12
          have hcond : 1 ≤ ((d : ℝ) - 5) * p 0 ^ 2 + 6 * p 0 := by
            have hp0_gt : (1 / 7 : ℝ) < p 0 := hp0_hi
            have hsq : (1 / 7 : ℝ) ^ 2 ≤ p 0 ^ 2 := by nlinarith only [hp0_gt]
            nlinarith only [hd12_r, hp0_gt, hsq]
          exact lemma9_iid_tail hd p y hp hp_sum hcenter hp0_49 (Or.inr hcond)
      · by_cases hp0_hi : p ⟨0, by omega⟩ ≤ 151 / 1000
        · exact lemma8_d10_11 hd (by omega) p y hp hp_sum hcenter (fun i => le_trans (hsort ⟨0, by omega⟩ i (Fin.zero_le i)) hp0_hi)
        · push_neg at hp0_hi
          have hcond : 1 ≤ ((d : ℝ) - 5) * p 0 ^ 2 + 6 * p 0 := by
            have hp0_gt : (151 / 1000 : ℝ) < p 0 := hp0_hi
            have hsq : (151 / 1000 : ℝ) ^ 2 ≤ p 0 ^ 2 := by nlinarith only [hp0_gt]
            nlinarith only [hd_r, hp0_gt, hsq]
          exact lemma9_iid_tail hd p y hp hp_sum hcenter hp0_49 (Or.inr hcond)

theorem mean_selection_dge6_n3_upper {d N : ℕ} (hd : 6 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → Fin d → ℝ) :
    ∃ I : Fin 3 → Fin N,
      sqLoss x (tupleMean x I) ≤
        ((4 * (d : ℝ) - 2) / (3 * (d : ℝ))) * sqLoss x (meanVec x) := by
  have hd_r : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hratio : 1 + ((d : ℝ) - 2) / (3 * (d : ℝ)) = (4 * (d : ℝ) - 2) / (3 * (d : ℝ)) := by
    field_simp [show (d : ℝ) ≠ 0 by linarith]; ring
  rw [← hratio]
  refine upper_of_sorted_simplex hN (div_nonneg (by linarith) (by linarith) : (0 : ℝ) ≤ ((d : ℝ) - 2) / (3 * (d : ℝ))) x ?_
  intro p y hp hp_sum hsort hcenter
  by_cases hd10 : 10 ≤ d
  · exact lemma_dge10_upper hd10 p y hp hp_sum hsort hcenter
  · have hcases : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have h29 : (((6 : ℕ) : ℝ) - 2) / (3 * ((6 : ℕ) : ℝ)) = 2 / 9 := by norm_num
      rw [h29]; exact lemma_d6_upper p y hp hp_sum hsort hcenter
    · have h521 : (((7 : ℕ) : ℝ) - 2) / (3 * ((7 : ℕ) : ℝ)) = 5 / 21 := by norm_num
      rw [h521]; exact lemma_d7_upper p y hp hp_sum hsort hcenter
    · have h14 : (((8 : ℕ) : ℝ) - 2) / (3 * ((8 : ℕ) : ℝ)) = 1 / 4 := by norm_num
      rw [h14]; exact lemma_d8_upper p y hp hp_sum hsort hcenter
    · have h727 : (((9 : ℕ) : ℝ) - 2) / (3 * ((9 : ℕ) : ℝ)) = 7 / 27 := by norm_num
      rw [h727]; exact lemma_d9_upper p y hp hp_sum hsort hcenter



end MathStudio.PS1D_ColumnN3_Exact
