import MathStudio.Solutions.PS1D_Part5a

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

set_option maxHeartbeats 1600000 in
/-- Tier 4a of Lemma 8: `d = 9`, `p_i ≤ 156 / 1000`. -/
lemma lemma8_d9
    (p : Fin 10 → ℝ) (y : Fin 10 → Fin 9 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp_hi : ∀ i, p i ≤ 156 / 1000) :
    ∃ J : Fin 3 → Fin 10,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤
        (7 / 27 : ℝ) * ∑ i, p i * normSq (y i) := by
  have hp_lt : ∀ i, p i < 1 / 6 := fun i => by linarith [hp_hi i]
  obtain ⟨lam, hlam0, hlam1, hPhi_ge, hPhi_eq⟩ := lemma8_choose_lambda (d := 9) (by omega) p hp hp_sum hp_lt
  have hCm9 : (((9 + 1 : ℕ) : ℝ) / (((9 + 1 : ℕ) : ℝ) - 6)) = (5 / 2 : ℝ) := by norm_num
  have hPhi_ge' : (5 / 2 : ℝ) ≤ ∑ i, phiVal (p i) ((1 - lam) * p i + lam * qtM 10 (p i)) := by
    rw [← hCm9]; exact hPhi_ge
  let qhat : Fin 10 → ℝ := fun i => (1 - lam) * p i + lam * qtM 10 (p i)
  have hq_ge : ∀ i, p i ≤ qhat i := fun i => by
    dsimp only [qhat]; have := (qtM_bounds (m := 10) (by omega) (hp i) (hp_lt i)).1; nlinarith only [hlam0, hlam1, this]
  have hq_cap : ∀ i, (1 - 6 * p i) * qhat i ≤ p i := fun i => by
    dsimp only [qhat]
    have h1 := (qtM_bounds (m := 10) (by omega) (hp i) (hp_lt i)).2
    have h16 : 0 < 1 - 6 * p i := by linarith [hp_lt i]
    have h2 : (1 - 6 * p i) * qtM 10 (p i) ≤ p i := (le_div_iff₀' h16).mp h1
    have h3 : (1 - 6 * p i) * p i ≤ p i := by nlinarith only [hp i]
    nlinarith only [hlam0, hlam1, h2, h3]
  have hq_zero : ∀ i, p i = 0 → qhat i = 0 := fun i hi => by
    dsimp only [qhat]; rw [hi]; rw [qtM_eq_lo (by norm_num)]; norm_num
  obtain ⟨g, _, hMg⟩ := lemma8_spd_solve p qhat hp hp_lt hq_zero
  have h727 : (((9 : ℕ) : ℝ) - 2) / (3 * ((9 : ℕ) : ℝ)) = 7 / 27 := by norm_num
  rw [← h727]
  refine lemma8_from_g_pair_nonneg (d := 9) (by omega) p y qhat g hp hp_sum hcenter hp_lt hq_cap hPhi_ge hMg ?_
  have hg_nn : ∀ i, 0 < p i → 0 ≤ g i := by
    by_contra hneg; push_neg at hneg
    let Im := Finset.univ.filter (fun i => 0 < p i ∧ g i < 0)
    let Ip := Finset.univ.filter (fun i => 0 < p i ∧ 0 ≤ g i)
    have hIm_ne : Im.Nonempty := by
      rcases hneg with ⟨i0, hi0p, hi0g⟩; exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0p, hi0g⟩⟩
    obtain ⟨kstar, hkstar, hkstar_max⟩ := Finset.exists_max_image Im p hIm_ne
    obtain ⟨istar, histar, hlt⟩ := lemma8_eq1_eq2 p qhat g hp hp_lt hq_ge hMg Im Ip rfl rfl kstar hkstar hkstar_max
    have hdisj : Disjoint Ip Im := by
      rw [Finset.disjoint_left]; intro i h1 h2; linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
    have hpart : ∀ i : Fin 10, 0 < p i → i ∈ Ip ∨ i ∈ Im := fun i hpos => by
      by_cases hgi : 0 ≤ g i
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, hgi⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, lt_of_not_ge hgi⟩
    have hpart_p : (∑ i ∈ Ip, p i) + (∑ k ∈ Im, p k) = 1 := by
      rw [← Finset.sum_union hdisj, ← hp_sum]
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hnot => ?_)
      by_contra hne; rcases hpart i (lt_of_le_of_ne (hp i) (Ne.symm hne)) with h1 | h2
      · exact hnot (Finset.mem_union_left _ h1)
      · exact hnot (Finset.mem_union_right _ h2)
    let P := ∑ i ∈ Ip, p i
    let yv := p kstar
    have hyv_pos : 0 < yv := (Finset.mem_filter.mp hkstar).2.1
    have hyv_hi : yv ≤ 156 / 1000 := hp_hi kstar
    have hyv_le_1P : yv ≤ 1 - P := by
      have := Finset.single_le_sum (fun k _ => hp k) hkstar; dsimp only [P, yv]; linarith
    have hP_le1 : P ≤ 1 := by have : 0 ≤ ∑ k ∈ Im, p k := Finset.sum_nonneg (fun k _ => hp k); dsimp only [P]; linarith
    by_cases hP_small : P ≤ 156 / 1000
    · exact lemma8_small_P (d := 9) (by omega) p qhat lam hlam0 hlam1 hp hp_sum (fun i => by linarith [hp_hi i])
        (fun _ => rfl) Im Ip hdisj hpart_p (by linarith) kstar hkstar hyv_pos istar histar hlt
    push_neg at hP_small
    have hA_le : ∑ i, phiVal (p i) (p i) ≤ 7 / 5 := by
      have h1 := phiVal_self_sum_le p hp hp_sum (τ := 156 / 1000) (by norm_num) hp_hi; linarith
    have hB_le : ∑ i, phiVal (p i) (qtM 10 (p i)) ≤ 39 / 10 := by
      have hpt : ∀ i, phiVal (p i) (qtM 10 (p i)) ≤ (39 / 10 : ℝ) * p i := by
        intro i
        have hsl := phiVal_qtM_le_slope (m := 10) (by omega) (by omega) (hp i) (hp_hi i) (by norm_num) (by norm_num)
        have hval : phiVal (156 / 1000 : ℝ) (qtM 10 (156 / 1000)) / (156 / 1000) ≤ 39 / 10 := by
          rw [qtM_eq_hi (m := 10) (by omega) (by omega) (by norm_num) (by norm_num)]
          unfold phiVal qMinM; norm_num
        exact le_trans hsl (mul_le_mul_of_nonneg_right hval (hp i))
      calc ∑ i, phiVal (p i) (qtM 10 (p i)) ≤ ∑ i, (39 / 10 : ℝ) * p i := Finset.sum_le_sum (fun i _ => hpt i)
        _ = 39 / 10 := by rw [← Finset.mul_sum, hp_sum, mul_one]
    have hPhi_lin : ∑ i, phiVal (p i) (qhat i) =
        (1 - lam) * (∑ i, phiVal (p i) (p i)) + lam * (∑ i, phiVal (p i) (qtM 10 (p i))) := by
      have hpt : ∀ i, phiVal (p i) (qhat i) = (1 - lam) * phiVal (p i) (p i) + lam * phiVal (p i) (qtM 10 (p i)) := by
        intro i; dsimp only [qhat]; unfold phiVal
        have h49 : 4 - 9 * p i ≠ 0 := by linarith [hp_lt i]
        have h49r : 4 - p i * 9 ≠ 0 := by linarith [hp_lt i]
        field_simp [h49, h49r]; ring
      rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hlam_pos : 0 < lam := by
      by_contra h; have h0 : lam = 0 := le_antisymm (not_lt.mp h) hlam0
      have hge : (5 / 2 : ℝ) ≤ (1 - lam) * (∑ i, phiVal (p i) (p i)) + lam * (∑ i, phiVal (p i) (qtM 10 (p i))) := by
        rw [← hPhi_lin]; exact hPhi_ge'
      rw [h0] at hge; linarith
    have hR1 := lemma8_R1_identity (d := 9) (by omega) p qhat lam (5 / 2) hp hp_lt (fun _ => rfl)
      (by rw [← hCm9]; exact hPhi_eq hlam_pos) Im Ip hdisj hpart
    have hphi1_nn : 0 ≤ ∑ i, (phiVal (p i) (qtM 10 (p i)) - qtM 10 (p i)) :=
      Finset.sum_nonneg (fun i _ => phiVal_sub_nonneg (by linarith [hp_lt i])
        ((le_div_iff₀' (by linarith [hp_lt i])).mp (qtM_bounds (m := 10) (by omega) (hp i) (hp_lt i)).2))
    have hcard_sum : Ip.card + Im.card ≤ 10 := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact le_trans (Finset.card_le_univ _) (by simp)
    have hIp_ne : Ip.Nonempty := ⟨istar, histar⟩
    by_cases hkm1 : Im.card = 1
    · have hIm_eq : Im = {kstar} := Finset.card_eq_one.mp hkm1 |>.elim fun z hz => by
        have : kstar = z := Finset.mem_singleton.mp (hz ▸ hkstar); rw [hz, this]
      have hP_eq : P = 1 - yv := by
        have h1 : ∑ k ∈ Im, p k = yv := by rw [hIm_eq, Finset.sum_singleton]
        dsimp only [P]; linarith
      have hIp_card_le : (Ip.card : ℝ) ≤ 9 := by exact_mod_cast (by omega : Ip.card ≤ 9)
      have hphi0_ge : (3 / 2 : ℝ) * (1 - yv) ^ 2 / 9 + (3 / 2 : ℝ) * yv ^ 2 ≤ ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
        have h1 := sum_phi0_ge_quad p hp hp_lt Ip hIp_ne hIp_card_le
        have h2 : (3 / 2 : ℝ) * yv ^ 2 ≤ 6 * yv ^ 2 / (4 - 9 * yv) := by
          rw [le_div_iff₀ (by linarith)]; nlinarith only [sq_nonneg yv, hyv_pos]
        have h3 : 6 * (p kstar) ^ 2 / (4 - 9 * p kstar) ≤ ∑ k ∈ Im, 6 * (p k) ^ 2 / (4 - 9 * p k) :=
          Finset.single_le_sum (f := fun k => 6 * (p k) ^ 2 / (4 - 9 * p k)) (fun k _ => div_nonneg (by positivity) (by linarith [hp_lt k])) hkstar
        have h4 : (∑ i ∈ Ip, 6 * (p i) ^ 2 / (4 - 9 * p i)) + (∑ k ∈ Im, 6 * (p k) ^ 2 / (4 - 9 * p k)) ≤
            ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_univ_sum_of_nonneg (fun i => div_nonneg (by positivity) (by linarith [hp_lt i]))
        dsimp only [P] at hP_eq; rw [hP_eq] at h1; linarith
      have hQm_eq : ∑ k ∈ Im, qhat k = yv + lam * (qtM 10 yv - yv) := by
        rw [hIm_eq, Finset.sum_singleton]; dsimp only [qhat, yv]; ring
      have hRHS_km1 : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
          (1 - lam) * (5 / 2 - 2 * yv - (3 / 2 : ℝ) * (1 - yv) ^ 2 / 9 - (3 / 2 : ℝ) * yv ^ 2) +
          lam * (5 / 2 - 2 * yv - 2 * (qtM 10 yv - yv)) := by
        have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
        have h2 := mul_nonneg hlam0 hphi1_nn
        linarith only [hR1, hQm_eq, h1, h2]
      have hbase_km1 : (1 - 2 * (156 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (1 - yv - 156 / 1000) / (1 - 2 * (156 / 1000) - 2 * (1 - yv - 156 / 1000) / 8)) ≤
          (1 - 2 * p istar - 2 * yv) * (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) := by
        have hr_le : ((Ip.erase istar).card : ℝ) ≤ 8 := by
          rw [Finset.card_erase_of_mem histar]
          have : 1 ≤ Ip.card := Finset.card_pos.mpr hIp_ne
          exact_mod_cast (by omega : Ip.card - 1 ≤ 8)
        have hF1 := lemma8_F_lower p hp hp_lt Ip istar histar (by linarith [hp_hi istar]) hr_le
        have hmono := lemma8_F_mono_x (hp istar) (hp_hi istar) (by norm_num) (le_of_lt hyv_pos) hyv_hi
          (by norm_num : (1 : ℝ) ≤ 8) (le_of_lt hP_small) hP_le1 (by linarith)
        have h12 : 0 < 1 - 2 * p istar - 2 * yv := by linarith [hp_hi istar, hyv_hi]
        dsimp only [] at hF1; rw [← hP_eq]; nlinarith only [hmono, hF1, h12]
      by_cases hyv_cut : yv ≤ 1 / 10
      ·
        have hDbt_pos : 0 < 1 - 6 * yv := by linarith
        have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
        have hqt_eq : qtM 10 yv = yv / (1 - 6 * yv) := qtM_eq_lo (by norm_num; linarith)
        have hbt_eq : qtM 10 yv / yv = 1 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_bt (ne_of_gt hyv_pos)
        have hqsub_eq : qtM 10 yv - yv = 6 * yv ^ 2 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_sub hDbt_ne
        have hDF_pos : (0 : ℝ) < 1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8 := by linarith
        have hDF_ne : (1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) ≠ 0 := ne_of_gt hDF_pos
        let L0 : ℝ := (1 - 2 * (156 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (1 - yv - 156 / 1000) / (1 - 2 * (156 / 1000) - 2 * (1 - yv - 156 / 1000) / 8))
        let f1_0 : ℝ := L0 - (5 / 2 - 2 * yv - (3 / 2 : ℝ) * (1 - yv) ^ 2 / 9 - (3 / 2 : ℝ) * yv ^ 2)
        let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (5 / 2 - 2 * yv - 2 * (6 * yv ^ 2 / (1 - 6 * yv)))
        have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
          have hL0_nn : 0 ≤ L0 := mul_nonneg (by linarith) (by linarith [div_nonneg (by linarith : 0 ≤ 2 * (1 - yv - 156 / 1000)) (le_of_lt hDF_pos)])
          have hbt_eq' : qhat kstar / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
            rw [← hbt_eq]; have hpk_ne : p kstar ≠ 0 := ne_of_gt hyv_pos; dsimp only [qhat, yv]; exact lemma8_qhat_div hpk_ne
          have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
            rw [← hbt_eq']; exact div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
          have hL := mul_le_mul_of_nonneg_left hbase_km1 hbt_nn
          rw [← hbt_eq'] at hL
          have hrew : (1 - lam) * f1_0 + lam * f1_1 =
              ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
              ((1 - lam) * (5 / 2 - 2 * yv - (3 / 2 : ℝ) * (1 - yv) ^ 2 / 9 - (3 / 2 : ℝ) * yv ^ 2) +
               lam * (5 / 2 - 2 * yv - 2 * (6 * yv ^ 2 / (1 - 6 * yv)))) := by dsimp only [f1_0, f1_1]; ring
          rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
          dsimp only [L0, yv] at hrew; dsimp only [yv] at hL; rw [← mul_assoc] at hL; linarith only [hlt, hRHS_km1, hL, hrew]
        have hL0_m : L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) =
            (1 - 2 * (156 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) + 2 * (1 - yv - 156 / 1000)) :=
          lemma8_L0_mul hDF_ne
        have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
        have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
        have hf11 : 0 < f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d9_km1_lo_f11 (y := yv) (by linarith) (by linarith)
          have hid : f1_1 * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) * (1 - 6 * yv)) = (31*yv^2/4 + 39*yv/20 + 14851/50000 : ℝ) := by
            calc f1_1 * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) * (1 - 6 * yv))
                = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8)) -
                  ((5 / 2 - 2 * yv) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                    (1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) := by dsimp only [f1_1]; ring
              _ = (31*yv^2/4 + 39*yv/20 + 14851/50000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hcomb : 0 < (39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d9_km1_lo_comb (y := yv) (by linarith) (by linarith)
          have hid : ((39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1) *
              ((1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) * (1 - 6 * yv)) = (-7*yv^4/2 - 14623*yv^3/375 + 448717*yv^2/7500 - 396986*yv/46875 + 17077/20000 : ℝ) := by
            calc ((39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1) *
                  ((1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) * (1 - 6 * yv))
                = ((39 / 10 - 5 / 2) * (1 - 6 * yv) + (5 / 2 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                    (L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8)) -
                  ((39 / 10 - 5 / 2) * (5 / 2 - 2 * yv - (3 / 2 : ℝ) * (1 - yv) ^ 2 / 9 - (3 / 2 : ℝ) * yv ^ 2) * (1 - 6 * yv) +
                   (5 / 2 - 7 / 5) * ((5 / 2 - 2 * yv) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                    (1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) := by dsimp only [f1_0, f1_1]; ring
              _ = (-7*yv^4/2 - 14623*yv^3/375 + 448717*yv^2/7500 - 396986*yv/46875 + 17077/20000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) (by rw [← hPhi_lin]; exact hPhi_ge') hf11 hcomb
        linarith only [hpos, hmain]
      · push_neg at hyv_cut
        have h1y_pos : 0 < 1 - yv := by linarith
        have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
        have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
        have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
        have hqt_eq : qtM 10 yv = qMinM 10 yv := qtM_eq_hi (m := 10) (by omega) (by omega) (by norm_num; linarith) (by linarith)
        have hbt_eq : qtM 10 yv / yv = qMinM 10 yv / yv := by rw [hqt_eq]
        have hqsub_eq : qtM 10 yv - yv = qMinM 10 yv - yv := by rw [hqt_eq]
        have hDF_pos : (0 : ℝ) < 1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8 := by linarith
        have hDF_ne : (1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) ≠ 0 := ne_of_gt hDF_pos
        let L0 : ℝ := (1 - 2 * (156 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (1 - yv - 156 / 1000) / (1 - 2 * (156 / 1000) - 2 * (1 - yv - 156 / 1000) / 8))
        let f1_0 : ℝ := L0 - (5 / 2 - 2 * yv - (3 / 2 : ℝ) * (1 - yv) ^ 2 / 9 - (3 / 2 : ℝ) * yv ^ 2)
        let f1_1 : ℝ := (qMinM 10 yv / yv) * L0 - (5 / 2 - 2 * yv - 2 * (qMinM 10 yv - yv))
        have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
          have hL0_nn : 0 ≤ L0 := mul_nonneg (by linarith) (by linarith [div_nonneg (by linarith : 0 ≤ 2 * (1 - yv - 156 / 1000)) (le_of_lt hDF_pos)])
          have hbt_eq' : qhat kstar / yv = (1 - lam) + lam * (qMinM 10 yv / yv) := by
            rw [← hbt_eq]; have hpk_ne : p kstar ≠ 0 := ne_of_gt hyv_pos; dsimp only [qhat, yv]; exact lemma8_qhat_div hpk_ne
          have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 10 yv / yv) := by
            rw [← hbt_eq']; exact div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
          have hL := mul_le_mul_of_nonneg_left hbase_km1 hbt_nn
          rw [← hbt_eq'] at hL
          have hrew : (1 - lam) * f1_0 + lam * f1_1 =
              ((1 - lam) + lam * (qMinM 10 yv / yv)) * L0 -
              ((1 - lam) * (5 / 2 - 2 * yv - (3 / 2 : ℝ) * (1 - yv) ^ 2 / 9 - (3 / 2 : ℝ) * yv ^ 2) +
               lam * (5 / 2 - 2 * yv - 2 * (qMinM 10 yv - yv))) := by dsimp only [f1_0, f1_1]; ring
          rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
          dsimp only [L0, yv] at hrew; dsimp only [yv] at hL; rw [← mul_assoc] at hL; linarith only [hlt, hRHS_km1, hL, hrew]
        have hL0_m : L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) =
            (1 - 2 * (156 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) + 2 * (1 - yv - 156 / 1000)) :=
          lemma8_L0_mul hDF_ne
        have hbt_m : (qMinM 10 yv / yv) * ((1 - yv) * yv) = (((10 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((10 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((10 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
        push_cast at hbt_m
        have hqs_m : (qMinM 10 yv - yv) * ((1 - yv) * yv) = (((((10 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((10 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((10 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
          have hqm := lemma8_qMinM_mul (m := 10) h1y_ne
          calc (qMinM 10 yv - yv) * ((1 - yv) * yv) = (qMinM 10 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
            _ = _ := by rw [hqm]
        push_cast at hqs_m
        have hf11 : 0 < f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d9_km1_hi_f11 (y := yv) (by linarith) (by linarith)
          have hid : f1_1 * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) * ((1 - yv) * yv)) = (-75*yv^4 + 123*yv^3 - 142307*yv^2/2000 + 1468937*yv/100000 - 18619/25000 : ℝ) := by
            calc f1_1 * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) * ((1 - yv) * yv))
                = ((qMinM 10 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8)) -
                  ((5 / 2 - 2 * yv) * ((1 - yv) * yv) - 2 * ((qMinM 10 yv - yv) * ((1 - yv) * yv))) *
                    (1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) := by dsimp only [f1_1]; ring
              _ = (-75*yv^4 + 123*yv^3 - 142307*yv^2/2000 + 1468937*yv/100000 - 18619/25000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hcomb : 0 < (39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d9_km1_hi_comb (y := yv) (by linarith) (by linarith)
          have hid : ((39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1) *
              ((1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) * ((1 - yv) * yv)) = (-7*yv^5/12 - 88513*yv^4/1000 + 373369*yv^3/2500 - 129370867*yv^2/1500000 + 3337087*yv/200000 - 204809/250000 : ℝ) := by
            calc ((39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1) *
                  ((1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) * ((1 - yv) * yv))
                = ((39 / 10 - 5 / 2) * ((1 - yv) * yv) + (5 / 2 - 7 / 5) * ((qMinM 10 yv / yv) * ((1 - yv) * yv))) *
                    (L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8)) -
                  ((39 / 10 - 5 / 2) * (5 / 2 - 2 * yv - (3 / 2 : ℝ) * (1 - yv) ^ 2 / 9 - (3 / 2 : ℝ) * yv ^ 2) * ((1 - yv) * yv) +
                   (5 / 2 - 7 / 5) * ((5 / 2 - 2 * yv) * ((1 - yv) * yv) - 2 * ((qMinM 10 yv - yv) * ((1 - yv) * yv)))) *
                    (1 - 2 * (156 / 1000 : ℝ) - 2 * (1 - yv - 156 / 1000) / 8) := by dsimp only [f1_0, f1_1]; ring
              _ = (-7*yv^5/12 - 88513*yv^4/1000 + 373369*yv^3/2500 - 129370867*yv^2/1500000 + 3337087*yv/200000 - 204809/250000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) (by rw [← hPhi_lin]; exact hPhi_ge') hf11 hcomb
        linarith only [hpos, hmain]
    · have hIm_ge2 : 2 ≤ Im.card := by have := Finset.card_pos.mpr hIm_ne; omega
      have hIp_card_le : (Ip.card : ℝ) ≤ 8 := by exact_mod_cast (by omega : Ip.card ≤ 8)
      have hIm_card_le : (Im.card : ℝ) ≤ 9 := by have := Finset.card_pos.mpr hIp_ne; exact_mod_cast (by omega : Im.card ≤ 9)
      have hrem_ne : (Im.erase kstar).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have : (Im.erase kstar).card = 0 := by rw [he]; simp
        rw [Finset.card_erase_of_mem hkstar] at this; omega
      have hrem_le : ((Im.erase kstar).card : ℝ) ≤ 8 := by
        rw [Finset.card_erase_of_mem hkstar]; have := Finset.card_pos.mpr hIp_ne; exact_mod_cast (by omega : Im.card - 1 ≤ 8)
      have hyv_lo : (1 - P) / 9 ≤ yv := by
        have h1 : 1 - P ≤ (Im.card : ℝ) * yv := by
          have hsum_le : ∑ k ∈ Im, p k ≤ ∑ _k ∈ Im, yv := Finset.sum_le_sum (fun k hk => hkstar_max k hk)
          rw [Finset.sum_const, nsmul_eq_mul] at hsum_le; dsimp only [P]; linarith
        nlinarith only [h1, hIm_card_le, hyv_pos]
      have hphi0_ge : (3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8) ≤
          ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
        have h1 := sum_phi0_ge_quad p hp hp_lt Ip hIp_ne hIp_card_le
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
      have hdQm_ge : (qtM 10 yv - yv) + 6 * (1 - P - yv) ^ 2 / 8 ≤ ∑ k ∈ Im, (qtM 10 (p k) - p k) := by
        have h1 := sum_dQm_ge (d := 9) (by omega) (by omega) p hp (fun i => by linarith [hp_hi i]) Im kstar hkstar hrem_ne hrem_le
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        rw [hSm] at h1; exact h1
      have hRHS_km2 : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
          (1 - lam) * (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8))) +
          lam * (5 / 2 - 2 * (1 - P) - 2 * ((qtM 10 yv - yv) + 6 * (1 - P - yv) ^ 2 / 8)) := by
        have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 10 (p k) - p k) := by
          have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 10 (p k) - p k) := fun k _ => by dsimp only [qhat]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
        have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
        have h2 := mul_nonneg hlam0 hphi1_nn
        have h3 := mul_le_mul_of_nonneg_left hdQm_ge hlam0
        linarith only [hR1, hQm_eq, h1, h2, h3]
      have hDF_pos : (0 : ℝ) < 1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7 := by linarith
      have hDF_ne : (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) ≠ 0 := ne_of_gt hDF_pos
      let L0 : ℝ := (1 - 2 * (156 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 156 / 1000) / (1 - 2 * (156 / 1000) - 2 * (P - 156 / 1000) / 7))
      have hbase_km2 : L0 ≤ (1 - 2 * p istar - 2 * yv) * (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) := by
        have hr_le : ((Ip.erase istar).card : ℝ) ≤ 7 := by
          rw [Finset.card_erase_of_mem histar]
          have : 1 ≤ Ip.card := Finset.card_pos.mpr hIp_ne
          exact_mod_cast (by omega : Ip.card - 1 ≤ 7)
        have hF1 := lemma8_F_lower p hp hp_lt Ip istar histar (by linarith [hp_hi istar]) hr_le
        have hmono := lemma8_F_mono_x (hp istar) (hp_hi istar) (by norm_num) (le_of_lt hyv_pos) hyv_hi
          (by norm_num : (1 : ℝ) ≤ 7) (le_of_lt hP_small) hP_le1 (by linarith)
        have h12 : 0 < 1 - 2 * p istar - 2 * yv := by linarith [hp_hi istar, hyv_hi]
        dsimp only [L0] at *; nlinarith only [hmono, hF1, h12]
      by_cases hP1 : P ≤ 844 / 1000
      · by_cases hyv_cut : yv ≤ 1 / 10
        ·
          have hDbt_pos : 0 < 1 - 6 * yv := by linarith
          have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
          have hqt_eq : qtM 10 yv = yv / (1 - 6 * yv) := qtM_eq_lo (by norm_num; linarith)
          have hbt_eq : qtM 10 yv / yv = 1 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_bt (ne_of_gt hyv_pos)
          have hqsub_eq : qtM 10 yv - yv = 6 * yv ^ 2 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_sub hDbt_ne
          let f1_0 : ℝ := L0 - (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8)))
          let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (5 / 2 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 8))
          have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
            have hbt_eq' : qhat kstar / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
              rw [← hbt_eq]; have hpk_ne : p kstar ≠ 0 := ne_of_gt hyv_pos; dsimp only [qhat, yv]; exact lemma8_qhat_div hpk_ne
            have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
              rw [← hbt_eq']; exact div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
            have hL := mul_le_mul_of_nonneg_left hbase_km2 hbt_nn
            rw [← hbt_eq'] at hL
            have hrew : (1 - lam) * f1_0 + lam * f1_1 =
                ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                ((1 - lam) * (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8))) +
                 lam * (5 / 2 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 8))) := by dsimp only [f1_0, f1_1]; ring
            rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
            dsimp only [L0, yv] at hrew; dsimp only [yv] at hL; rw [← mul_assoc] at hL; linarith only [hlt, hRHS_km2, hL, hrew]
          have hL0_m : L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) =
              (1 - 2 * (156 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) + 2 * (P - 156 / 1000)) :=
            lemma8_L0_mul hDF_ne
          have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
          have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
          have hf11 : 0 < f1_1 := by
            have hc := PS1D_Wave3B_Certs.cert_d9_R1_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
            have hid : f1_1 * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * (1 - 6 * yv)) = (18*P^3*yv/7 - 3*P^3/7 + 36*P^2*yv^2/7 - 14019*P^2*yv/875 + 4423*P^2/1750 + 18*P*yv^3/7 - 19413*P*yv^2/875 + 20403*P*yv/875 - 2423*P/875 - 5769*yv^3/875 + 5769*yv^2/250 - 1301*yv/175 + 111773/109375 : ℝ) := by
              calc f1_1 * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * (1 - 6 * yv))
                  = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7)) -
                    ((5 / 2 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 8)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                      (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) := by dsimp only [f1_1]; ring
                _ = (18*P^3*yv/7 - 3*P^3/7 + 36*P^2*yv^2/7 - 14019*P^2*yv/875 + 4423*P^2/1750 + 18*P*yv^3/7 - 19413*P*yv^2/875 + 20403*P*yv/875 - 2423*P/875 - 5769*yv^3/875 + 5769*yv^2/250 - 1301*yv/175 + 111773/109375 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
            exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
          have hcomb : 0 < (39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1 := by
            have hc := PS1D_Wave3B_Certs.cert_d9_R1_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
            have hid : ((39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1) *
                ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * (1 - 6 * yv)) = (261*P^3*yv/70 - 87*P^3/140 + 459*P^2*yv^2/70 - 112794*P^2*yv/4375 + 144017*P^2/35000 + 963*P*yv^3/140 + 17937*P*yv^2/35000 + 886959*P*yv/35000 - 64849*P/17500 - 617283*yv^3/35000 + 2919*yv^2/80 - 5604091*yv/546875 + 423049/350000 : ℝ) := by
              calc ((39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1) *
                    ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * (1 - 6 * yv))
                  = ((39 / 10 - 5 / 2) * (1 - 6 * yv) + (5 / 2 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                      (L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7)) -
                    ((39 / 10 - 5 / 2) * (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8))) * (1 - 6 * yv) +
                     (5 / 2 - 7 / 5) * ((5 / 2 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 8)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                      (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) := by dsimp only [f1_0, f1_1]; ring
                _ = (261*P^3*yv/70 - 87*P^3/140 + 459*P^2*yv^2/70 - 112794*P^2*yv/4375 + 144017*P^2/35000 + 963*P*yv^3/140 + 17937*P*yv^2/35000 + 886959*P*yv/35000 - 64849*P/17500 - 617283*yv^3/35000 + 2919*yv^2/80 - 5604091*yv/546875 + 423049/350000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
            exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
          have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) (by rw [← hPhi_lin]; exact hPhi_ge') hf11 hcomb
          linarith only [hpos, hmain]
        · push_neg at hyv_cut
          have h1y_pos : 0 < 1 - yv := by linarith
          have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
          have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
          have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
          have hqt_eq : qtM 10 yv = qMinM 10 yv := qtM_eq_hi (m := 10) (by omega) (by omega) (by norm_num; linarith) (by linarith)
          have hbt_eq : qtM 10 yv / yv = qMinM 10 yv / yv := by rw [hqt_eq]
          have hqsub_eq : qtM 10 yv - yv = qMinM 10 yv - yv := by rw [hqt_eq]
          let f1_0 : ℝ := L0 - (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8)))
          let f1_1 : ℝ := (qMinM 10 yv / yv) * L0 - (5 / 2 - 2 * (1 - P) - 2 * ((qMinM 10 yv - yv) + 6 * (1 - P - yv) ^ 2 / 8))
          have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
            have hbt_eq' : qhat kstar / yv = (1 - lam) + lam * (qMinM 10 yv / yv) := by
              rw [← hbt_eq]; have hpk_ne : p kstar ≠ 0 := ne_of_gt hyv_pos; dsimp only [qhat, yv]; exact lemma8_qhat_div hpk_ne
            have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 10 yv / yv) := by
              rw [← hbt_eq']; exact div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
            have hL := mul_le_mul_of_nonneg_left hbase_km2 hbt_nn
            rw [← hbt_eq'] at hL
            have hrew : (1 - lam) * f1_0 + lam * f1_1 =
                ((1 - lam) + lam * (qMinM 10 yv / yv)) * L0 -
                ((1 - lam) * (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8))) +
                 lam * (5 / 2 - 2 * (1 - P) - 2 * ((qMinM 10 yv - yv) + 6 * (1 - P - yv) ^ 2 / 8))) := by dsimp only [f1_0, f1_1]; ring
            rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
            dsimp only [L0, yv] at hrew; dsimp only [yv] at hL; rw [← mul_assoc] at hL; linarith only [hlt, hRHS_km2, hL, hrew]
          have hL0_m : L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) =
              (1 - 2 * (156 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) + 2 * (P - 156 / 1000)) :=
            lemma8_L0_mul hDF_ne
          have hbt_m : (qMinM 10 yv / yv) * ((1 - yv) * yv) = (((10 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((10 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((10 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
          push_cast at hbt_m
          have hqs_m : (qMinM 10 yv - yv) * ((1 - yv) * yv) = (((((10 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((10 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((10 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
            have hqm := lemma8_qMinM_mul (m := 10) h1y_ne
            calc (qMinM 10 yv - yv) * ((1 - yv) * yv) = (qMinM 10 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
              _ = _ := by rw [hqm]
          push_cast at hqs_m
          have hf11 : 0 < f1_1 := by
            have hc := PS1D_Wave3B_Certs.cert_d9_R1_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
            have hid : f1_1 * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * ((1 - yv) * yv)) = (3*P^3*yv^2/7 - 3*P^3*yv/7 + 6*P^2*yv^3/7 - 5923*P^2*yv^2/1750 + 4423*P^2*yv/1750 + 3*P*yv^4/7 + 62077*P*yv^3/875 - 89319*P*yv^2/1750 + 7712*P*yv/875 - 516*P/875 - 1923*yv^4/1750 - 6071*yv^3/875 - 10317*yv^2/2500 + 334788*yv/109375 - 15824/109375 : ℝ) := by
              calc f1_1 * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * ((1 - yv) * yv))
                  = ((qMinM 10 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7)) -
                    ((5 / 2 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 8)) * ((1 - yv) * yv) - 2 * ((qMinM 10 yv - yv) * ((1 - yv) * yv))) *
                      (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) := by dsimp only [f1_1]; ring
                _ = (3*P^3*yv^2/7 - 3*P^3*yv/7 + 6*P^2*yv^3/7 - 5923*P^2*yv^2/1750 + 4423*P^2*yv/1750 + 3*P*yv^4/7 + 62077*P*yv^3/875 - 89319*P*yv^2/1750 + 7712*P*yv/875 - 516*P/875 - 1923*yv^4/1750 - 6071*yv^3/875 - 10317*yv^2/2500 + 334788*yv/109375 - 15824/109375 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
            exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
          have hcomb : 0 < (39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1 := by
            have hc := PS1D_Wave3B_Certs.cert_d9_R1_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
            have hid : ((39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1) *
                ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * ((1 - yv) * yv)) = (87*P^3*yv^2/140 - 87*P^3*yv/140 + 153*P^2*yv^3/140 - 182267*P^2*yv^2/35000 + 144017*P^2*yv/35000 + 321*P*yv^4/280 + 714263*P*yv^3/8750 - 2091221*P*yv^2/35000 + 158121*P*yv/17500 - 2838*P/4375 - 205761*yv^4/70000 - 60749*yv^3/14000 - 7732843*yv^2/1250000 + 6040309*yv/1750000 - 87032/546875 : ℝ) := by
              calc ((39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1) *
                    ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * ((1 - yv) * yv))
                  = ((39 / 10 - 5 / 2) * ((1 - yv) * yv) + (5 / 2 - 7 / 5) * ((qMinM 10 yv / yv) * ((1 - yv) * yv))) *
                      (L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7)) -
                    ((39 / 10 - 5 / 2) * (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8))) * ((1 - yv) * yv) +
                     (5 / 2 - 7 / 5) * ((5 / 2 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 8)) * ((1 - yv) * yv) - 2 * ((qMinM 10 yv - yv) * ((1 - yv) * yv)))) *
                      (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) := by dsimp only [f1_0, f1_1]; ring
                _ = (87*P^3*yv^2/140 - 87*P^3*yv/140 + 153*P^2*yv^3/140 - 182267*P^2*yv^2/35000 + 144017*P^2*yv/35000 + 321*P*yv^4/280 + 714263*P*yv^3/8750 - 2091221*P*yv^2/35000 + 158121*P*yv/17500 - 2838*P/4375 - 205761*yv^4/70000 - 60749*yv^3/14000 - 7732843*yv^2/1250000 + 6040309*yv/1750000 - 87032/546875 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
            exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
          have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) (by rw [← hPhi_lin]; exact hPhi_ge') hf11 hcomb
          linarith only [hpos, hmain]
      · push_neg at hP1
        by_cases hP2 : P ≤ 9 / 10
        · by_cases hyv_cut : yv ≤ 1 / 10
          ·
            have hDbt_pos : 0 < 1 - 6 * yv := by linarith
            have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
            have hqt_eq : qtM 10 yv = yv / (1 - 6 * yv) := qtM_eq_lo (by norm_num; linarith)
            have hbt_eq : qtM 10 yv / yv = 1 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_bt (ne_of_gt hyv_pos)
            have hqsub_eq : qtM 10 yv - yv = 6 * yv ^ 2 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_sub hDbt_ne
            let f1_0 : ℝ := L0 - (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8)))
            let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (5 / 2 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 8))
            have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
              have hbt_eq' : qhat kstar / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
                rw [← hbt_eq]; have hpk_ne : p kstar ≠ 0 := ne_of_gt hyv_pos; dsimp only [qhat, yv]; exact lemma8_qhat_div hpk_ne
              have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
                rw [← hbt_eq']; exact div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
              have hL := mul_le_mul_of_nonneg_left hbase_km2 hbt_nn
              rw [← hbt_eq'] at hL
              have hrew : (1 - lam) * f1_0 + lam * f1_1 =
                  ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                  ((1 - lam) * (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8))) +
                   lam * (5 / 2 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 8))) := by dsimp only [f1_0, f1_1]; ring
              rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
              dsimp only [L0, yv] at hrew; dsimp only [yv] at hL; rw [← mul_assoc] at hL; linarith only [hlt, hRHS_km2, hL, hrew]
            have hL0_m : L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) =
                (1 - 2 * (156 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) + 2 * (P - 156 / 1000)) :=
              lemma8_L0_mul hDF_ne
            have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
            have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
            have hf11 : 0 < f1_1 := by
              have hc := PS1D_Wave3B_Certs.cert_d9_R2_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
              have hid : f1_1 * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * (1 - 6 * yv)) = (18*P^3*yv/7 - 3*P^3/7 + 36*P^2*yv^2/7 - 14019*P^2*yv/875 + 4423*P^2/1750 + 18*P*yv^3/7 - 19413*P*yv^2/875 + 20403*P*yv/875 - 2423*P/875 - 5769*yv^3/875 + 5769*yv^2/250 - 1301*yv/175 + 111773/109375 : ℝ) := by
                calc f1_1 * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * (1 - 6 * yv))
                    = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7)) -
                      ((5 / 2 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 8)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                        (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) := by dsimp only [f1_1]; ring
                  _ = (18*P^3*yv/7 - 3*P^3/7 + 36*P^2*yv^2/7 - 14019*P^2*yv/875 + 4423*P^2/1750 + 18*P*yv^3/7 - 19413*P*yv^2/875 + 20403*P*yv/875 - 2423*P/875 - 5769*yv^3/875 + 5769*yv^2/250 - 1301*yv/175 + 111773/109375 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
              exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
            have hcomb : 0 < (39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1 := by
              have hc := PS1D_Wave3B_Certs.cert_d9_R2_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
              have hid : ((39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1) *
                  ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * (1 - 6 * yv)) = (261*P^3*yv/70 - 87*P^3/140 + 459*P^2*yv^2/70 - 112794*P^2*yv/4375 + 144017*P^2/35000 + 963*P*yv^3/140 + 17937*P*yv^2/35000 + 886959*P*yv/35000 - 64849*P/17500 - 617283*yv^3/35000 + 2919*yv^2/80 - 5604091*yv/546875 + 423049/350000 : ℝ) := by
                calc ((39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1) *
                      ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * (1 - 6 * yv))
                    = ((39 / 10 - 5 / 2) * (1 - 6 * yv) + (5 / 2 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                        (L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7)) -
                      ((39 / 10 - 5 / 2) * (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8))) * (1 - 6 * yv) +
                       (5 / 2 - 7 / 5) * ((5 / 2 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 8)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                        (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) := by dsimp only [f1_0, f1_1]; ring
                  _ = (261*P^3*yv/70 - 87*P^3/140 + 459*P^2*yv^2/70 - 112794*P^2*yv/4375 + 144017*P^2/35000 + 963*P*yv^3/140 + 17937*P*yv^2/35000 + 886959*P*yv/35000 - 64849*P/17500 - 617283*yv^3/35000 + 2919*yv^2/80 - 5604091*yv/546875 + 423049/350000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
              exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
            have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) (by rw [← hPhi_lin]; exact hPhi_ge') hf11 hcomb
            linarith only [hpos, hmain]
          · push_neg at hyv_cut
            have h1y_pos : 0 < 1 - yv := by linarith
            have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
            have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
            have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
            have hqt_eq : qtM 10 yv = qMinM 10 yv := qtM_eq_hi (m := 10) (by omega) (by omega) (by norm_num; linarith) (by linarith)
            have hbt_eq : qtM 10 yv / yv = qMinM 10 yv / yv := by rw [hqt_eq]
            have hqsub_eq : qtM 10 yv - yv = qMinM 10 yv - yv := by rw [hqt_eq]
            let f1_0 : ℝ := L0 - (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8)))
            let f1_1 : ℝ := (qMinM 10 yv / yv) * L0 - (5 / 2 - 2 * (1 - P) - 2 * ((qMinM 10 yv - yv) + 6 * (1 - P - yv) ^ 2 / 8))
            have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
              have hbt_eq' : qhat kstar / yv = (1 - lam) + lam * (qMinM 10 yv / yv) := by
                rw [← hbt_eq]; have hpk_ne : p kstar ≠ 0 := ne_of_gt hyv_pos; dsimp only [qhat, yv]; exact lemma8_qhat_div hpk_ne
              have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 10 yv / yv) := by
                rw [← hbt_eq']; exact div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
              have hL := mul_le_mul_of_nonneg_left hbase_km2 hbt_nn
              rw [← hbt_eq'] at hL
              have hrew : (1 - lam) * f1_0 + lam * f1_1 =
                  ((1 - lam) + lam * (qMinM 10 yv / yv)) * L0 -
                  ((1 - lam) * (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8))) +
                   lam * (5 / 2 - 2 * (1 - P) - 2 * ((qMinM 10 yv - yv) + 6 * (1 - P - yv) ^ 2 / 8))) := by dsimp only [f1_0, f1_1]; ring
              rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
              dsimp only [L0, yv] at hrew; dsimp only [yv] at hL; rw [← mul_assoc] at hL; linarith only [hlt, hRHS_km2, hL, hrew]
            have hL0_m : L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) =
                (1 - 2 * (156 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) + 2 * (P - 156 / 1000)) :=
              lemma8_L0_mul hDF_ne
            have hbt_m : (qMinM 10 yv / yv) * ((1 - yv) * yv) = (((10 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((10 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((10 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
            push_cast at hbt_m
            have hqs_m : (qMinM 10 yv - yv) * ((1 - yv) * yv) = (((((10 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((10 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((10 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
              have hqm := lemma8_qMinM_mul (m := 10) h1y_ne
              calc (qMinM 10 yv - yv) * ((1 - yv) * yv) = (qMinM 10 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
                _ = _ := by rw [hqm]
            push_cast at hqs_m
            have hf11 : 0 < f1_1 := by
              have hc := PS1D_Wave3B_Certs.cert_d9_R2_hi_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
              have hid : f1_1 * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * ((1 - yv) * yv)) = (3*P^3*yv^2/7 - 3*P^3*yv/7 + 6*P^2*yv^3/7 - 5923*P^2*yv^2/1750 + 4423*P^2*yv/1750 + 3*P*yv^4/7 + 62077*P*yv^3/875 - 89319*P*yv^2/1750 + 7712*P*yv/875 - 516*P/875 - 1923*yv^4/1750 - 6071*yv^3/875 - 10317*yv^2/2500 + 334788*yv/109375 - 15824/109375 : ℝ) := by
                calc f1_1 * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * ((1 - yv) * yv))
                    = ((qMinM 10 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7)) -
                      ((5 / 2 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 8)) * ((1 - yv) * yv) - 2 * ((qMinM 10 yv - yv) * ((1 - yv) * yv))) *
                        (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) := by dsimp only [f1_1]; ring
                  _ = (3*P^3*yv^2/7 - 3*P^3*yv/7 + 6*P^2*yv^3/7 - 5923*P^2*yv^2/1750 + 4423*P^2*yv/1750 + 3*P*yv^4/7 + 62077*P*yv^3/875 - 89319*P*yv^2/1750 + 7712*P*yv/875 - 516*P/875 - 1923*yv^4/1750 - 6071*yv^3/875 - 10317*yv^2/2500 + 334788*yv/109375 - 15824/109375 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
              exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
            have hcomb : 0 < (39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1 := by
              have hc := PS1D_Wave3B_Certs.cert_d9_R2_hi_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
              have hid : ((39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1) *
                  ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * ((1 - yv) * yv)) = (87*P^3*yv^2/140 - 87*P^3*yv/140 + 153*P^2*yv^3/140 - 182267*P^2*yv^2/35000 + 144017*P^2*yv/35000 + 321*P*yv^4/280 + 714263*P*yv^3/8750 - 2091221*P*yv^2/35000 + 158121*P*yv/17500 - 2838*P/4375 - 205761*yv^4/70000 - 60749*yv^3/14000 - 7732843*yv^2/1250000 + 6040309*yv/1750000 - 87032/546875 : ℝ) := by
                calc ((39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1) *
                      ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * ((1 - yv) * yv))
                    = ((39 / 10 - 5 / 2) * ((1 - yv) * yv) + (5 / 2 - 7 / 5) * ((qMinM 10 yv / yv) * ((1 - yv) * yv))) *
                        (L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7)) -
                      ((39 / 10 - 5 / 2) * (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8))) * ((1 - yv) * yv) +
                       (5 / 2 - 7 / 5) * ((5 / 2 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 8)) * ((1 - yv) * yv) - 2 * ((qMinM 10 yv - yv) * ((1 - yv) * yv)))) *
                        (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) := by dsimp only [f1_0, f1_1]; ring
                  _ = (87*P^3*yv^2/140 - 87*P^3*yv/140 + 153*P^2*yv^3/140 - 182267*P^2*yv^2/35000 + 144017*P^2*yv/35000 + 321*P*yv^4/280 + 714263*P*yv^3/8750 - 2091221*P*yv^2/35000 + 158121*P*yv/17500 - 2838*P/4375 - 205761*yv^4/70000 - 60749*yv^3/14000 - 7732843*yv^2/1250000 + 6040309*yv/1750000 - 87032/546875 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
              exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
            have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) (by rw [← hPhi_lin]; exact hPhi_ge') hf11 hcomb
            linarith only [hpos, hmain]
        · push_neg at hP2
          have hDbt_pos : 0 < 1 - 6 * yv := by linarith
          have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
          have hqt_eq : qtM 10 yv = yv / (1 - 6 * yv) := qtM_eq_lo (by norm_num; linarith)
          have hbt_eq : qtM 10 yv / yv = 1 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_bt (ne_of_gt hyv_pos)
          have hqsub_eq : qtM 10 yv - yv = 6 * yv ^ 2 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_sub hDbt_ne
          let f1_0 : ℝ := L0 - (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8)))
          let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (5 / 2 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 8))
          have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
            have hbt_eq' : qhat kstar / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
              rw [← hbt_eq]; have hpk_ne : p kstar ≠ 0 := ne_of_gt hyv_pos; dsimp only [qhat, yv]; exact lemma8_qhat_div hpk_ne
            have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
              rw [← hbt_eq']; exact div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
            have hL := mul_le_mul_of_nonneg_left hbase_km2 hbt_nn
            rw [← hbt_eq'] at hL
            have hrew : (1 - lam) * f1_0 + lam * f1_1 =
                ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
                ((1 - lam) * (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8))) +
                 lam * (5 / 2 - 2 * (1 - P) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) + 6 * (1 - P - yv) ^ 2 / 8))) := by dsimp only [f1_0, f1_1]; ring
            rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
            dsimp only [L0, yv] at hrew; dsimp only [yv] at hL; rw [← mul_assoc] at hL; linarith only [hlt, hRHS_km2, hL, hrew]
          have hL0_m : L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) =
              (1 - 2 * (156 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) + 2 * (P - 156 / 1000)) :=
            lemma8_L0_mul hDF_ne
          have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
          have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
          have hf11 : 0 < f1_1 := by
            have hc := PS1D_Wave3B_Certs.cert_d9_R3_lo_f11 (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
            have hid : f1_1 * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * (1 - 6 * yv)) = (18*P^3*yv/7 - 3*P^3/7 + 36*P^2*yv^2/7 - 14019*P^2*yv/875 + 4423*P^2/1750 + 18*P*yv^3/7 - 19413*P*yv^2/875 + 20403*P*yv/875 - 2423*P/875 - 5769*yv^3/875 + 5769*yv^2/250 - 1301*yv/175 + 111773/109375 : ℝ) := by
              calc f1_1 * ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * (1 - 6 * yv))
                  = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7)) -
                    ((5 / 2 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 8)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                      (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) := by dsimp only [f1_1]; ring
                _ = (18*P^3*yv/7 - 3*P^3/7 + 36*P^2*yv^2/7 - 14019*P^2*yv/875 + 4423*P^2/1750 + 18*P*yv^3/7 - 19413*P*yv^2/875 + 20403*P*yv/875 - 2423*P/875 - 5769*yv^3/875 + 5769*yv^2/250 - 1301*yv/175 + 111773/109375 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
            exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
          have hcomb : 0 < (39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1 := by
            have hc := PS1D_Wave3B_Certs.cert_d9_R3_lo_comb (P := P) (y := yv) (by linarith) (by linarith) (by linarith) (by linarith)
            have hid : ((39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1) *
                ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * (1 - 6 * yv)) = (261*P^3*yv/70 - 87*P^3/140 + 459*P^2*yv^2/70 - 112794*P^2*yv/4375 + 144017*P^2/35000 + 963*P*yv^3/140 + 17937*P*yv^2/35000 + 886959*P*yv/35000 - 64849*P/17500 - 617283*yv^3/35000 + 2919*yv^2/80 - 5604091*yv/546875 + 423049/350000 : ℝ) := by
              calc ((39 / 10 - 5 / 2) * f1_0 + (5 / 2 - 7 / 5) * f1_1) *
                    ((1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) * (1 - 6 * yv))
                  = ((39 / 10 - 5 / 2) * (1 - 6 * yv) + (5 / 2 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                      (L0 * (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7)) -
                    ((39 / 10 - 5 / 2) * (5 / 2 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 8 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 8))) * (1 - 6 * yv) +
                     (5 / 2 - 7 / 5) * ((5 / 2 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2 / 8)) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                      (1 - 2 * (156 / 1000 : ℝ) - 2 * (P - 156 / 1000) / 7) := by dsimp only [f1_0, f1_1]; ring
                _ = (261*P^3*yv/70 - 87*P^3/140 + 459*P^2*yv^2/70 - 112794*P^2*yv/4375 + 144017*P^2/35000 + 963*P*yv^3/140 + 17937*P*yv^2/35000 + 886959*P*yv/35000 - 64849*P/17500 - 617283*yv^3/35000 + 2919*yv^2/80 - 5604091*yv/546875 + 423049/350000 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
            exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
          have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) (by rw [← hPhi_lin]; exact hPhi_ge') hf11 hcomb
          linarith only [hpos, hmain]
  intro i j hpi hpj _
  linarith [hg_nn i hpi, hg_nn j hpj]


end MathStudio.PS1D_ColumnN3_Exact
