import MathStudio.Solutions.PS1D_Part6a

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

set_option maxHeartbeats 1600000 in
/-- Tier 4b of Lemma 8: `d = 8`, `p_i ≤ 158 / 1000`. -/
lemma lemma8_d8
    (p : Fin 9 → ℝ) (y : Fin 9 → Fin 8 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp_hi : ∀ i, p i ≤ 158 / 1000) :
    ∃ J : Fin 3 → Fin 9,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤
        (1 / 4 : ℝ) * ∑ i, p i * normSq (y i) := by
  have hp_lt : ∀ i, p i < 1 / 6 := fun i => by linarith [hp_hi i]
  obtain ⟨lam, hlam0, hlam1, hPhi_ge, hPhi_eq⟩ := lemma8_choose_lambda (d := 8) (by omega) p hp hp_sum hp_lt
  have hCm8 : (((8 + 1 : ℕ) : ℝ) / (((8 + 1 : ℕ) : ℝ) - 6)) = (3 : ℝ) := by norm_num
  have hPhi_ge' : (3 : ℝ) ≤ ∑ i, phiVal (p i) ((1 - lam) * p i + lam * qtM 9 (p i)) := by
    rw [← hCm8]; exact hPhi_ge
  let qhat : Fin 9 → ℝ := fun i => (1 - lam) * p i + lam * qtM 9 (p i)
  have hq_ge : ∀ i, p i ≤ qhat i := fun i => by
    dsimp only [qhat]; have := (qtM_bounds (m := 9) (by omega) (hp i) (hp_lt i)).1; nlinarith only [hlam0, hlam1, this]
  have hq_cap : ∀ i, (1 - 6 * p i) * qhat i ≤ p i := fun i => by
    dsimp only [qhat]
    have h1 := (qtM_bounds (m := 9) (by omega) (hp i) (hp_lt i)).2
    have h16 : 0 < 1 - 6 * p i := by linarith [hp_lt i]
    have h2 : (1 - 6 * p i) * qtM 9 (p i) ≤ p i := (le_div_iff₀' h16).mp h1
    have h3 : (1 - 6 * p i) * p i ≤ p i := by nlinarith only [hp i]
    nlinarith only [hlam0, hlam1, h2, h3]
  have hq_zero : ∀ i, p i = 0 → qhat i = 0 := fun i hi => by
    dsimp only [qhat]; rw [hi]; rw [qtM_eq_lo (by norm_num)]; norm_num
  obtain ⟨g, _, hMg⟩ := lemma8_spd_solve p qhat hp hp_lt hq_zero
  have h14 : (((8 : ℕ) : ℝ) - 2) / (3 * ((8 : ℕ) : ℝ)) = 1 / 4 := by norm_num
  rw [← h14]
  refine lemma8_from_g_pair_nonneg (d := 8) (by omega) p y qhat g hp hp_sum hcenter hp_lt hq_cap hPhi_ge hMg ?_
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
    have hpart : ∀ i : Fin 9, 0 < p i → i ∈ Ip ∨ i ∈ Im := fun i hpos => by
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
    have hyv_hi : yv ≤ 158 / 1000 := hp_hi kstar
    have hyv_le_1P : yv ≤ 1 - P := by
      have := Finset.single_le_sum (fun k _ => hp k) hkstar; dsimp only [P, yv]; linarith
    have hP_le1 : P ≤ 1 := by have : 0 ≤ ∑ k ∈ Im, p k := Finset.sum_nonneg (fun k _ => hp k); dsimp only [P]; linarith
    by_cases hP_small : P ≤ 158 / 1000
    · exact lemma8_small_P (d := 8) (by omega) p qhat lam hlam0 hlam1 hp hp_sum (fun i => by linarith [hp_hi i])
        (fun _ => rfl) Im Ip hdisj hpart_p (by linarith) kstar hkstar hyv_pos istar histar hlt
    push_neg at hP_small
    have hA_le : ∑ i, phiVal (p i) (p i) ≤ 7 / 5 := by
      have h1 := phiVal_self_sum_le p hp hp_sum (τ := 158 / 1000) (by norm_num) hp_hi; linarith
    have hB_le : ∑ i, phiVal (p i) (qtM 9 (p i)) ≤ 48 / 10 := by
      have hpt : ∀ i, phiVal (p i) (qtM 9 (p i)) ≤ (48 / 10 : ℝ) * p i := by
        intro i
        have hsl := phiVal_qtM_le_slope (m := 9) (by omega) (by omega) (hp i) (hp_hi i) (by norm_num) (by norm_num)
        have hval : phiVal (158 / 1000 : ℝ) (qtM 9 (158 / 1000)) / (158 / 1000) ≤ 48 / 10 := by
          rw [qtM_eq_hi (m := 9) (by omega) (by omega) (by norm_num) (by norm_num)]
          unfold phiVal qMinM; norm_num
        exact le_trans hsl (mul_le_mul_of_nonneg_right hval (hp i))
      calc ∑ i, phiVal (p i) (qtM 9 (p i)) ≤ ∑ i, (48 / 10 : ℝ) * p i := Finset.sum_le_sum (fun i _ => hpt i)
        _ = 48 / 10 := by rw [← Finset.mul_sum, hp_sum, mul_one]
    have hPhi_lin : ∑ i, phiVal (p i) (qhat i) =
        (1 - lam) * (∑ i, phiVal (p i) (p i)) + lam * (∑ i, phiVal (p i) (qtM 9 (p i))) := by
      have hpt : ∀ i, phiVal (p i) (qhat i) = (1 - lam) * phiVal (p i) (p i) + lam * phiVal (p i) (qtM 9 (p i)) := by
        intro i; dsimp only [qhat]; unfold phiVal
        have h49 : 4 - 9 * p i ≠ 0 := by linarith [hp_lt i]
        have h49r : 4 - p i * 9 ≠ 0 := by linarith [hp_lt i]
        field_simp [h49, h49r]; ring
      rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hlam_pos : 0 < lam := by
      by_contra h; have h0 : lam = 0 := le_antisymm (not_lt.mp h) hlam0
      have hge : (3 : ℝ) ≤ (1 - lam) * (∑ i, phiVal (p i) (p i)) + lam * (∑ i, phiVal (p i) (qtM 9 (p i))) := by
        rw [← hPhi_lin]; exact hPhi_ge'
      rw [h0] at hge; linarith
    have hR1 := lemma8_R1_identity (d := 8) (by omega) p qhat lam 3 hp hp_lt (fun _ => rfl)
      (by rw [← hCm8]; exact hPhi_eq hlam_pos) Im Ip hdisj hpart
    have hphi1_nn : 0 ≤ ∑ i, (phiVal (p i) (qtM 9 (p i)) - qtM 9 (p i)) :=
      Finset.sum_nonneg (fun i _ => phiVal_sub_nonneg (by linarith [hp_lt i])
        ((le_div_iff₀' (by linarith [hp_lt i])).mp (qtM_bounds (m := 9) (by omega) (hp i) (hp_lt i)).2))
    have hcard_sum : Ip.card + Im.card ≤ 9 := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact le_trans (Finset.card_le_univ _) (by simp)
    have hIp_ne : Ip.Nonempty := ⟨istar, histar⟩
    have hIp_ge2 : 2 ≤ Ip.card := by
      by_contra h; have hle1 : Ip.card ≤ 1 := by omega
      have hP1 : P ≤ (Ip.card : ℝ) * (158 / 1000 : ℝ) := by
        have := Finset.sum_le_sum (fun i (_ : i ∈ Ip) => hp_hi i)
        rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
      have : (Ip.card : ℝ) ≤ 1 := by exact_mod_cast hle1
      nlinarith only [hP1, this, hP_small]
    have hIm_range : Im.card = 1 ∨ Im.card = 2 ∨ Im.card = 3 ∨ Im.card = 4 ∨ Im.card = 5 ∨ Im.card = 6 ∨ Im.card = 7 := by
      have := Finset.card_pos.mpr hIm_ne; omega
    rcases hIm_range with hkm | hkm | hkm | hkm | hkm | hkm | hkm
    · have hIm_eq : Im = {kstar} := Finset.card_eq_one.mp hkm |>.elim fun z hz => by
        have : kstar = z := Finset.mem_singleton.mp (hz ▸ hkstar); rw [hz, this]
      have hP_eq : P = 1 - yv := by
        have h1 : ∑ k ∈ Im, p k = yv := by rw [hIm_eq, Finset.sum_singleton]
        dsimp only [P]; linarith
      have hIp_card_le : (Ip.card : ℝ) ≤ 8 := by exact_mod_cast (by omega : Ip.card ≤ 8)
      have hphi0_ge : (3 / 2 : ℝ) * (1 - yv) ^ 2 / 8 + (3 / 2 : ℝ) * yv ^ 2 ≤ ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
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
      have hQm_eq : ∑ k ∈ Im, qhat k = yv + lam * (qtM 9 yv - yv) := by
        rw [hIm_eq, Finset.sum_singleton]; dsimp only [qhat, yv]; ring
      have hRHS_km1 : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
          (1 - lam) * (3 - 2 * yv - (3 / 2 : ℝ) * (1 - yv) ^ 2 / 8 - (3 / 2 : ℝ) * yv ^ 2) +
          lam * (3 - 2 * yv - 2 * (qtM 9 yv - yv)) := by
        have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
        have h2 := mul_nonneg hlam0 hphi1_nn
        linarith only [hR1, hQm_eq, h1, h2]
      have hbase_km1 : (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (1 - yv - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (1 - yv - 158 / 1000) / 7)) ≤
          (1 - 2 * p istar - 2 * yv) * (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) := by
        have hr_le : ((Ip.erase istar).card : ℝ) ≤ 7 := by
          rw [Finset.card_erase_of_mem histar]
          have : 1 ≤ Ip.card := Finset.card_pos.mpr hIp_ne
          exact_mod_cast (by omega : Ip.card - 1 ≤ 7)
        have hF1 := lemma8_F_lower p hp hp_lt Ip istar histar (by linarith [hp_hi istar]) hr_le
        have hmono := lemma8_F_mono_x (hp istar) (hp_hi istar) (by norm_num) (le_of_lt hyv_pos) hyv_hi
          (by norm_num : (1 : ℝ) ≤ 7) (le_of_lt hP_small) hP_le1 (by linarith)
        have h12 : 0 < 1 - 2 * p istar - 2 * yv := by linarith [hp_hi istar, hyv_hi]
        dsimp only [] at hF1; rw [← hP_eq]; nlinarith only [hmono, hF1, h12]
      by_cases hyv_cut : yv ≤ 1 / 9
      ·
        have hDbt_pos : 0 < 1 - 6 * yv := by linarith
        have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
        have hqt_eq : qtM 9 yv = yv / (1 - 6 * yv) := qtM_eq_lo (by norm_num; linarith)
        have hbt_eq : qtM 9 yv / yv = 1 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_bt (ne_of_gt hyv_pos)
        have hqsub_eq : qtM 9 yv - yv = 6 * yv ^ 2 / (1 - 6 * yv) := by rw [hqt_eq]; exact lemma8_lo_sub hDbt_ne
        have hDF_pos : (0 : ℝ) < 1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7 := by linarith
        have hDF_ne : (1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) ≠ 0 := ne_of_gt hDF_pos
        let L0 : ℝ := (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (1 - yv - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (1 - yv - 158 / 1000) / 7))
        let f1_0 : ℝ := L0 - (3 - 2 * yv - (3 / 2 : ℝ) * (1 - yv) ^ 2 / 8 - (3 / 2 : ℝ) * yv ^ 2)
        let f1_1 : ℝ := (1 / (1 - 6 * yv)) * L0 - (3 - 2 * yv - 2 * (6 * yv ^ 2 / (1 - 6 * yv)))
        have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
          have hbt_eq' : qhat kstar / yv = (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
            rw [← hbt_eq]; have hpk_ne : p kstar ≠ 0 := ne_of_gt hyv_pos; dsimp only [qhat, yv]; exact lemma8_qhat_div hpk_ne
          have hbt_nn : 0 ≤ (1 - lam) + lam * (1 / (1 - 6 * yv)) := by
            rw [← hbt_eq']; exact div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
          have hL := mul_le_mul_of_nonneg_left hbase_km1 hbt_nn
          rw [← hbt_eq'] at hL
          have hrew : (1 - lam) * f1_0 + lam * f1_1 =
              ((1 - lam) + lam * (1 / (1 - 6 * yv))) * L0 -
              ((1 - lam) * (3 - 2 * yv - (3 / 2 : ℝ) * (1 - yv) ^ 2 / 8 - (3 / 2 : ℝ) * yv ^ 2) +
               lam * (3 - 2 * yv - 2 * (6 * yv ^ 2 / (1 - 6 * yv)))) := by dsimp only [f1_0, f1_1]; ring
          rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
          dsimp only [L0, yv] at hrew; dsimp only [yv] at hL; rw [← mul_assoc] at hL; linarith only [hlt, hRHS_km1, hL, hrew]
        have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) =
            (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) + 2 * (1 - yv - 158 / 1000)) :=
          lemma8_L0_mul hDF_ne
        have hbt_m : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt_ne
        have hqs_m : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt_ne
        have hf11 : 0 < f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km1_lo_f11 (y := yv) (by linarith) (by linarith)
          have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) * (1 - 6 * yv)) = (64*yv^2/7 + 323*yv/125 + 54633/437500 : ℝ) := by
            calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) * (1 - 6 * yv))
                = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7)) -
                  ((3 - 2 * yv) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) := by dsimp only [f1_1]; ring
              _ = (64*yv^2/7 + 323*yv/125 + 54633/437500 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km1_lo_comb (y := yv) (by linarith) (by linarith)
          have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
              ((1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) * (1 - 6 * yv)) = (-729*yv^4/140 - 1723977*yv^3/35000 + 1443667*yv^2/17500 - 35135489*yv/4375000 + 44862/78125 : ℝ) := by
            calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                  ((1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) * (1 - 6 * yv))
                = ((48 / 10 - 3) * (1 - 6 * yv) + (3 - 7 / 5) * ((1 / (1 - 6 * yv)) * (1 - 6 * yv))) *
                    (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7)) -
                  ((48 / 10 - 3) * (3 - 2 * yv - (3 / 2 : ℝ) * (1 - yv) ^ 2 / 8 - (3 / 2 : ℝ) * yv ^ 2) * (1 - 6 * yv) +
                   (3 - 7 / 5) * ((3 - 2 * yv) * (1 - 6 * yv) - 2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) := by dsimp only [f1_0, f1_1]; ring
              _ = (-729*yv^4/140 - 1723977*yv^3/35000 + 1443667*yv^2/17500 - 35135489*yv/4375000 + 44862/78125 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) (by rw [← hPhi_lin]; exact hPhi_ge') hf11 hcomb
        linarith only [hpos, hmain]
      · push_neg at hyv_cut
        have h1y_pos : 0 < 1 - yv := by linarith
        have h1y_ne : 1 - yv ≠ 0 := ne_of_gt h1y_pos
        have hDbt_pos : 0 < (1 - yv) * yv := mul_pos h1y_pos hyv_pos
        have hDbt_ne : ((1 - yv) * yv) ≠ 0 := ne_of_gt hDbt_pos
        have hqt_eq : qtM 9 yv = qMinM 9 yv := qtM_eq_hi (m := 9) (by omega) (by omega) (by norm_num; linarith) (by linarith)
        have hbt_eq : qtM 9 yv / yv = qMinM 9 yv / yv := by rw [hqt_eq]
        have hqsub_eq : qtM 9 yv - yv = qMinM 9 yv - yv := by rw [hqt_eq]
        have hDF_pos : (0 : ℝ) < 1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7 := by linarith
        have hDF_ne : (1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) ≠ 0 := ne_of_gt hDF_pos
        let L0 : ℝ := (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (1 - yv - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (1 - yv - 158 / 1000) / 7))
        let f1_0 : ℝ := L0 - (3 - 2 * yv - (3 / 2 : ℝ) * (1 - yv) ^ 2 / 8 - (3 / 2 : ℝ) * yv ^ 2)
        let f1_1 : ℝ := (qMinM 9 yv / yv) * L0 - (3 - 2 * yv - 2 * (qMinM 9 yv - yv))
        have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
          have hbt_eq' : qhat kstar / yv = (1 - lam) + lam * (qMinM 9 yv / yv) := by
            rw [← hbt_eq]; have hpk_ne : p kstar ≠ 0 := ne_of_gt hyv_pos; dsimp only [qhat, yv]; exact lemma8_qhat_div hpk_ne
          have hbt_nn : 0 ≤ (1 - lam) + lam * (qMinM 9 yv / yv) := by
            rw [← hbt_eq']; exact div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
          have hL := mul_le_mul_of_nonneg_left hbase_km1 hbt_nn
          rw [← hbt_eq'] at hL
          have hrew : (1 - lam) * f1_0 + lam * f1_1 =
              ((1 - lam) + lam * (qMinM 9 yv / yv)) * L0 -
              ((1 - lam) * (3 - 2 * yv - (3 / 2 : ℝ) * (1 - yv) ^ 2 / 8 - (3 / 2 : ℝ) * yv ^ 2) +
               lam * (3 - 2 * yv - 2 * (qMinM 9 yv - yv))) := by dsimp only [f1_0, f1_1]; ring
          rw [← hbt_eq'] at hrew; rw [← hqsub_eq] at hrew
          dsimp only [L0, yv] at hrew; dsimp only [yv] at hL; rw [← mul_assoc] at hL; linarith only [hlt, hRHS_km1, hL, hrew]
        have hL0_m : L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) =
            (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) + 2 * (1 - yv - 158 / 1000)) :=
          lemma8_L0_mul hDF_ne
        have hbt_m : (qMinM 9 yv / yv) * ((1 - yv) * yv) = (((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1y_ne (ne_of_gt hyv_pos)
        push_cast at hbt_m
        have hqs_m : (qMinM 9 yv - yv) * ((1 - yv) * yv) = (((((9 : ℕ) : ℝ) ^ 2 * yv * (1 - 3 * yv) + 4 * ((9 : ℕ) : ℝ) * yv + 6 * yv - 8) / ((((9 : ℕ) : ℝ) - 6) ^ 2)) - yv * (1 - yv)) * yv := by
          have hqm := lemma8_qMinM_mul (m := 9) h1y_ne
          calc (qMinM 9 yv - yv) * ((1 - yv) * yv) = (qMinM 9 yv * (1 - yv) - yv * (1 - yv)) * yv := by ring
            _ = _ := by rw [hqm]
        push_cast at hqs_m
        have hf11 : 0 < f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km1_hi_f11 (y := yv) (by linarith) (by linarith)
          have hid : f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) * ((1 - yv) * yv)) = (-108*yv^4 + 467563*yv^3/2625 - 411178319*yv^2/3937500 + 88959859*yv/3937500 - 141474/109375 : ℝ) := by
            calc f1_1 * ((1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) * ((1 - yv) * yv))
                = ((qMinM 9 yv / yv) * ((1 - yv) * yv)) * (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7)) -
                  ((3 - 2 * yv) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) := by dsimp only [f1_1]; ring
              _ = (-108*yv^4 + 467563*yv^3/2625 - 411178319*yv^2/3937500 + 88959859*yv/3937500 - 141474/109375 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hcomb : 0 < (48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1 := by
          have hc := PS1D_Wave3B_Certs.cert_d8_km1_hi_comb (y := yv) (by linarith) (by linarith)
          have hid : ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
              ((1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) * ((1 - yv) * yv)) = (-243*yv^5/280 - 901431*yv^4/5000 + 31842679*yv^3/105000 - 279365921*yv^2/1575000 + 35952526*yv/984375 - 1131792/546875 : ℝ) := by
            calc ((48 / 10 - 3) * f1_0 + (3 - 7 / 5) * f1_1) *
                  ((1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) * ((1 - yv) * yv))
                = ((48 / 10 - 3) * ((1 - yv) * yv) + (3 - 7 / 5) * ((qMinM 9 yv / yv) * ((1 - yv) * yv))) *
                    (L0 * (1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7)) -
                  ((48 / 10 - 3) * (3 - 2 * yv - (3 / 2 : ℝ) * (1 - yv) ^ 2 / 8 - (3 / 2 : ℝ) * yv ^ 2) * ((1 - yv) * yv) +
                   (3 - 7 / 5) * ((3 - 2 * yv) * ((1 - yv) * yv) - 2 * ((qMinM 9 yv - yv) * ((1 - yv) * yv)))) *
                    (1 - 2 * (158 / 1000 : ℝ) - 2 * (1 - yv - 158 / 1000) / 7) := by dsimp only [f1_0, f1_1]; ring
              _ = (-243*yv^5/280 - 901431*yv^4/5000 + 31842679*yv^3/105000 - 279365921*yv^2/1575000 + 35952526*yv/984375 - 1131792/546875 : ℝ) := by rw [hbt_m, hL0_m, hqs_m]; ring
          exact pos_of_mul_pos_left (by linarith only [hc, hid]) (le_of_lt (mul_pos hDF_pos hDbt_pos))
        have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) (by rw [← hPhi_lin]; exact hPhi_ge') hf11 hcomb
        linarith only [hpos, hmain]
    · have hIp_le : (Ip.card : ℝ) ≤ 7 := by exact_mod_cast (by omega : Ip.card ≤ 7)
      have hrem_ne : (Im.erase kstar).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have : (Im.erase kstar).card = 0 := by rw [he]; simp
        rw [Finset.card_erase_of_mem hkstar] at this; omega
      have hrem_le : ((Im.erase kstar).card : ℝ) ≤ 1 := by
        rw [Finset.card_erase_of_mem hkstar]; exact_mod_cast (by omega : Im.card - 1 ≤ 1)
      have hP_lo_km : 1 - 2 * (158 / 1000 : ℝ) ≤ P := by
        have h1 : ∑ k ∈ Im, p k ≤ 2 * (158 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun k (_ : k ∈ Im) => hp_hi k)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this ⊢; linarith
        dsimp only [P]; linarith
      have hP_hi_km : P ≤ 7 * (158 / 1000 : ℝ) := by
        have h1 : ∑ i ∈ Ip, p i ≤ (Ip.card : ℝ) * (158 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun i (_ : i ∈ Ip) => hp_hi i)
          rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
        dsimp only [P]; nlinarith only [h1, hIp_le]
      have hyv_lo : (1 - P) / 2 ≤ yv := by
        have h1 : 1 - P ≤ 2 * yv := by
          have := Finset.sum_le_sum (fun k hk => hkstar_max k hk)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this; dsimp only [P]; linarith
        linarith
      have hphi0_ge : (3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1) ≤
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
      have hdQm_ge : (qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1 ≤ ∑ k ∈ Im, (qtM 9 (p k) - p k) := by
        have h1 := sum_dQm_ge (d := 8) (by omega) (by omega) p hp (fun i => by linarith [hp_hi i]) Im kstar hkstar hrem_ne hrem_le
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        rw [hSm] at h1; exact h1
      have hRHS_km : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
          (1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 7 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 1))) +
          lam * (3 - 2 * (1 - P) - 2 * ((qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 1)) := by
        have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 9 (p k) - p k) := by
          have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 9 (p k) - p k) := fun k _ => by dsimp only [qhat]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
        have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
        have h2 := mul_nonneg hlam0 hphi1_nn
        have h3 := mul_le_mul_of_nonneg_left hdQm_ge hlam0
        linarith only [hR1, hQm_eq, h1, h2, h3]
      have hbase_km : (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 6)) ≤
          (1 - 2 * p istar - 2 * yv) * (1 + 2 * ∑ k ∈ Ip.erase istar, p k / (1 - 2 * p istar - 2 * p k)) := by
        have hr_le : ((Ip.erase istar).card : ℝ) ≤ 6 := by
          rw [Finset.card_erase_of_mem histar]
          have : 1 ≤ Ip.card := Finset.card_pos.mpr hIp_ne
          exact_mod_cast (by omega : Ip.card - 1 ≤ 6)
        have hF1 := lemma8_F_lower p hp hp_lt Ip istar histar (by linarith [hp_hi istar]) hr_le
        have hmono := lemma8_F_mono_x (hp istar) (hp_hi istar) (by norm_num) (le_of_lt hyv_pos) hyv_hi
          (by norm_num : (1 : ℝ) ≤ 6) (le_of_lt hP_small) hP_le1 (by linarith)
        have h12 : 0 < 1 - 2 * p istar - 2 * yv := by linarith [hp_hi istar, hyv_hi]
        dsimp only [] at hF1; nlinarith only [hmono, hF1, h12]
      have hbt_nn : 0 ≤ qhat kstar / yv := div_nonneg (le_trans (le_of_lt hyv_pos) (hq_ge kstar)) (le_of_lt hyv_pos)
      have hL_lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbase_km hbt_nn) (by rw [mul_assoc] at hlt; exact lt_of_lt_of_le hlt hRHS_km)
      exact lemma8_d8_km2 hlam0 hlam1 hA_le hB_le (by rw [← hPhi_lin]; exact hPhi_ge')
        (by linarith) (by linarith) hyv_pos hyv_lo hyv_hi hyv_le_1P rfl (hq_ge kstar) hL_lt
    · have hIp_le : (Ip.card : ℝ) ≤ 6 := by exact_mod_cast (by omega : Ip.card ≤ 6)
      have hrem_ne : (Im.erase kstar).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have : (Im.erase kstar).card = 0 := by rw [he]; simp
        rw [Finset.card_erase_of_mem hkstar] at this; omega
      have hrem_le : ((Im.erase kstar).card : ℝ) ≤ 2 := by
        rw [Finset.card_erase_of_mem hkstar]; exact_mod_cast (by omega : Im.card - 1 ≤ 2)
      have hP_lo_km : 1 - 3 * (158 / 1000 : ℝ) ≤ P := by
        have h1 : ∑ k ∈ Im, p k ≤ 3 * (158 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun k (_ : k ∈ Im) => hp_hi k)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this ⊢; linarith
        dsimp only [P]; linarith
      have hP_hi_km : P ≤ 6 * (158 / 1000 : ℝ) := by
        have h1 : ∑ i ∈ Ip, p i ≤ (Ip.card : ℝ) * (158 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun i (_ : i ∈ Ip) => hp_hi i)
          rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
        dsimp only [P]; nlinarith only [h1, hIp_le]
      have hyv_lo : (1 - P) / 3 ≤ yv := by
        have h1 : 1 - P ≤ 3 * yv := by
          have := Finset.sum_le_sum (fun k hk => hkstar_max k hk)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this; dsimp only [P]; linarith
        linarith
      have hphi0_ge : (3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2) ≤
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
      have hdQm_ge : (qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2 ≤ ∑ k ∈ Im, (qtM 9 (p k) - p k) := by
        have h1 := sum_dQm_ge (d := 8) (by omega) (by omega) p hp (fun i => by linarith [hp_hi i]) Im kstar hkstar hrem_ne hrem_le
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        rw [hSm] at h1; exact h1
      have hRHS_km : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
          (1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 6 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 2))) +
          lam * (3 - 2 * (1 - P) - 2 * ((qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 2)) := by
        have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 9 (p k) - p k) := by
          have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 9 (p k) - p k) := fun k _ => by dsimp only [qhat]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
        have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
        have h2 := mul_nonneg hlam0 hphi1_nn
        have h3 := mul_le_mul_of_nonneg_left hdQm_ge hlam0
        linarith only [hR1, hQm_eq, h1, h2, h3]
      have hbase_km : (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 5)) ≤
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
      exact lemma8_d8_km3 hlam0 hlam1 hA_le hB_le (by rw [← hPhi_lin]; exact hPhi_ge')
        (by linarith) (by linarith) hyv_pos hyv_lo hyv_hi hyv_le_1P rfl (hq_ge kstar) hL_lt
    · have hIp_le : (Ip.card : ℝ) ≤ 5 := by exact_mod_cast (by omega : Ip.card ≤ 5)
      have hrem_ne : (Im.erase kstar).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have : (Im.erase kstar).card = 0 := by rw [he]; simp
        rw [Finset.card_erase_of_mem hkstar] at this; omega
      have hrem_le : ((Im.erase kstar).card : ℝ) ≤ 3 := by
        rw [Finset.card_erase_of_mem hkstar]; exact_mod_cast (by omega : Im.card - 1 ≤ 3)
      have hP_lo_km : 1 - 4 * (158 / 1000 : ℝ) ≤ P := by
        have h1 : ∑ k ∈ Im, p k ≤ 4 * (158 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun k (_ : k ∈ Im) => hp_hi k)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this ⊢; linarith
        dsimp only [P]; linarith
      have hP_hi_km : P ≤ 5 * (158 / 1000 : ℝ) := by
        have h1 : ∑ i ∈ Ip, p i ≤ (Ip.card : ℝ) * (158 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun i (_ : i ∈ Ip) => hp_hi i)
          rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
        dsimp only [P]; nlinarith only [h1, hIp_le]
      have hyv_lo : (1 - P) / 4 ≤ yv := by
        have h1 : 1 - P ≤ 4 * yv := by
          have := Finset.sum_le_sum (fun k hk => hkstar_max k hk)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this; dsimp only [P]; linarith
        linarith
      have hphi0_ge : (3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3) ≤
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
      have hdQm_ge : (qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 3 ≤ ∑ k ∈ Im, (qtM 9 (p k) - p k) := by
        have h1 := sum_dQm_ge (d := 8) (by omega) (by omega) p hp (fun i => by linarith [hp_hi i]) Im kstar hkstar hrem_ne hrem_le
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        rw [hSm] at h1; exact h1
      have hRHS_km : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
          (1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 5 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 3))) +
          lam * (3 - 2 * (1 - P) - 2 * ((qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 3)) := by
        have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 9 (p k) - p k) := by
          have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 9 (p k) - p k) := fun k _ => by dsimp only [qhat]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
        have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
        have h2 := mul_nonneg hlam0 hphi1_nn
        have h3 := mul_le_mul_of_nonneg_left hdQm_ge hlam0
        linarith only [hR1, hQm_eq, h1, h2, h3]
      have hbase_km : (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 4)) ≤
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
      exact lemma8_d8_km4 hlam0 hlam1 hA_le hB_le (by rw [← hPhi_lin]; exact hPhi_ge')
        (by linarith) (by linarith) hyv_pos hyv_lo hyv_hi hyv_le_1P rfl (hq_ge kstar) hL_lt
    · have hIp_le : (Ip.card : ℝ) ≤ 4 := by exact_mod_cast (by omega : Ip.card ≤ 4)
      have hrem_ne : (Im.erase kstar).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have : (Im.erase kstar).card = 0 := by rw [he]; simp
        rw [Finset.card_erase_of_mem hkstar] at this; omega
      have hrem_le : ((Im.erase kstar).card : ℝ) ≤ 4 := by
        rw [Finset.card_erase_of_mem hkstar]; exact_mod_cast (by omega : Im.card - 1 ≤ 4)
      have hP_lo_km : 1 - 5 * (158 / 1000 : ℝ) ≤ P := by
        have h1 : ∑ k ∈ Im, p k ≤ 5 * (158 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun k (_ : k ∈ Im) => hp_hi k)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this ⊢; linarith
        dsimp only [P]; linarith
      have hP_hi_km : P ≤ 4 * (158 / 1000 : ℝ) := by
        have h1 : ∑ i ∈ Ip, p i ≤ (Ip.card : ℝ) * (158 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun i (_ : i ∈ Ip) => hp_hi i)
          rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
        dsimp only [P]; nlinarith only [h1, hIp_le]
      have hyv_lo : (1 - P) / 5 ≤ yv := by
        have h1 : 1 - P ≤ 5 * yv := by
          have := Finset.sum_le_sum (fun k hk => hkstar_max k hk)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this; dsimp only [P]; linarith
        linarith
      have hphi0_ge : (3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4) ≤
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
      have hdQm_ge : (qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 4 ≤ ∑ k ∈ Im, (qtM 9 (p k) - p k) := by
        have h1 := sum_dQm_ge (d := 8) (by omega) (by omega) p hp (fun i => by linarith [hp_hi i]) Im kstar hkstar hrem_ne hrem_le
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        rw [hSm] at h1; exact h1
      have hRHS_km : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
          (1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 4 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 4))) +
          lam * (3 - 2 * (1 - P) - 2 * ((qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 4)) := by
        have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 9 (p k) - p k) := by
          have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 9 (p k) - p k) := fun k _ => by dsimp only [qhat]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
        have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
        have h2 := mul_nonneg hlam0 hphi1_nn
        have h3 := mul_le_mul_of_nonneg_left hdQm_ge hlam0
        linarith only [hR1, hQm_eq, h1, h2, h3]
      have hbase_km : (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 3)) ≤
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
      exact lemma8_d8_km5 hlam0 hlam1 hA_le hB_le (by rw [← hPhi_lin]; exact hPhi_ge')
        (by linarith) (by linarith) hyv_pos hyv_lo hyv_hi hyv_le_1P rfl (hq_ge kstar) hL_lt
    · have hIp_le : (Ip.card : ℝ) ≤ 3 := by exact_mod_cast (by omega : Ip.card ≤ 3)
      have hrem_ne : (Im.erase kstar).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have : (Im.erase kstar).card = 0 := by rw [he]; simp
        rw [Finset.card_erase_of_mem hkstar] at this; omega
      have hrem_le : ((Im.erase kstar).card : ℝ) ≤ 5 := by
        rw [Finset.card_erase_of_mem hkstar]; exact_mod_cast (by omega : Im.card - 1 ≤ 5)
      have hP_lo_km : 1 - 6 * (158 / 1000 : ℝ) ≤ P := by
        have h1 : ∑ k ∈ Im, p k ≤ 6 * (158 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun k (_ : k ∈ Im) => hp_hi k)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this ⊢; linarith
        dsimp only [P]; linarith
      have hP_hi_km : P ≤ 3 * (158 / 1000 : ℝ) := by
        have h1 : ∑ i ∈ Ip, p i ≤ (Ip.card : ℝ) * (158 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun i (_ : i ∈ Ip) => hp_hi i)
          rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
        dsimp only [P]; nlinarith only [h1, hIp_le]
      have hyv_lo : (1 - P) / 6 ≤ yv := by
        have h1 : 1 - P ≤ 6 * yv := by
          have := Finset.sum_le_sum (fun k hk => hkstar_max k hk)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this; dsimp only [P]; linarith
        linarith
      have hphi0_ge : (3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5) ≤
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
      have hdQm_ge : (qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 5 ≤ ∑ k ∈ Im, (qtM 9 (p k) - p k) := by
        have h1 := sum_dQm_ge (d := 8) (by omega) (by omega) p hp (fun i => by linarith [hp_hi i]) Im kstar hkstar hrem_ne hrem_le
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        rw [hSm] at h1; exact h1
      have hRHS_km : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
          (1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 3 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 5))) +
          lam * (3 - 2 * (1 - P) - 2 * ((qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 5)) := by
        have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 9 (p k) - p k) := by
          have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 9 (p k) - p k) := fun k _ => by dsimp only [qhat]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
        have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
        have h2 := mul_nonneg hlam0 hphi1_nn
        have h3 := mul_le_mul_of_nonneg_left hdQm_ge hlam0
        linarith only [hR1, hQm_eq, h1, h2, h3]
      have hbase_km : (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 2)) ≤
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
      exact lemma8_d8_km6 hlam0 hlam1 hA_le hB_le (by rw [← hPhi_lin]; exact hPhi_ge')
        (by linarith) (by linarith) hyv_pos hyv_lo hyv_hi hyv_le_1P rfl (hq_ge kstar) hL_lt
    · have hIp_le : (Ip.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : Ip.card ≤ 2)
      have hrem_ne : (Im.erase kstar).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have : (Im.erase kstar).card = 0 := by rw [he]; simp
        rw [Finset.card_erase_of_mem hkstar] at this; omega
      have hrem_le : ((Im.erase kstar).card : ℝ) ≤ 6 := by
        rw [Finset.card_erase_of_mem hkstar]; exact_mod_cast (by omega : Im.card - 1 ≤ 6)
      have hP_lo_km : 1 - 7 * (158 / 1000 : ℝ) ≤ P := by
        have h1 : ∑ k ∈ Im, p k ≤ 7 * (158 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun k (_ : k ∈ Im) => hp_hi k)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this ⊢; linarith
        dsimp only [P]; linarith
      have hP_hi_km : P ≤ 2 * (158 / 1000 : ℝ) := by
        have h1 : ∑ i ∈ Ip, p i ≤ (Ip.card : ℝ) * (158 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun i (_ : i ∈ Ip) => hp_hi i)
          rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
        dsimp only [P]; nlinarith only [h1, hIp_le]
      have hyv_lo : (1 - P) / 7 ≤ yv := by
        have h1 : 1 - P ≤ 7 * yv := by
          have := Finset.sum_le_sum (fun k hk => hkstar_max k hk)
          rw [Finset.sum_const, nsmul_eq_mul, hkm] at this; norm_num at this; dsimp only [P]; linarith
        linarith
      have hphi0_ge : (3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 6) ≤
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
      have hdQm_ge : (qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 6 ≤ ∑ k ∈ Im, (qtM 9 (p k) - p k) := by
        have h1 := sum_dQm_ge (d := 8) (by omega) (by omega) p hp (fun i => by linarith [hp_hi i]) Im kstar hkstar hrem_ne hrem_le
        have hSm : ∑ k ∈ Im, p k = 1 - P := by dsimp only [P]; linarith
        rw [hSm] at h1; exact h1
      have hRHS_km : (∑ i ∈ Ip, qhat i) - (∑ k ∈ Im, qhat k) ≤
          (1 - lam) * (3 - 2 * (1 - P) - ((3 / 2 : ℝ) * P ^ 2 / 2 + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2 / 6))) +
          lam * (3 - 2 * (1 - P) - 2 * ((qtM 9 yv - yv) + 6 * (1 - P - yv) ^ 2 / 6)) := by
        have hQm_eq : ∑ k ∈ Im, qhat k = (1 - P) + lam * ∑ k ∈ Im, (qtM 9 (p k) - p k) := by
          have h1 : ∀ k ∈ Im, qhat k = p k + lam * (qtM 9 (p k) - p k) := fun k _ => by dsimp only [qhat]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [P]; linarith
        have h1 := mul_le_mul_of_nonneg_left hphi0_ge (by linarith : 0 ≤ 1 - lam)
        have h2 := mul_nonneg hlam0 hphi1_nn
        have h3 := mul_le_mul_of_nonneg_left hdQm_ge hlam0
        linarith only [hR1, hQm_eq, h1, h2, h3]
      have hbase_km : (1 - 2 * (158 / 1000 : ℝ) - 2 * yv) *
            (1 + 2 * (P - 158 / 1000) / (1 - 2 * (158 / 1000) - 2 * (P - 158 / 1000) / 1)) ≤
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
      exact lemma8_d8_km7 hlam0 hlam1 hA_le hB_le (by rw [← hPhi_lin]; exact hPhi_ge')
        (by linarith) (by linarith) hyv_pos hyv_lo hyv_hi hyv_le_1P rfl (hq_ge kstar) hL_lt
  intro i j hpi hpj _
  linarith [hg_nn i hpi, hg_nn j hpj]


end MathStudio.PS1D_ColumnN3_Exact
