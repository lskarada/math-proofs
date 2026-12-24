import MathStudio.Solutions.PS1D_Part7a2

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

set_option maxHeartbeats 1600000 in
lemma lemma8_d7_km1
    (p qhat g : Fin 8 → ℝ) (lam : ℝ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hp_hi : ∀ i, p i ≤ 161 / 1000)
    (hq_def : ∀ i, qhat i = (1 - lam) * p i + lam * qtM 8 (p i))
    (hq_ge : ∀ i, p i ≤ qhat i)
    (hPhi_ge' : (4 : ℝ) ≤ ∑ i, phiVal (p i) (qhat i))
    (hPhi_eq' : 0 < lam → ∑ i, phiVal (p i) (qhat i) = 4)
    (hMg : ∀ i, p i * g i + ∑ k ∈ Finset.univ.erase i, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k) = qhat i)
    (a b : Fin 8) (hab : a ≠ b) (hpa : 0 < p a) (hpb : 0 < p b)
    (hga : g a < 0) (hgb : 0 ≤ g b) (hgab : g a + g b < 0)
    (hothers : ∀ i, i ≠ a → 0 < p i → 0 ≤ g i) : False := by
  have hp_lt : ∀ i, p i < 1 / 6 := fun i => by linarith [hp_hi i]
  let J : Finset (Fin 8) := (Finset.univ.filter (fun i => 0 < p i ∧ i ≠ a)).erase b
  let Im : Finset (Fin 8) := {a}
  let Ip : Finset (Fin 8) := Finset.univ.filter (fun i => 0 < p i ∧ i ≠ a)
  have hdisj : Disjoint Ip Im := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    have hia : i = a := Finset.mem_singleton.mp hi2
    exact (Finset.mem_filter.mp hi1).2.2 hia
  have hpart : ∀ i : Fin 8, 0 < p i → i ∈ Ip ∨ i ∈ Im := fun i hpos => by
    by_cases hia : i = a
    · right; exact Finset.mem_singleton.mpr hia
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, hia⟩
  have hb_in_Ip : b ∈ Ip := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpb, hab.symm⟩
  have hJ_erase : Ip.erase b = J := rfl
  have hJ_card_le : J.card ≤ 6 := by
    have hsub : J ⊆ (Finset.univ.erase a).erase b := by
      intro i hi
      have h1 := Finset.mem_erase.mp hi
      have h2 := Finset.mem_filter.mp h1.2
      exact Finset.mem_erase.mpr ⟨h1.1, Finset.mem_erase.mpr ⟨h2.2.2, Finset.mem_univ i⟩⟩
    have hcard : ((Finset.univ : Finset (Fin 8)).erase a |>.erase b).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          Finset.card_erase_of_mem (Finset.mem_univ a)]; decide
    exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
  let PJ : ℝ := ∑ i ∈ J, p i
  have hPJ_eq : PJ = 1 - p a - p b := by
    have h1 : (∑ i ∈ Ip, p i) + (∑ k ∈ Im, p k) = 1 := by
      rw [← Finset.sum_union hdisj, ← hp_sum]
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hnot => ?_)
      by_contra hne; rcases hpart i (lt_of_le_of_ne (hp i) (Ne.symm hne)) with h1 | h2
      · exact hnot (Finset.mem_union_left _ h1)
      · exact hnot (Finset.mem_union_right _ h2)
    have h2 : ∑ k ∈ Im, p k = p a := Finset.sum_singleton _ _
    have h3 : p b + PJ = ∑ i ∈ Ip, p i := Finset.add_sum_erase Ip p hb_in_Ip
    linarith
  have hPJ_ge : 678 / 1000 ≤ PJ := by linarith [hp_hi a, hp_hi b]
  have hJ_ne : J.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have : PJ = 0 := by dsimp only [PJ]; rw [h]; simp
    linarith
  have hA_le : ∑ i, phiVal (p i) (p i) ≤ 7 / 5 := by
    have h1 := phiVal_self_sum_le p hp hp_sum (τ := 161 / 1000) (by norm_num) hp_hi; linarith
  have hB_le : ∑ i, phiVal (p i) (qtM 8 (p i)) ≤ 67 / 10 := by
    have hpt : ∀ i, phiVal (p i) (qtM 8 (p i)) ≤ (67 / 10 : ℝ) * p i := by
      intro i
      have hsl := phiVal_qtM_le_slope (m := 8) (by omega) (by omega) (hp i) (hp_hi i) (by norm_num) (by norm_num)
      have hval : phiVal (161 / 1000 : ℝ) (qtM 8 (161 / 1000)) / (161 / 1000) ≤ 67 / 10 := by
        rw [qtM_eq_hi (m := 8) (by omega) (by omega) (by norm_num) (by norm_num)]
        unfold phiVal qMinM; norm_num
      exact le_trans hsl (mul_le_mul_of_nonneg_right hval (hp i))
    calc ∑ i, phiVal (p i) (qtM 8 (p i)) ≤ ∑ i, (67 / 10 : ℝ) * p i := Finset.sum_le_sum (fun i _ => hpt i)
      _ = 67 / 10 := by rw [← Finset.mul_sum, hp_sum, mul_one]
  have hPhi_lin : ∑ i, phiVal (p i) (qhat i) =
      (1 - lam) * (∑ i, phiVal (p i) (p i)) + lam * (∑ i, phiVal (p i) (qtM 8 (p i))) := by
    have hpt : ∀ i, phiVal (p i) (qhat i) = (1 - lam) * phiVal (p i) (p i) + lam * phiVal (p i) (qtM 8 (p i)) := by
      intro i; rw [hq_def i]; unfold phiVal
      have h49 : 4 - 9 * p i ≠ 0 := by linarith [hp_lt i]
      have h49r : 4 - p i * 9 ≠ 0 := by linarith [hp_lt i]
      field_simp [h49, h49r]; ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hlam_pos : 0 < lam := by
    by_contra h; have h0 : lam = 0 := le_antisymm (not_lt.mp h) hlam0
    have hge : (4 : ℝ) ≤ (1 - lam) * (∑ i, phiVal (p i) (p i)) + lam * (∑ i, phiVal (p i) (qtM 8 (p i))) := by
      rw [← hPhi_lin]; exact hPhi_ge'
    rw [h0] at hge; linarith
  have hR1_base := lemma8_R1_identity (d := 7) (by omega) p qhat lam 4 hp hp_lt hq_def (hPhi_eq' hlam_pos) Im Ip hdisj hpart
  have hR1_J : (∑ i ∈ J, qhat i) - qhat a =
      4 - 2 * qhat a - qhat b -
      (1 - lam) * (∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i)) -
      lam * (∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i))) := by
    have h1 : ∑ k ∈ Im, qhat k = qhat a := Finset.sum_singleton _ _
    have h2 : qhat b + ∑ i ∈ J, qhat i = ∑ i ∈ Ip, qhat i := Finset.add_sum_erase Ip qhat hb_in_Ip
    linarith
  have hphi1_nn : 0 ≤ ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) :=
    Finset.sum_nonneg (fun i _ => phiVal_sub_nonneg (by linarith [hp_lt i])
      ((le_div_iff₀' (by linarith [hp_lt i])).mp (qtM_bounds (m := 8) (by omega) (hp i) (hp_lt i)).2))
  obtain ⟨r, hr_pos, hr_bnds, istar, histar, hlt_elim⟩ :=
    lemma8_d7_km1_elim p qhat g hp hp_hi hq_ge hMg a b hab hpa hpb hga hgb hgab hothers J rfl
  have hr_btw : (1 ≤ r ∧ r ≤ (1 - 2 * p a - 2 * (161 / 1000 : ℝ)) / (1 - 2 * p b - 2 * (161 / 1000))) ∨
      ((1 - 2 * p a - 2 * (161 / 1000 : ℝ)) / (1 - 2 * p b - 2 * (161 / 1000)) ≤ r ∧ r ≤ 1) := by
    rcases le_total (p a) (p b) with h | h
    · left; exact hr_bnds.1 h
    · right; exact hr_bnds.2 h
  have hF_J_lower : 1 + 2 * (PJ - p istar) / (1 - 2 * p istar - 2 * (PJ - p istar) / 5) ≤
      1 + 2 * ∑ k ∈ J.erase istar, p k / (1 - 2 * p istar - 2 * p k) := by
    have hr_le : ((J.erase istar).card : ℝ) ≤ 5 := by
      rw [Finset.card_erase_of_mem histar]
      have : 1 ≤ J.card := Finset.card_pos.mpr hJ_ne
      exact_mod_cast (by omega : J.card - 1 ≤ 5)
    exact lemma8_F_lower p hp hp_lt J istar histar (by dsimp only [PJ] at hPJ_ge; linarith [hp_hi istar]) hr_le
  have hca_pos : 0 < 1 - 2 * p a - 2 * (161 / 1000 : ℝ) := by linarith [hp_hi a]
  have hcb_pos : 0 < 1 - 2 * p b - 2 * (161 / 1000 : ℝ) := by linarith [hp_hi b]
  have hcax_pos : 0 < 1 - 2 * p a - 2 * p istar := by linarith [hp_hi a, hp_hi istar]
  have hcbx_pos : 0 < 1 - 2 * p b - 2 * p istar := by linarith [hp_hi b, hp_hi istar]
  have hba_nn : 0 ≤ qhat a / p a := div_nonneg (le_trans (le_of_lt hpa) (hq_ge a)) (le_of_lt hpa)
  have hbb_nn : 0 ≤ qhat b / p b := div_nonneg (le_trans (le_of_lt hpb) (hq_ge b)) (le_of_lt hpb)
  have hcoef_nn : 0 ≤ (r * (qhat a / p a) + qhat b / p b) / (r / (1 - 2 * p a - 2 * p istar) + 1 / (1 - 2 * p b - 2 * p istar)) :=
    div_nonneg (by nlinarith) (by positivity)
  have hF_t7_den : 0 < 1 - 2 * (161 / 1000 : ℝ) - 2 * (PJ - 161 / 1000) / 5 := by linarith [hp_hi a, hp_hi b]
  have hF_x_den : 0 < 1 - 2 * p istar - 2 * (PJ - p istar) / 5 := by
    have : p istar ≤ 161 / 1000 := hp_hi istar; linarith [hp_hi a, hp_hi b]
  by_cases hll : p a ≤ 1 / 8 ∧ p b ≤ 1 / 8
  · rcases hll with ⟨hpa_lo, hpb_lo⟩
    let s : ℝ := p a + p b
    have hs_lo : (34 / 1000 : ℝ) ≤ s := by
      have hPJ_le : PJ ≤ 6 * (161 / 1000 : ℝ) := by
        have h1 : ∑ i ∈ J, p i ≤ (J.card : ℝ) * (161 / 1000 : ℝ) := by
          have := Finset.sum_le_sum (fun i (_ : i ∈ J) => hp_hi i)
          rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
        have h2 : (J.card : ℝ) ≤ 6 := by exact_mod_cast hJ_card_le
        dsimp only [PJ]; nlinarith only [h1, h2]
      dsimp only [s]; linarith
    have hs_hi : s ≤ 1 / 4 := by dsimp only [s]; linarith
    have hpb_eq_s : p b = s - p a := by dsimp only [s]; ring
    have hFJ_ll_ge : 1 + 2 * (PJ - p istar) / (1 - 2 * p istar - 2 * (PJ - p istar) / 5) + p b / (1 - 2 * p b - 2 * p istar) ≤
        1 + 2 * (∑ k ∈ J.erase istar, p k / (1 - 2 * p istar - 2 * p k)) + p b / (1 - 2 * p istar - 2 * p b) := by
      have hsym : 1 - 2 * p b - 2 * p istar = 1 - 2 * p istar - 2 * p b := by ring
      rw [hsym]; linarith only [hF_J_lower]
    have hlt_ll := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hFJ_ll_ge hcoef_nn) hlt_elim
    have hU_ll := lemma8_F_mono_x_d7_km1_ll (hp istar) (hp_hi istar) (le_of_lt hpa) hpa_lo (le_of_lt hpb) hpb_lo (by dsimp only [s] at hs_lo; linarith)
    dsimp only [] at hU_ll; rw [← hPJ_eq] at hU_ll
    have hV_ll : (1 - 2 * p b - 2 * (161 / 1000 : ℝ)) *
          (1 + 2 * (PJ - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (PJ - 161 / 1000) / 5) + p b / (1 - 2 * p b - 2 * (161 / 1000))) ≤
        (1 - 2 * p b - 2 * p istar) *
          (1 + 2 * (PJ - p istar) / (1 - 2 * p istar - 2 * (PJ - p istar) / 5) + p b / (1 - 2 * p b - 2 * p istar)) := by
      have h1 := lemma8_F_mono_x (P := PJ) (hp istar) (hp_hi istar) (by norm_num : (161 / 1000 : ℝ) ≤ 161 / 1000)
        (le_of_lt hpb) (hp_hi b) (by norm_num : (1 : ℝ) ≤ 5) (by linarith) (by linarith) (by dsimp only [s] at hs_lo; linarith)
      have h2 : (1 - 2 * p b - 2 * (161 / 1000 : ℝ)) * (p b / (1 - 2 * p b - 2 * (161 / 1000))) = p b :=
        mul_div_cancel₀ _ (ne_of_gt hcb_pos)
      have h3 : (1 - 2 * p b - 2 * p istar) * (p b / (1 - 2 * p b - 2 * p istar)) = p b :=
        mul_div_cancel₀ _ (ne_of_gt hcbx_pos)
      have hsw1 : 1 - 2 * (161 / 1000 : ℝ) - 2 * p b = 1 - 2 * p b - 2 * (161 / 1000) := by ring
      have hsw2 : 1 - 2 * p istar - 2 * p b = 1 - 2 * p b - 2 * p istar := by ring
      rw [hsw1, hsw2] at h1
      have hexp1 : (1 - 2 * p b - 2 * (161 / 1000 : ℝ)) *
            (1 + 2 * (PJ - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (PJ - 161 / 1000) / 5) + p b / (1 - 2 * p b - 2 * (161 / 1000))) =
          (1 - 2 * p b - 2 * (161 / 1000 : ℝ)) *
            (1 + 2 * (PJ - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (PJ - 161 / 1000) / 5)) + p b := by
        rw [mul_add, h2]
      have hexp2 : (1 - 2 * p b - 2 * p istar) *
            (1 + 2 * (PJ - p istar) / (1 - 2 * p istar - 2 * (PJ - p istar) / 5) + p b / (1 - 2 * p b - 2 * p istar)) =
          (1 - 2 * p b - 2 * p istar) *
            (1 + 2 * (PJ - p istar) / (1 - 2 * p istar - 2 * (PJ - p istar) / 5)) + p b := by
        rw [mul_add, h3]
      linarith only [h1, hexp1, hexp2]
    have hFJ_pos : 0 < 1 + 2 * (PJ - p istar) / (1 - 2 * p istar - 2 * (PJ - p istar) / 5) + p b / (1 - 2 * p b - 2 * p istar) := by
      have h1 : 0 ≤ 2 * (PJ - p istar) / (1 - 2 * p istar - 2 * (PJ - p istar) / 5) := div_nonneg (by linarith [hp_hi istar]) (le_of_lt hF_x_den)
      have h2 : 0 ≤ p b / (1 - 2 * p b - 2 * p istar) := div_nonneg (le_of_lt hpb) (le_of_lt hcbx_pos)
      linarith
    have hFt7_pos : 0 < 1 + 2 * (PJ - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (PJ - 161 / 1000) / 5) + p b / (1 - 2 * p b - 2 * (161 / 1000)) := by
      have h1 : 0 ≤ 2 * (PJ - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (PJ - 161 / 1000) / 5) := div_nonneg (by linarith) (le_of_lt hF_t7_den)
      have h2 : 0 ≤ p b / (1 - 2 * p b - 2 * (161 / 1000)) := div_nonneg (le_of_lt hpb) (le_of_lt hcb_pos)
      linarith
    have h_or_ll := lemma8_r_endpoints hr_pos hba_nn hbb_nn hca_pos hcb_pos hcax_pos hcbx_pos hFJ_pos hFt7_pos hU_ll hV_ll hr_btw hlt_ll
    have hPJ_1s : PJ = 1 - s := by dsimp only [s]; linarith
    rw [hPJ_1s, hpb_eq_s] at h_or_ll
    have hqa_eq : qtM 8 (p a) = p a / (1 - 6 * p a) := qtM_eq_lo (by norm_num; linarith)
    have hqb_eq : qtM 8 (p b) = p b / (1 - 6 * p b) := qtM_eq_lo (by norm_num; linarith)
    have hba_lin : qhat a / p a = (1 - lam) + lam * (1 / (1 - 6 * p a)) := by
      rw [hq_def a, hqa_eq, lemma8_qhat_div (ne_of_gt hpa), lemma8_lo_bt (ne_of_gt hpa)]
    have hbb_lin : qhat b / p b = (1 - lam) + lam * (1 / (1 - 6 * p b)) := by
      rw [hq_def b, hqb_eq, lemma8_qhat_div (ne_of_gt hpb), lemma8_lo_bt (ne_of_gt hpb)]
    have hphi0_ll : 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) + (3 / 2 : ℝ) * ((p a) ^ 2 + (s - p a) ^ 2) ≤
        ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
      have h1 := sum_phi0_ge_exact p hp hp_lt J hJ_ne (by exact_mod_cast hJ_card_le : (J.card : ℝ) ≤ 6)
      dsimp only [PJ] at hPJ_1s; rw [hPJ_1s] at h1; norm_num at h1
      have h2 : (3 / 2 : ℝ) * (p a) ^ 2 ≤ 6 * (p a) ^ 2 / (4 - 9 * p a) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith only [sq_nonneg (p a), hpa]
      have h3 : (3 / 2 : ℝ) * (p b) ^ 2 ≤ 6 * (p b) ^ 2 / (4 - 9 * p b) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith only [sq_nonneg (p b), hpb]
      have hdisj_ab : Disjoint J ({a, b} : Finset (Fin 8)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        have h1' := Finset.mem_erase.mp hi1
        have h2' := Finset.mem_filter.mp h1'.2
        rcases Finset.mem_insert.mp hi2 with rfl | hb'
        · exact h2'.2.2 rfl
        · exact h1'.1 (Finset.mem_singleton.mp hb')
      have hsum_sub : (∑ i ∈ J, 6 * (p i) ^ 2 / (4 - 9 * p i)) +
            (6 * (p a) ^ 2 / (4 - 9 * p a) + 6 * (p b) ^ 2 / (4 - 9 * p b)) ≤
          ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
        have hpair : ∑ i ∈ ({a, b} : Finset (Fin 8)), 6 * (p i) ^ 2 / (4 - 9 * p i) =
            6 * (p a) ^ 2 / (4 - 9 * p a) + 6 * (p b) ^ 2 / (4 - 9 * p b) := by
          rw [Finset.sum_pair hab]
        rw [← hpair, ← Finset.sum_union hdisj_ab]
        exact Finset.sum_le_univ_sum_of_nonneg (fun i => div_nonneg (by positivity) (by linarith [hp_lt i]))
      have h3' : (3 / 2 : ℝ) * (s - p a) ^ 2 ≤ 6 * (p b) ^ 2 / (4 - 9 * p b) := by rw [← hpb_eq_s]; exact h3
      linarith
    have hphi1_ll : (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2 ≤ ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) := by
      have h1 := sum_phi1_d7_ge p hp hp_lt J hJ_ne (k_hi := 6) (by exact_mod_cast hJ_card_le) (by dsimp only [PJ] at hPJ_1s; rw [hPJ_1s]; linarith)
      dsimp only [PJ] at hPJ_1s; rw [hPJ_1s] at h1
      have h2 : ∑ i ∈ J, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) ≤
          ∑ i, (phiVal (p i) (qtM 8 (p i)) - qtM 8 (p i)) :=
        Finset.sum_le_univ_sum_of_nonneg (fun i => phiVal_sub_nonneg (by linarith [hp_lt i])
          ((le_div_iff₀' (by linarith [hp_lt i])).mp (qtM_bounds (m := 8) (by omega) (hp i) (hp_lt i)).2))
      linarith
    have hQ_R1_ll : (∑ i ∈ J, qhat i) - qhat a ≤
        (1 - lam) * (4 - 2 * p a - (s - p a) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * ((p a) ^ 2 + (s - p a) ^ 2)) +
        lam * (4 - 2 * (p a / (1 - 6 * p a)) - ((s - p a) / (1 - 6 * (s - p a))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hphi0_ll (by linarith : 0 ≤ 1 - lam)
      have h2 := mul_le_mul_of_nonneg_left hphi1_ll hlam0
      have hqa_r : qhat a = (1 - lam) * p a + lam * (p a / (1 - 6 * p a)) := by rw [hq_def a, hqa_eq]
      have hqb_r : qhat b = (1 - lam) * (s - p a) + lam * ((s - p a) / (1 - 6 * (s - p a))) := by
        rw [hq_def b, hqb_eq, hpb_eq_s]
      linarith only [hR1_J, h1, h2, hqa_r, hqb_r]
    by_cases hs_0 : s ≤ (7 / 100 : ℝ)
    ·
      have hJ_card6 : J.card = 6 := by
        by_contra hne
        have hJ_le5 : J.card ≤ 5 := by omega
        have hPJ_le : PJ ≤ 5 * (161 / 1000 : ℝ) := by
          have h1 : ∑ i ∈ J, p i ≤ (J.card : ℝ) * (161 / 1000 : ℝ) := by
            have := Finset.sum_le_sum (fun i (_ : i ∈ J) => hp_hi i)
            rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
          have h2 : (J.card : ℝ) ≤ 5 := by exact_mod_cast hJ_le5
          dsimp only [PJ]; nlinarith only [h1, h2]
        linarith
      have hqJ_le : ∑ i ∈ J, qtM 8 (p i) ≤ 6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) := by
        have h1 := qt8_tan_sum_le p hp hp_hi J hJ_card6 (by dsimp only [PJ] at hPJ_1s; linarith) (fun x hx0 hx1 => qt8_tan_a125 hx0 hx1)
        dsimp only [PJ] at hPJ_1s; rw [hPJ_1s] at h1; exact h1
      have hQ_R2 : (∑ i ∈ J, qhat i) - qhat a ≤
          (1 - lam) * (1 - s - p a) + lam * (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) - p a / (1 - 6 * p a)) := by
        have hQJ_eq : ∑ i ∈ J, qhat i = (1 - lam) * (1 - s) + lam * ∑ i ∈ J, qtM 8 (p i) := by
          have h1 : ∀ i ∈ J, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          dsimp only [PJ] at hPJ_1s; rw [hPJ_1s]
        have hqa_eq' : qhat a = (1 - lam) * p a + lam * (p a / (1 - 6 * p a)) := by
          rw [hq_def a, hqa_eq]
        have h1 := mul_le_mul_of_nonneg_left hqJ_le hlam0
        linarith only [hQJ_eq, hqa_eq', h1]
      exact PS1D_Wave3B_Dispatch.lemma8_d7_km1_ll_B1 hlam0 hlam1 (by linarith) (by linarith) hpa hpa_lo
        (by dsimp only [s]; linarith) (by dsimp only [s]; linarith)
        hba_lin (by dsimp only [s]; simpa [add_sub_cancel_left] using hbb_lin)
        hQ_R1_ll hQ_R2 h_or_ll
    · push_neg at hs_0
      by_cases hs_1 : s ≤ (19 / 200 : ℝ)
      ·
        have hJ_card6 : J.card = 6 := by
          by_contra hne
          have hJ_le5 : J.card ≤ 5 := by omega
          have hPJ_le : PJ ≤ 5 * (161 / 1000 : ℝ) := by
            have h1 : ∑ i ∈ J, p i ≤ (J.card : ℝ) * (161 / 1000 : ℝ) := by
              have := Finset.sum_le_sum (fun i (_ : i ∈ J) => hp_hi i)
              rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
            have h2 : (J.card : ℝ) ≤ 5 := by exact_mod_cast hJ_le5
            dsimp only [PJ]; nlinarith only [h1, h2]
          linarith
        have hqJ_le : ∑ i ∈ J, qtM 8 (p i) ≤ 6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s) := by
          have h1 := qt8_tan_sum_le p hp hp_hi J hJ_card6 (by dsimp only [PJ] at hPJ_1s; linarith) (fun x hx0 hx1 => qt8_tan_a100 hx0 hx1)
          dsimp only [PJ] at hPJ_1s; rw [hPJ_1s] at h1; exact h1
        have hQ_R2 : (∑ i ∈ J, qhat i) - qhat a ≤
            (1 - lam) * (1 - s - p a) + lam * (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s) - p a / (1 - 6 * p a)) := by
          have hQJ_eq : ∑ i ∈ J, qhat i = (1 - lam) * (1 - s) + lam * ∑ i ∈ J, qtM 8 (p i) := by
            have h1 : ∀ i ∈ J, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            dsimp only [PJ] at hPJ_1s; rw [hPJ_1s]
          have hqa_eq' : qhat a = (1 - lam) * p a + lam * (p a / (1 - 6 * p a)) := by
            rw [hq_def a, hqa_eq]
          have h1 := mul_le_mul_of_nonneg_left hqJ_le hlam0
          linarith only [hQJ_eq, hqa_eq', h1]
        exact PS1D_Wave3B_Dispatch.lemma8_d7_km1_ll_B2 hlam0 hlam1 (by linarith) (by linarith) hpa hpa_lo
          (by dsimp only [s]; linarith) (by dsimp only [s]; linarith)
          hba_lin (by dsimp only [s]; simpa [add_sub_cancel_left] using hbb_lin)
          hQ_R1_ll hQ_R2 h_or_ll
      · push_neg at hs_1
        by_cases hs_2 : s ≤ (107 / 1000 : ℝ)
        ·
          have hJ_card6 : J.card = 6 := by
            by_contra hne
            have hJ_le5 : J.card ≤ 5 := by omega
            have hPJ_le : PJ ≤ 5 * (161 / 1000 : ℝ) := by
              have h1 : ∑ i ∈ J, p i ≤ (J.card : ℝ) * (161 / 1000 : ℝ) := by
                have := Finset.sum_le_sum (fun i (_ : i ∈ J) => hp_hi i)
                rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
              have h2 : (J.card : ℝ) ≤ 5 := by exact_mod_cast hJ_le5
              dsimp only [PJ]; nlinarith only [h1, h2]
            linarith
          have hqJ_le : ∑ i ∈ J, qtM 8 (p i) ≤ 6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) := by
            have h1 := qt8_tan_sum_le p hp hp_hi J hJ_card6 (by dsimp only [PJ] at hPJ_1s; linarith) (fun x hx0 hx1 => qt8_tan_a088 hx0 hx1)
            dsimp only [PJ] at hPJ_1s; rw [hPJ_1s] at h1; exact h1
          have hQ_R2 : (∑ i ∈ J, qhat i) - qhat a ≤
              (1 - lam) * (1 - s - p a) + lam * (6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) - p a / (1 - 6 * p a)) := by
            have hQJ_eq : ∑ i ∈ J, qhat i = (1 - lam) * (1 - s) + lam * ∑ i ∈ J, qtM 8 (p i) := by
              have h1 : ∀ i ∈ J, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
              rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              dsimp only [PJ] at hPJ_1s; rw [hPJ_1s]
            have hqa_eq' : qhat a = (1 - lam) * p a + lam * (p a / (1 - 6 * p a)) := by
              rw [hq_def a, hqa_eq]
            have h1 := mul_le_mul_of_nonneg_left hqJ_le hlam0
            linarith only [hQJ_eq, hqa_eq', h1]
          exact PS1D_Wave3B_Dispatch.lemma8_d7_km1_ll_B3a hlam0 hlam1 (by linarith) (by linarith) hpa hpa_lo
            (by dsimp only [s]; linarith) (by dsimp only [s]; linarith)
            hba_lin (by dsimp only [s]; simpa [add_sub_cancel_left] using hbb_lin)
            hQ_R1_ll hQ_R2 h_or_ll
        · push_neg at hs_2
          by_cases hs_3 : s ≤ (29 / 250 : ℝ)
          ·
            have hJ_card6 : J.card = 6 := by
              by_contra hne
              have hJ_le5 : J.card ≤ 5 := by omega
              have hPJ_le : PJ ≤ 5 * (161 / 1000 : ℝ) := by
                have h1 : ∑ i ∈ J, p i ≤ (J.card : ℝ) * (161 / 1000 : ℝ) := by
                  have := Finset.sum_le_sum (fun i (_ : i ∈ J) => hp_hi i)
                  rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
                have h2 : (J.card : ℝ) ≤ 5 := by exact_mod_cast hJ_le5
                dsimp only [PJ]; nlinarith only [h1, h2]
              linarith
            have hqJ_le : ∑ i ∈ J, qtM 8 (p i) ≤ 6 * (-18260613 / 26300000 : ℝ) + (1069 / 100 : ℝ) * (1 - s) := by
              have h1 := qt8_tan_sum_le p hp hp_hi J hJ_card6 (by dsimp only [PJ] at hPJ_1s; linarith) (fun x hx0 hx1 => qt8_tan_a079 hx0 hx1)
              dsimp only [PJ] at hPJ_1s; rw [hPJ_1s] at h1; exact h1
            have hQ_R2 : (∑ i ∈ J, qhat i) - qhat a ≤
                (1 - lam) * (1 - s - p a) + lam * (6 * (-18260613 / 26300000 : ℝ) + (1069 / 100 : ℝ) * (1 - s) - p a / (1 - 6 * p a)) := by
              have hQJ_eq : ∑ i ∈ J, qhat i = (1 - lam) * (1 - s) + lam * ∑ i ∈ J, qtM 8 (p i) := by
                have h1 : ∀ i ∈ J, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                dsimp only [PJ] at hPJ_1s; rw [hPJ_1s]
              have hqa_eq' : qhat a = (1 - lam) * p a + lam * (p a / (1 - 6 * p a)) := by
                rw [hq_def a, hqa_eq]
              have h1 := mul_le_mul_of_nonneg_left hqJ_le hlam0
              linarith only [hQJ_eq, hqa_eq', h1]
            exact PS1D_Wave3B_Dispatch.lemma8_d7_km1_ll_B3b1 hlam0 hlam1 (by linarith) (by linarith) hpa hpa_lo
              (by dsimp only [s]; linarith) (by dsimp only [s]; linarith)
              hba_lin (by dsimp only [s]; simpa [add_sub_cancel_left] using hbb_lin)
              hQ_R1_ll hQ_R2 h_or_ll
          · push_neg at hs_3
            by_cases hs_4 : s ≤ (1 / 8 : ℝ)
            ·
              have hJ_card6 : J.card = 6 := by
                by_contra hne
                have hJ_le5 : J.card ≤ 5 := by omega
                have hPJ_le : PJ ≤ 5 * (161 / 1000 : ℝ) := by
                  have h1 : ∑ i ∈ J, p i ≤ (J.card : ℝ) * (161 / 1000 : ℝ) := by
                    have := Finset.sum_le_sum (fun i (_ : i ∈ J) => hp_hi i)
                    rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
                  have h2 : (J.card : ℝ) ≤ 5 := by exact_mod_cast hJ_le5
                  dsimp only [PJ]; nlinarith only [h1, h2]
                linarith
              have hqJ_le : ∑ i ∈ J, qtM 8 (p i) ≤ 6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) := by
                have h1 := qt8_tan_sum_le p hp hp_hi J hJ_card6 (by dsimp only [PJ] at hPJ_1s; linarith) (fun x hx0 hx1 => qt8_tan_a070 hx0 hx1)
                dsimp only [PJ] at hPJ_1s; rw [hPJ_1s] at h1; exact h1
              have hQ_R2 : (∑ i ∈ J, qhat i) - qhat a ≤
                  (1 - lam) * (1 - s - p a) + lam * (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) - p a / (1 - 6 * p a)) := by
                have hQJ_eq : ∑ i ∈ J, qhat i = (1 - lam) * (1 - s) + lam * ∑ i ∈ J, qtM 8 (p i) := by
                  have h1 : ∀ i ∈ J, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
                  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                  dsimp only [PJ] at hPJ_1s; rw [hPJ_1s]
                have hqa_eq' : qhat a = (1 - lam) * p a + lam * (p a / (1 - 6 * p a)) := by
                  rw [hq_def a, hqa_eq]
                have h1 := mul_le_mul_of_nonneg_left hqJ_le hlam0
                linarith only [hQJ_eq, hqa_eq', h1]
              exact PS1D_Wave3B_Dispatch.lemma8_d7_km1_ll_B3b2 hlam0 hlam1 (by linarith) (by linarith) hpa hpa_lo
                (by dsimp only [s]; linarith) (by dsimp only [s]; linarith)
                hba_lin (by dsimp only [s]; simpa [add_sub_cancel_left] using hbb_lin)
                hQ_R1_ll hQ_R2 h_or_ll
            · push_neg at hs_4
              by_cases hs_5 : s ≤ (3 / 20 : ℝ)
              ·
                have hJ_card6 : J.card = 6 := by
                  by_contra hne
                  have hJ_le5 : J.card ≤ 5 := by omega
                  have hPJ_le : PJ ≤ 5 * (161 / 1000 : ℝ) := by
                    have h1 : ∑ i ∈ J, p i ≤ (J.card : ℝ) * (161 / 1000 : ℝ) := by
                      have := Finset.sum_le_sum (fun i (_ : i ∈ J) => hp_hi i)
                      rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
                    have h2 : (J.card : ℝ) ≤ 5 := by exact_mod_cast hJ_le5
                    dsimp only [PJ]; nlinarith only [h1, h2]
                  linarith
                have hqJ_le : ∑ i ∈ J, qtM 8 (p i) ≤ 6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s) := by
                  have h1 := qt8_tan_sum_le p hp hp_hi J hJ_card6 (by dsimp only [PJ] at hPJ_1s; linarith) (fun x hx0 hx1 => qt8_tan_a045 hx0 hx1)
                  dsimp only [PJ] at hPJ_1s; rw [hPJ_1s] at h1; exact h1
                have hQ_R2 : (∑ i ∈ J, qhat i) - qhat a ≤
                    (1 - lam) * (1 - s - p a) + lam * (6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s) - p a / (1 - 6 * p a)) := by
                  have hQJ_eq : ∑ i ∈ J, qhat i = (1 - lam) * (1 - s) + lam * ∑ i ∈ J, qtM 8 (p i) := by
                    have h1 : ∀ i ∈ J, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
                    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                    dsimp only [PJ] at hPJ_1s; rw [hPJ_1s]
                  have hqa_eq' : qhat a = (1 - lam) * p a + lam * (p a / (1 - 6 * p a)) := by
                    rw [hq_def a, hqa_eq]
                  have h1 := mul_le_mul_of_nonneg_left hqJ_le hlam0
                  linarith only [hQJ_eq, hqa_eq', h1]
                exact PS1D_Wave3B_Dispatch.lemma8_d7_km1_ll_B4 hlam0 hlam1 (by linarith) (by linarith) hpa hpa_lo
                  (by dsimp only [s]; linarith) (by dsimp only [s]; linarith)
                  hba_lin (by dsimp only [s]; simpa [add_sub_cancel_left] using hbb_lin)
                  hQ_R1_ll hQ_R2 h_or_ll
              · push_neg at hs_5
                have hqJ_le : ∑ i ∈ J, qtM 8 (p i) ≤ 6 * (0 : ℝ) + (638 / 100 : ℝ) * (1 - s) := by
                  have h1 : ∑ i ∈ J, qtM 8 (p i) ≤ ∑ i ∈ J, ((0 : ℝ) + (319 / 50 : ℝ) * p i) :=
                    Finset.sum_le_sum (fun i _ => qt8_tan_a000 (hp i) (hp_hi i))
                  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_zero, zero_add, ← Finset.mul_sum] at h1
                  dsimp only [PJ] at hPJ_1s; rw [hPJ_1s] at h1; linarith
                have hQ_R2 : (∑ i ∈ J, qhat i) - qhat a ≤
                    (1 - lam) * (1 - s - p a) + lam * (6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s) - p a / (1 - 6 * p a)) := by
                  have hQJ_eq : ∑ i ∈ J, qhat i = (1 - lam) * (1 - s) + lam * ∑ i ∈ J, qtM 8 (p i) := by
                    have h1 : ∀ i ∈ J, qhat i = (1 - lam) * p i + lam * qtM 8 (p i) := fun i _ => hq_def i
                    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                    dsimp only [PJ] at hPJ_1s; rw [hPJ_1s]
                  have hqa_eq' : qhat a = (1 - lam) * p a + lam * (p a / (1 - 6 * p a)) := by
                    rw [hq_def a, hqa_eq]
                  have h1 := mul_le_mul_of_nonneg_left hqJ_le hlam0
                  linarith only [hQJ_eq, hqa_eq', h1]
                exact PS1D_Wave3B_Dispatch.lemma8_d7_km1_ll_B5 hlam0 hlam1 (by linarith) (by linarith) hpa hpa_lo
                  (by dsimp only [s]; linarith) (by dsimp only [s]; linarith)
                  hba_lin (by dsimp only [s]; simpa [add_sub_cancel_left] using hbb_lin)
                  hQ_R1_ll hQ_R2 h_or_ll
  · have hnot_ll : 1 / 8 < p a ∨ 1 / 8 < p b := by
      by_contra h; push_neg at h; exact hll h
    have hpb_div_ge : p b ≤ p b / (1 - 2 * p istar - 2 * p b) := by
      rw [le_div_iff₀ (by linarith [hp_hi istar, hp_hi b])]; nlinarith only [hp istar, hpb]
    have hFJ_ge : 1 + 2 * (PJ - p istar) / (1 - 2 * p istar - 2 * (PJ - p istar) / 5) + p b ≤
        1 + 2 * (∑ k ∈ J.erase istar, p k / (1 - 2 * p istar - 2 * p k)) + p b / (1 - 2 * p istar - 2 * p b) := by
      linarith only [hF_J_lower, hpb_div_ge]
    have hlt_rest := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hFJ_ge hcoef_nn) hlt_elim
    have hPJ_le6t : PJ ≤ 6 * (161 / 1000 : ℝ) := by
      have h1 : ∑ i ∈ J, p i ≤ (J.card : ℝ) * (161 / 1000 : ℝ) := by
        have := Finset.sum_le_sum (fun i (_ : i ∈ J) => hp_hi i)
        rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
      have h2 : (J.card : ℝ) ≤ 6 := by exact_mod_cast hJ_card_le
      dsimp only [PJ]; nlinarith only [h1, h2]
    have hU_rest : (1 - 2 * p a - 2 * (161 / 1000 : ℝ)) *
          (1 + 2 * (PJ - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (PJ - 161 / 1000) / 5) + p b) ≤
        (1 - 2 * p a - 2 * p istar) *
          (1 + 2 * (PJ - p istar) / (1 - 2 * p istar - 2 * (PJ - p istar) / 5) + p b) := by
      have h1 := lemma8_F_mono_x (P := PJ) (hp istar) (hp_hi istar) (by norm_num : (161 / 1000 : ℝ) ≤ 161 / 1000)
        (le_of_lt hpa) (hp_hi a) (by norm_num : (1 : ℝ) ≤ 5) (by linarith) (by linarith) (by linarith)
      have hsw1 : 1 - 2 * (161 / 1000 : ℝ) - 2 * p a = 1 - 2 * p a - 2 * (161 / 1000) := by ring
      have hsw2 : 1 - 2 * p istar - 2 * p a = 1 - 2 * p a - 2 * p istar := by ring
      rw [hsw1, hsw2] at h1
      nlinarith only [h1, hpb, hp_hi istar]
    have hV_rest : (1 - 2 * p b - 2 * (161 / 1000 : ℝ)) *
          (1 + 2 * (PJ - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (PJ - 161 / 1000) / 5) + p b) ≤
        (1 - 2 * p b - 2 * p istar) *
          (1 + 2 * (PJ - p istar) / (1 - 2 * p istar - 2 * (PJ - p istar) / 5) + p b) := by
      have h1 := lemma8_F_mono_x (P := PJ) (hp istar) (hp_hi istar) (by norm_num : (161 / 1000 : ℝ) ≤ 161 / 1000)
        (le_of_lt hpb) (hp_hi b) (by norm_num : (1 : ℝ) ≤ 5) (by linarith) (by linarith) (by linarith)
      have hsw1 : 1 - 2 * (161 / 1000 : ℝ) - 2 * p b = 1 - 2 * p b - 2 * (161 / 1000) := by ring
      have hsw2 : 1 - 2 * p istar - 2 * p b = 1 - 2 * p b - 2 * p istar := by ring
      rw [hsw1, hsw2] at h1
      nlinarith only [h1, hpb, hp_hi istar]
    have hFJ_pos : 0 < 1 + 2 * (PJ - p istar) / (1 - 2 * p istar - 2 * (PJ - p istar) / 5) + p b := by
      have h1 : 0 ≤ 2 * (PJ - p istar) / (1 - 2 * p istar - 2 * (PJ - p istar) / 5) := div_nonneg (by linarith [hp_hi istar]) (le_of_lt hF_x_den)
      linarith
    have hFt7_pos : 0 < 1 + 2 * (PJ - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (PJ - 161 / 1000) / 5) + p b := by
      have h1 : 0 ≤ 2 * (PJ - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (PJ - 161 / 1000) / 5) := div_nonneg (by linarith) (le_of_lt hF_t7_den)
      linarith
    have h_or_rest := lemma8_r_endpoints hr_pos hba_nn hbb_nn hca_pos hcb_pos hcax_pos hcbx_pos hFJ_pos hFt7_pos hU_rest hV_rest hr_btw hlt_rest
    rw [hPJ_eq] at h_or_rest
    have hphi0_rest : (3 / 2 : ℝ) * (1 - p a - p b) ^ 2 / 6 ≤ ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) := by
      have h1 := sum_phi0_ge_quad p hp hp_lt J hJ_ne (by exact_mod_cast hJ_card_le : (J.card : ℝ) ≤ 6)
      dsimp only [PJ] at hPJ_eq; rw [hPJ_eq] at h1
      have h2 : ∑ i ∈ J, 6 * (p i) ^ 2 / (4 - 9 * p i) ≤ ∑ i, 6 * (p i) ^ 2 / (4 - 9 * p i) :=
        Finset.sum_le_univ_sum_of_nonneg (fun i => div_nonneg (by positivity) (by linarith [hp_lt i]))
      linarith
    have hQ_R1_rest : (∑ i ∈ J, qhat i) - qhat a ≤
        (1 - lam) * (4 - 2 * p a - p b - (3 / 2 : ℝ) * (1 - p a - p b) ^ 2 / 6) +
        lam * (4 - 2 * qtM 8 (p a) - qtM 8 (p b)) := by
      have h1 := mul_le_mul_of_nonneg_left hphi0_rest (by linarith : 0 ≤ 1 - lam)
      have h2 := mul_nonneg hlam0 hphi1_nn
      have hqa_r := hq_def a; have hqb_r := hq_def b
      linarith only [hR1_J, h1, h2, hqa_r, hqb_r]
    exact lemma8_d7_km1_rest hlam0 hlam1 hA_le hB_le (by rw [← hPhi_lin]; exact hPhi_ge')
      hpa (hp_hi a) hpb (hp_hi b) hnot_ll (hq_def a) (hq_def b) hQ_R1_rest h_or_rest


end MathStudio.PS1D_ColumnN3_Exact
