import MathStudio.Solutions.PS1D_Dispatch_LL_04

namespace MathStudio.PS1D_Wave3B_Dispatch

lemma lemma8_d7_km1_ll_B1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (17 / 500 : ℝ) ≤ s) (hs_hi : s ≤ (7 / 100 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
    (h_or : (qhat_a / pa + qhat_b / (s - pa)) *
          ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (1 - 2 * (s - pa) - 2 * (161 / 1000)) /
            ((1 - 2 * pa - 2 * (161 / 1000)) + (1 - 2 * (s - pa) - 2 * (161 / 1000)))) *
          (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q ∨
        ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (qhat_a / pa) + (1 - 2 * (s - pa) - 2 * (161 / 1000)) * (qhat_b / (s - pa))) / 2 *
          (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q) :
    False := by
  by_cases hhalf : pa ≤ s / 2
  · rcases h_or with h_r1 | h_rc
    · exact lemma8_ll_cell_B1_L_r1 hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi hhalf hba_lin hbb_lin hQ_R1 hQ_R2 h_r1
    · exact lemma8_ll_cell_B1_L_rc hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi hhalf hba_lin hbb_lin hQ_R1 hQ_R2 h_rc
  · push_neg at hhalf
    rcases h_or with h_r1 | h_rc
    · exact lemma8_ll_cell_B1_R_r1 hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi (le_of_lt hhalf) hba_lin hbb_lin hQ_R1 hQ_R2 h_r1
    · exact lemma8_ll_cell_B1_R_rc hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi (le_of_lt hhalf) hba_lin hbb_lin hQ_R1 hQ_R2 h_rc

lemma lemma8_d7_km1_ll_B2 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (7 / 100 : ℝ) ≤ s) (hs_hi : s ≤ (19 / 200 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
    (h_or : (qhat_a / pa + qhat_b / (s - pa)) *
          ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (1 - 2 * (s - pa) - 2 * (161 / 1000)) /
            ((1 - 2 * pa - 2 * (161 / 1000)) + (1 - 2 * (s - pa) - 2 * (161 / 1000)))) *
          (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q ∨
        ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (qhat_a / pa) + (1 - 2 * (s - pa) - 2 * (161 / 1000)) * (qhat_b / (s - pa))) / 2 *
          (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q) :
    False := by
  by_cases hhalf : pa ≤ s / 2
  · rcases h_or with h_r1 | h_rc
    · exact lemma8_ll_cell_B2_L_r1 hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi hhalf hba_lin hbb_lin hQ_R1 hQ_R2 h_r1
    · exact lemma8_ll_cell_B2_L_rc hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi hhalf hba_lin hbb_lin hQ_R1 hQ_R2 h_rc
  · push_neg at hhalf
    rcases h_or with h_r1 | h_rc
    · exact lemma8_ll_cell_B2_R_r1 hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi (le_of_lt hhalf) hba_lin hbb_lin hQ_R1 hQ_R2 h_r1
    · exact lemma8_ll_cell_B2_R_rc hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi (le_of_lt hhalf) hba_lin hbb_lin hQ_R1 hQ_R2 h_rc

lemma lemma8_d7_km1_ll_B3a {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (19 / 200 : ℝ) ≤ s) (hs_hi : s ≤ (107 / 1000 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
    (h_or : (qhat_a / pa + qhat_b / (s - pa)) *
          ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (1 - 2 * (s - pa) - 2 * (161 / 1000)) /
            ((1 - 2 * pa - 2 * (161 / 1000)) + (1 - 2 * (s - pa) - 2 * (161 / 1000)))) *
          (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q ∨
        ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (qhat_a / pa) + (1 - 2 * (s - pa) - 2 * (161 / 1000)) * (qhat_b / (s - pa))) / 2 *
          (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q) :
    False := by
  by_cases hhalf : pa ≤ s / 2
  · rcases h_or with h_r1 | h_rc
    · exact lemma8_ll_cell_B3a_L_r1 hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi hhalf hba_lin hbb_lin hQ_R1 hQ_R2 h_r1
    · exact lemma8_ll_cell_B3a_L_rc hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi hhalf hba_lin hbb_lin hQ_R1 hQ_R2 h_rc
  · push_neg at hhalf
    rcases h_or with h_r1 | h_rc
    · exact lemma8_ll_cell_B3a_R_r1 hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi (le_of_lt hhalf) hba_lin hbb_lin hQ_R1 hQ_R2 h_r1
    · exact lemma8_ll_cell_B3a_R_rc hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi (le_of_lt hhalf) hba_lin hbb_lin hQ_R1 hQ_R2 h_rc

lemma lemma8_d7_km1_ll_B3b1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (107 / 1000 : ℝ) ≤ s) (hs_hi : s ≤ (29 / 250 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-18260613 / 26300000 : ℝ) + (1069 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
    (h_or : (qhat_a / pa + qhat_b / (s - pa)) *
          ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (1 - 2 * (s - pa) - 2 * (161 / 1000)) /
            ((1 - 2 * pa - 2 * (161 / 1000)) + (1 - 2 * (s - pa) - 2 * (161 / 1000)))) *
          (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q ∨
        ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (qhat_a / pa) + (1 - 2 * (s - pa) - 2 * (161 / 1000)) * (qhat_b / (s - pa))) / 2 *
          (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q) :
    False := by
  by_cases hhalf : pa ≤ s / 2
  · rcases h_or with h_r1 | h_rc
    · exact lemma8_ll_cell_B3b1_L_r1 hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi hhalf hba_lin hbb_lin hQ_R1 hQ_R2 h_r1
    · exact lemma8_ll_cell_B3b1_L_rc hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi hhalf hba_lin hbb_lin hQ_R1 hQ_R2 h_rc
  · push_neg at hhalf
    rcases h_or with h_r1 | h_rc
    · exact lemma8_ll_cell_B3b1_R_r1 hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi (le_of_lt hhalf) hba_lin hbb_lin hQ_R1 hQ_R2 h_r1
    · exact lemma8_ll_cell_B3b1_R_rc hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi (le_of_lt hhalf) hba_lin hbb_lin hQ_R1 hQ_R2 h_rc

lemma lemma8_d7_km1_ll_B3b2 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (29 / 250 : ℝ) ≤ s) (hs_hi : s ≤ (1 / 8 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
    (h_or : (qhat_a / pa + qhat_b / (s - pa)) *
          ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (1 - 2 * (s - pa) - 2 * (161 / 1000)) /
            ((1 - 2 * pa - 2 * (161 / 1000)) + (1 - 2 * (s - pa) - 2 * (161 / 1000)))) *
          (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q ∨
        ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (qhat_a / pa) + (1 - 2 * (s - pa) - 2 * (161 / 1000)) * (qhat_b / (s - pa))) / 2 *
          (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q) :
    False := by
  by_cases hhalf : pa ≤ s / 2
  · rcases h_or with h_r1 | h_rc
    · exact lemma8_ll_cell_B3b2_L_r1 hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi hhalf hba_lin hbb_lin hQ_R1 hQ_R2 h_r1
    · exact lemma8_ll_cell_B3b2_L_rc hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi hhalf hba_lin hbb_lin hQ_R1 hQ_R2 h_rc
  · push_neg at hhalf
    rcases h_or with h_r1 | h_rc
    · exact lemma8_ll_cell_B3b2_R_r1 hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi (le_of_lt hhalf) hba_lin hbb_lin hQ_R1 hQ_R2 h_r1
    · exact lemma8_ll_cell_B3b2_R_rc hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi (le_of_lt hhalf) hba_lin hbb_lin hQ_R1 hQ_R2 h_rc

lemma lemma8_d7_km1_ll_B4 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (1 / 8 : ℝ) ≤ s) (hs_hi : s ≤ (3 / 20 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
    (h_or : (qhat_a / pa + qhat_b / (s - pa)) *
          ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (1 - 2 * (s - pa) - 2 * (161 / 1000)) /
            ((1 - 2 * pa - 2 * (161 / 1000)) + (1 - 2 * (s - pa) - 2 * (161 / 1000)))) *
          (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q ∨
        ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (qhat_a / pa) + (1 - 2 * (s - pa) - 2 * (161 / 1000)) * (qhat_b / (s - pa))) / 2 *
          (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q) :
    False := by
  by_cases hhalf : pa ≤ s / 2
  · rcases h_or with h_r1 | h_rc
    · exact lemma8_ll_cell_B4_L_r1 hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi hhalf hba_lin hbb_lin hQ_R1 hQ_R2 h_r1
    · exact lemma8_ll_cell_B4_L_rc hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi hhalf hba_lin hbb_lin hQ_R1 hQ_R2 h_rc
  · push_neg at hhalf
    rcases h_or with h_r1 | h_rc
    · exact lemma8_ll_cell_B4_R_r1 hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi (le_of_lt hhalf) hba_lin hbb_lin hQ_R1 hQ_R2 h_r1
    · exact lemma8_ll_cell_B4_R_rc hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi (le_of_lt hhalf) hba_lin hbb_lin hQ_R1 hQ_R2 h_rc

lemma lemma8_d7_km1_ll_B5 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (3 / 20 : ℝ) ≤ s) (hs_hi : s ≤ (1 / 4 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
    (h_or : (qhat_a / pa + qhat_b / (s - pa)) *
          ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (1 - 2 * (s - pa) - 2 * (161 / 1000)) /
            ((1 - 2 * pa - 2 * (161 / 1000)) + (1 - 2 * (s - pa) - 2 * (161 / 1000)))) *
          (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q ∨
        ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (qhat_a / pa) + (1 - 2 * (s - pa) - 2 * (161 / 1000)) * (qhat_b / (s - pa))) / 2 *
          (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q) :
    False := by
  by_cases hhalf : pa ≤ s / 2
  · rcases h_or with h_r1 | h_rc
    · exact lemma8_ll_cell_B5_L_r1 hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi hhalf hba_lin hbb_lin hQ_R1 hQ_R2 h_r1
    · exact lemma8_ll_cell_B5_L_rc hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi hhalf hba_lin hbb_lin hQ_R1 hQ_R2 h_rc
  · push_neg at hhalf
    rcases h_or with h_r1 | h_rc
    · exact lemma8_ll_cell_B5_R_r1 hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi (le_of_lt hhalf) hba_lin hbb_lin hQ_R1 hQ_R2 h_r1
    · exact lemma8_ll_cell_B5_R_rc hlam0 hlam1 hs_lo hs_hi hpa_pos hpa_hi hpb_pos hpb_hi (le_of_lt hhalf) hba_lin hbb_lin hQ_R1 hQ_R2 h_rc

end MathStudio.PS1D_Wave3B_Dispatch
