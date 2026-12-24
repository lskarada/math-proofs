import MathStudio.Solutions.PS1D_Part7a1

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

set_option maxHeartbeats 1600000 in
lemma lemma8_d7_km1_rest_lh {lam pa pb qhat_a qhat_b Q A B : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ 67 / 10) (hPhi_ge : (4 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 161 / 1000) (hpb_pos : 0 < pb) (hpb_hi : pb ≤ 161 / 1000)
    (hpa_lo : pa ≤ 1 / 8) (hpb_gt : 1 / 8 < pb)
    (hqa_def : qhat_a = (1 - lam) * pa + lam * qtM 8 pa)
    (hqb_def : qhat_b = (1 - lam) * pb + lam * qtM 8 pb)
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * (1 - pa - pb) ^ 2 / 6) +
        lam * (4 - 2 * qtM 8 pa - qtM 8 pb))
    (h_or : (qhat_a / pa + qhat_b / pb) *
          ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (1 - 2 * pb - 2 * (161 / 1000)) /
            ((1 - 2 * pa - 2 * (161 / 1000)) + (1 - 2 * pb - 2 * (161 / 1000)))) *
          (1 + 2 * (1 - pa - pb - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - pa - pb - 161 / 1000) / 5) + pb) < Q ∨
        ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (qhat_a / pa) + (1 - 2 * pb - 2 * (161 / 1000)) * (qhat_b / pb)) / 2 *
          (1 + 2 * (1 - pa - pb - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - pa - pb - 161 / 1000) / 5) + pb) < Q) :
    False := by
  let PJ : ℝ := 1 - pa - pb
  let DF : ℝ := 1 - 2 * (161 / 1000 : ℝ) - 2 * (PJ - 161 / 1000) / 5
  let Fx : ℝ := 1 + 2 * (PJ - 161 / 1000) / DF + pb
  let ca : ℝ := 1 - 2 * pa - 2 * (161 / 1000 : ℝ)
  let cb : ℝ := 1 - 2 * pb - 2 * (161 / 1000 : ℝ)
  have hDF_pos : 0 < DF := by dsimp only [DF, PJ]; linarith
  have hDF_ne : DF ≠ 0 := ne_of_gt hDF_pos
  have hcab_pos : 0 < ca + cb := by dsimp only [ca, cb]; linarith
  have hcab_ne : ca + cb ≠ 0 := ne_of_gt hcab_pos
  have hDa_pos : 0 < 1 - 6 * pa := by linarith
  have hDa_ne : 1 - 6 * pa ≠ 0 := ne_of_gt hDa_pos
  have hqa_eq : qtM 8 pa = pa / (1 - 6 * pa) := qtM_eq_lo (by norm_num; linarith)
  have hba_eq : qtM 8 pa / pa = 1 / (1 - 6 * pa) := by rw [hqa_eq]; exact lemma8_lo_bt (ne_of_gt hpa_pos)
  have h1b_pos : 0 < 1 - pb := by linarith
  have h1b_ne : 1 - pb ≠ 0 := ne_of_gt h1b_pos
  have hDb_pos : 0 < (1 - pb) * pb := mul_pos h1b_pos hpb_pos
  have hqb_eq : qtM 8 pb = qMinM 8 pb := qtM_eq_hi (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith)
  have hbb_eq : qtM 8 pb / pb = qMinM 8 pb / pb := by rw [hqb_eq]
  have hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)) := by
    rw [← hba_eq, hqa_def]; exact lemma8_qhat_div (ne_of_gt hpa_pos)
  have hbb_lin : qhat_b / pb = (1 - lam) + lam * (qMinM 8 pb / pb) := by
    rw [← hbb_eq, hqb_def]; exact lemma8_qhat_div (ne_of_gt hpb_pos)
  have hFx_m : Fx * DF = (1 + pb) * DF + 2 * (PJ - 161 / 1000) := by
    dsimp only [Fx]; rw [add_mul, add_mul, one_mul, div_mul_cancel₀ _ hDF_ne]; ring
  have hba_m : (1 / (1 - 6 * pa)) * (1 - 6 * pa) = 1 := div_mul_cancel₀ _ hDa_ne
  have hqa_m : (pa / (1 - 6 * pa)) * (1 - 6 * pa) = pa := div_mul_cancel₀ _ hDa_ne
  have hbb_m : (qMinM 8 pb / pb) * ((1 - pb) * pb) = (((8 : ℕ) : ℝ) ^ 2 * pb * (1 - 3 * pb) + 4 * ((8 : ℕ) : ℝ) * pb + 6 * pb - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1b_ne (ne_of_gt hpb_pos)
  push_cast at hbb_m
  have hqb_m : qMinM 8 pb * ((1 - pb) * pb) = ((((8 : ℕ) : ℝ) ^ 2 * pb * (1 - 3 * pb) + 4 * ((8 : ℕ) : ℝ) * pb + 6 * pb - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2)) * pb := by
    have hqm := lemma8_qMinM_mul (m := 8) h1b_ne
    calc qMinM 8 pb * ((1 - pb) * pb) = (qMinM 8 pb * (1 - pb)) * pb := by ring
      _ = _ := by rw [hqm]
  push_cast at hqb_m
  rcases h_or with h_r1 | h_rc
  · have hcab_m : (ca * cb / (ca + cb)) * (ca + cb) = ca * cb := div_mul_cancel₀ _ hcab_ne
    let f1_0 : ℝ := 2 * (ca * cb / (ca + cb)) * Fx - (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6)
    let f1_1 : ℝ := (1 / (1 - 6 * pa) + qMinM 8 pb / pb) * (ca * cb / (ca + cb)) * Fx - (4 - 2 * (pa / (1 - 6 * pa)) - (qMinM 8 pb))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((qhat_a / pa + qhat_b / pb) * (ca * cb / (ca + cb)) * Fx) -
          ((1 - lam) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) +
           lam * (4 - 2 * (pa / (1 - 6 * pa)) - (qMinM 8 pb))) := by
        rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
      rw [← hqa_eq, ← hqb_eq] at hrew
      dsimp only [ca, cb, Fx, DF, PJ] at hrew; linarith only [h_r1, hQ_R1, hrew]
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km1_lh_r1_f11 (pa := pa) (pb := pb) (by linarith) (by linarith) (by linarith) (by linarith)
      have hA : (2 : ℝ) * (((1 / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) + ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * (1 - 6 * pa)) = PS1D_PolyReflect.eval2 [[(0, 4), (53, 0), (0, 98)], [(24, 0), (0, 306), (576, 0)]] pa pb := by
        rw [hba_m, hbb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hB : (625000000 : ℝ) * (((ca * cb / (ca + cb)) * (ca + cb)) * (Fx * DF)) = PS1D_PolyReflect.eval2 [[(580465971, 0), (0, 2073600624), (1180737000, 0), (0, 339000000)], [(0, 2171973000), (7587737000, 0), (0, 3822000000), (1000000000, 0)], [(1356000000, 0), (0, 4339000000), (1000000000, 0)]] pa pb := by
        rw [hcab_m, hFx_m]; simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hC : (2 : ℝ) * (4 * (1 - 6 * pa) * ((1 - pb) * pb) - 2 * ((pa / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * (1 - 6 * pa)) = PS1D_PolyReflect.eval2 [[(0, 0), (12, 0), (0, 59), (96, 0)], [(0, 0), (0, 76), (358, 0), (0, 576)]] pa pb := by
        rw [hqa_m, hqb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hD : (78125 : ℝ) * (DF * (ca + cb)) = PS1D_PolyReflect.eval2 [[(36273, 0), (0, 11125), (0, 62500)], [(0, 11125), (0, 125000)], [(0, 62500)]] pa pb := by
        simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 2321863884), (35576890959, 0), (0, 153320590230), (240039258152, 0), (0, 154635226000), (81222000000, 0)], [(22619075304, 0), (0, 349732535102), (1523598421240, 0), (0, 2403447723424), (1435130512000, 0), (0, 581264000000)], [(0, 57551352000), (935189426000, 0), (0, 4105124970000), (6397026512000, 0), (0, 3181472000000), (576000000000, 0)], [(32544000000, 0), (0, 557072000000), (2311790000000, 0), (0, 3093264000000), (576000000000, 0)]]) pa pb =
          PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
            (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 4), (53, 0), (0, 98)], [(24, 0), (0, 306), (576, 0)]] [[(580465971, 0), (0, 2073600624), (1180737000, 0), (0, 339000000)], [(0, 2171973000), (7587737000, 0), (0, 3822000000), (1000000000, 0)], [(1356000000, 0), (0, 4339000000), (1000000000, 0)]]))
            (PS1D_PolyReflect.scale2 8000 (PS1D_PolyReflect.mul2 [[(0, 0), (12, 0), (0, 59), (96, 0)], [(0, 0), (0, 76), (358, 0), (0, 576)]] [[(36273, 0), (0, 11125), (0, 62500)], [(0, 11125), (0, 125000)], [(0, 62500)]]))) pa pb :=
        PS1D_PolyReflect.eval2_eq rfl pa pb
      simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
      rw [← hA, ← hB, ← hC, ← hD] at halg
      have hfact : f1_1 * (DF * (1 - 6 * pa) * ((1 - pb) * pb) * (ca + cb)) = (((1 / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) + ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * (1 - 6 * pa)) * (((ca * cb / (ca + cb)) * (ca + cb)) * (Fx * DF)) - (4 * (1 - 6 * pa) * ((1 - pb) * pb) - 2 * ((pa / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * (1 - 6 * pa)) * (DF * (ca + cb)) := by
        dsimp only [f1_1]; ring
      exact PS1D_Wave3B_Dispatch.combine_sub_pos (Ktot := (1250000000 : ℝ)) hfact halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
    have hcomb : 0 < (67 / 10 - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km1_lh_r1_comb (pa := pa) (pb := pb) (by linarith) (by linarith) (by linarith) (by linarith)
      have hA : (10 : ℝ) * ((67 / 10 - 4) * 2 * (1 - 6 * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (((1 / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) + ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * (1 - 6 * pa))) = PS1D_PolyReflect.eval2 [[(0, 52), (743, 0), (0, 1328)], [(312, 0), (0, 4302), (7812, 0)]] pa pb := by
        rw [hba_m, hbb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hB : (625000000 : ℝ) * (((ca * cb / (ca + cb)) * (ca + cb)) * (Fx * DF)) = PS1D_PolyReflect.eval2 [[(580465971, 0), (0, 2073600624), (1180737000, 0), (0, 339000000)], [(0, 2171973000), (7587737000, 0), (0, 3822000000), (1000000000, 0)], [(1356000000, 0), (0, 4339000000), (1000000000, 0)]] pa pb := by
        rw [hcab_m, hFx_m]; simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hC : (40 : ℝ) * ((67 / 10 - 4) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) * (1 - 6 * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (4 * (1 - 6 * pa) * ((1 - pb) * pb) - 2 * ((pa / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * (1 - 6 * pa))) = PS1D_PolyReflect.eval2 [[(0, 0), (1029, 0), (0, 3527), (5019, 0), (27, 0)], [(0, 0), (0, 6544), (21478, 0), (0, 30060), (0, 162)], [(0, 0), (945, 0), (0, 621), (0, 324)], [(0, 0), (162, 0), (0, 162)]] pa pb := by
        rw [hqa_m, hqb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hD : (78125 : ℝ) * (DF * (ca + cb)) = PS1D_PolyReflect.eval2 [[(36273, 0), (0, 11125), (0, 62500)], [(0, 11125), (0, 125000)], [(0, 62500)]] pa pb := by
        simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 30184230492), (464463614901, 0), (0, 2094177405120), (3334698095672, 0), (0, 2151056728000), (1078167750000, 0), (3375000000, 0)], [(294047978952, 0), (0, 4654829990930), (21019459990900, 0), (0, 33281986374688), (19783929646000, 0), (0, 7730622500000), (0, 20250000000)], [(0, 748167576000), (12858802820000, 0), (0, 57411918834000), (87990690098000, 0), (0, 43087527500000), (7731000000000, 0)], [(423072000000, 0), (0, 7996006202000), (32493989702000, 0), (0, 42101581500000), (7690500000000, 0)], [(0, 0), (121729500000, 0), (0, 40729500000), (0, 81000000000)], [(0, 0), (20250000000, 0), (0, 20250000000)]]) pa pb =
          PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
            (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 52), (743, 0), (0, 1328)], [(312, 0), (0, 4302), (7812, 0)]] [[(580465971, 0), (0, 2073600624), (1180737000, 0), (0, 339000000)], [(0, 2171973000), (7587737000, 0), (0, 3822000000), (1000000000, 0)], [(1356000000, 0), (0, 4339000000), (1000000000, 0)]]))
            (PS1D_PolyReflect.scale2 2000 (PS1D_PolyReflect.mul2 [[(0, 0), (1029, 0), (0, 3527), (5019, 0), (27, 0)], [(0, 0), (0, 6544), (21478, 0), (0, 30060), (0, 162)], [(0, 0), (945, 0), (0, 621), (0, 324)], [(0, 0), (162, 0), (0, 162)]] [[(36273, 0), (0, 11125), (0, 62500)], [(0, 11125), (0, 125000)], [(0, 62500)]]))) pa pb :=
        PS1D_PolyReflect.eval2_eq rfl pa pb
      simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
      rw [← hA, ← hB, ← hC, ← hD] at halg
      have hfact : ((67 / 10 - 4) * f1_0 + (4 - 7 / 5) * f1_1) * (DF * (1 - 6 * pa) * ((1 - pb) * pb) * (ca + cb)) = ((67 / 10 - 4) * 2 * (1 - 6 * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (((1 / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) + ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * (1 - 6 * pa))) * (((ca * cb / (ca + cb)) * (ca + cb)) * (Fx * DF)) - ((67 / 10 - 4) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) * (1 - 6 * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (4 * (1 - 6 * pa) * ((1 - pb) * pb) - 2 * ((pa / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * (1 - 6 * pa))) * (DF * (ca + cb)) := by
        dsimp only [f1_0, f1_1]; ring
      exact PS1D_Wave3B_Dispatch.combine_sub_pos (Ktot := (6250000000 : ℝ)) hfact halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
    have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
    linarith only [hpos, hmain]
  · let f1_0 : ℝ := (ca + cb) / 2 * Fx - (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6)
    let f1_1 : ℝ := (ca * (1 / (1 - 6 * pa)) + cb * (qMinM 8 pb / pb)) / 2 * Fx - (4 - 2 * (pa / (1 - 6 * pa)) - (qMinM 8 pb))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((ca * (qhat_a / pa) + cb * (qhat_b / pb)) / 2 * Fx) -
          ((1 - lam) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) +
           lam * (4 - 2 * (pa / (1 - 6 * pa)) - (qMinM 8 pb))) := by
        rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
      rw [← hqa_eq, ← hqb_eq] at hrew
      dsimp only [ca, cb, Fx, DF, PJ] at hrew; linarith only [h_rc, hQ_R1, hrew]
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km1_lh_rc_f11 (pa := pa) (pb := pb) (by linarith) (by linarith) (by linarith) (by linarith)
      have hA : (2000 : ℝ) * ((ca * ((1 / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) + cb * ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * (1 - 6 * pa)) / 2) = PS1D_PolyReflect.eval2 [[(0, 1356), (21967, 0), (0, 84222), (96000, 0)], [(8136, 0), (0, 129734), (503264, 0), (0, 576000)]] pa pb := by
        rw [hba_m, hbb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hB : (2500 : ℝ) * (Fx * DF) = PS1D_PolyReflect.eval2 [[(5051, 0), (0, 3144), (1000, 0)], [(0, 4000), (1000, 0)]] pa pb := by
        rw [hFx_m]; simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hC : (2 : ℝ) * (4 * (1 - 6 * pa) * ((1 - pb) * pb) - 2 * ((pa / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * (1 - 6 * pa)) = PS1D_PolyReflect.eval2 [[(0, 0), (12, 0), (0, 59), (96, 0)], [(0, 0), (0, 76), (358, 0), (0, 576)]] pa pb := by
        rw [hqa_m, hqb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hD : (625 : ℝ) * DF = PS1D_PolyReflect.eval2 [[(214, 0), (250, 0)], [(250, 0)]] pa pb := by
        simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 6849156), (104946581, 0), (0, 457321570), (748480968, 0), (0, 482046000), (96000000, 0)], [(46518936, 0), (0, 717034018), (3145413160, 0), (0, 5050538016), (2986208000, 0), (0, 576000000)], [(0, 32544000), (603072000, 0), (0, 2500790000), (3383264000, 0), (0, 576000000)]]) pa pb =
          PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
            (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 1356), (21967, 0), (0, 84222), (96000, 0)], [(8136, 0), (0, 129734), (503264, 0), (0, 576000)]] [[(5051, 0), (0, 3144), (1000, 0)], [(0, 4000), (1000, 0)]]))
            (PS1D_PolyReflect.scale2 4000 (PS1D_PolyReflect.mul2 [[(0, 0), (12, 0), (0, 59), (96, 0)], [(0, 0), (0, 76), (358, 0), (0, 576)]] [[(214, 0), (250, 0)], [(250, 0)]]))) pa pb :=
        PS1D_PolyReflect.eval2_eq rfl pa pb
      simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
      rw [← hA, ← hB, ← hC, ← hD] at halg
      have hfact : f1_1 * (DF * (1 - 6 * pa) * ((1 - pb) * pb)) = ((ca * ((1 / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) + cb * ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * (1 - 6 * pa)) / 2) * (Fx * DF) - (4 * (1 - 6 * pa) * ((1 - pb) * pb) - 2 * ((pa / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * (1 - 6 * pa)) * DF := by
        dsimp only [f1_1]; ring
      exact PS1D_Wave3B_Dispatch.combine_sub_pos (Ktot := (5000000 : ℝ)) hfact halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos)
    have hcomb : 0 < (67 / 10 - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km1_lh_rc_comb (pa := pa) (pb := pb) (by linarith) (by linarith) (by linarith) (by linarith)
      have hA : (10000 : ℝ) * (((67 / 10 - 4) * (ca + cb) * (1 - 6 * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (ca * ((1 / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) + cb * ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * (1 - 6 * pa))) / 2) = PS1D_PolyReflect.eval2 [[(0, 17628), (303877, 0), (0, 1140192), (1275000, 0)], [(105768, 0), (0, 1823378), (6841268, 0), (0, 7650000)], [(0, 0), (162000, 0), (0, 162000)]] pa pb := by
        rw [hba_m, hbb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hB : (2500 : ℝ) * (Fx * DF) = PS1D_PolyReflect.eval2 [[(5051, 0), (0, 3144), (1000, 0)], [(0, 4000), (1000, 0)]] pa pb := by
        rw [hFx_m]; simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hC : (40 : ℝ) * ((67 / 10 - 4) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) * (1 - 6 * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (4 * (1 - 6 * pa) * ((1 - pb) * pb) - 2 * ((pa / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * (1 - 6 * pa))) = PS1D_PolyReflect.eval2 [[(0, 0), (1029, 0), (0, 3527), (5019, 0), (27, 0)], [(0, 0), (0, 6544), (21478, 0), (0, 30060), (0, 162)], [(0, 0), (945, 0), (0, 621), (0, 324)], [(0, 0), (162, 0), (0, 162)]] pa pb := by
        rw [hqa_m, hqb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hD : (625 : ℝ) * DF = PS1D_PolyReflect.eval2 [[(214, 0), (250, 0)], [(250, 0)]] pa pb := by
        simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 89039028), (1370099159, 0), (0, 6234599080), (10136349648, 0), (0, 6409320000), (1268250000, 0)], [(604746168, 0), (0, 9632386870), (43179816100, 0), (0, 68404076592), (39710786000, 0), (0, 7609500000)], [(0, 423072000), (9651312000, 0), (0, 35988896000), (45852182000, 0), (0, 7690500000)], [(0, 0), (0, 918918000), (959418000, 0), (0, 40500000)], [(0, 0), (0, 40500000), (40500000, 0)]]) pa pb =
          PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
            (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 17628), (303877, 0), (0, 1140192), (1275000, 0)], [(105768, 0), (0, 1823378), (6841268, 0), (0, 7650000)], [(0, 0), (162000, 0), (0, 162000)]] [[(5051, 0), (0, 3144), (1000, 0)], [(0, 4000), (1000, 0)]]))
            (PS1D_PolyReflect.scale2 1000 (PS1D_PolyReflect.mul2 [[(0, 0), (1029, 0), (0, 3527), (5019, 0), (27, 0)], [(0, 0), (0, 6544), (21478, 0), (0, 30060), (0, 162)], [(0, 0), (945, 0), (0, 621), (0, 324)], [(0, 0), (162, 0), (0, 162)]] [[(214, 0), (250, 0)], [(250, 0)]]))) pa pb :=
        PS1D_PolyReflect.eval2_eq rfl pa pb
      simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
      rw [← hA, ← hB, ← hC, ← hD] at halg
      have hfact : ((67 / 10 - 4) * f1_0 + (4 - 7 / 5) * f1_1) * (DF * (1 - 6 * pa) * ((1 - pb) * pb)) = (((67 / 10 - 4) * (ca + cb) * (1 - 6 * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (ca * ((1 / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) + cb * ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * (1 - 6 * pa))) / 2) * (Fx * DF) - ((67 / 10 - 4) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) * (1 - 6 * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (4 * (1 - 6 * pa) * ((1 - pb) * pb) - 2 * ((pa / (1 - 6 * pa)) * (1 - 6 * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * (1 - 6 * pa))) * DF := by
        dsimp only [f1_0, f1_1]; ring
      exact PS1D_Wave3B_Dispatch.combine_sub_pos (Ktot := (25000000 : ℝ)) hfact halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos)
    have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
    linarith only [hpos, hmain]

end MathStudio.PS1D_ColumnN3_Exact
