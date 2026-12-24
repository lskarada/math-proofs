import MathStudio.Solutions.PS1D_Part7a2_lh

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

set_option maxHeartbeats 1600000 in
lemma lemma8_d7_km1_rest_hl {lam pa pb qhat_a qhat_b Q A B : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ 67 / 10) (hPhi_ge : (4 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 161 / 1000) (hpb_pos : 0 < pb) (hpb_hi : pb ≤ 161 / 1000)
    (hpa_lo : 1 / 8 < pa) (hpb_lo : pb ≤ 1 / 8)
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
  have h1a_pos : 0 < 1 - pa := by linarith
  have h1a_ne : 1 - pa ≠ 0 := ne_of_gt h1a_pos
  have hDa_pos : 0 < (1 - pa) * pa := mul_pos h1a_pos hpa_pos
  have hqa_eq : qtM 8 pa = qMinM 8 pa := qtM_eq_hi (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith)
  have hba_eq : qtM 8 pa / pa = qMinM 8 pa / pa := by rw [hqa_eq]
  have hDb_pos : 0 < 1 - 6 * pb := by linarith
  have hDb_ne : 1 - 6 * pb ≠ 0 := ne_of_gt hDb_pos
  have hqb_eq : qtM 8 pb = pb / (1 - 6 * pb) := qtM_eq_lo (by norm_num; linarith)
  have hbb_eq : qtM 8 pb / pb = 1 / (1 - 6 * pb) := by rw [hqb_eq]; exact lemma8_lo_bt (ne_of_gt hpb_pos)
  have hba_lin : qhat_a / pa = (1 - lam) + lam * (qMinM 8 pa / pa) := by
    rw [← hba_eq, hqa_def]; exact lemma8_qhat_div (ne_of_gt hpa_pos)
  have hbb_lin : qhat_b / pb = (1 - lam) + lam * (1 / (1 - 6 * pb)) := by
    rw [← hbb_eq, hqb_def]; exact lemma8_qhat_div (ne_of_gt hpb_pos)
  have hFx_m : Fx * DF = (1 + pb) * DF + 2 * (PJ - 161 / 1000) := by
    dsimp only [Fx]; rw [add_mul, add_mul, one_mul, div_mul_cancel₀ _ hDF_ne]; ring
  have hba_m : (qMinM 8 pa / pa) * ((1 - pa) * pa) = (((8 : ℕ) : ℝ) ^ 2 * pa * (1 - 3 * pa) + 4 * ((8 : ℕ) : ℝ) * pa + 6 * pa - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2) := lemma8_qMinM_div_mul h1a_ne (ne_of_gt hpa_pos)
  push_cast at hba_m
  have hqa_m : qMinM 8 pa * ((1 - pa) * pa) = ((((8 : ℕ) : ℝ) ^ 2 * pa * (1 - 3 * pa) + 4 * ((8 : ℕ) : ℝ) * pa + 6 * pa - 8) / ((((8 : ℕ) : ℝ) - 6) ^ 2)) * pa := by
    have hqm := lemma8_qMinM_mul (m := 8) h1a_ne
    calc qMinM 8 pa * ((1 - pa) * pa) = (qMinM 8 pa * (1 - pa)) * pa := by ring
      _ = _ := by rw [hqm]
  push_cast at hqa_m
  have hbb_m : (1 / (1 - 6 * pb)) * (1 - 6 * pb) = 1 := div_mul_cancel₀ _ hDb_ne
  have hqb_m : (pb / (1 - 6 * pb)) * (1 - 6 * pb) = pb := div_mul_cancel₀ _ hDb_ne
  rcases h_or with h_r1 | h_rc
  · have hcab_m : (ca * cb / (ca + cb)) * (ca + cb) = ca * cb := div_mul_cancel₀ _ hcab_ne
    let f1_0 : ℝ := 2 * (ca * cb / (ca + cb)) * Fx - (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6)
    let f1_1 : ℝ := (qMinM 8 pa / pa + 1 / (1 - 6 * pb)) * (ca * cb / (ca + cb)) * Fx - (4 - 2 * (qMinM 8 pa) - (pb / (1 - 6 * pb)))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((qhat_a / pa + qhat_b / pb) * (ca * cb / (ca + cb)) * Fx) -
          ((1 - lam) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) +
           lam * (4 - 2 * (qMinM 8 pa) - (pb / (1 - 6 * pb)))) := by
        rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
      rw [← hqa_eq, ← hqb_eq] at hrew
      dsimp only [ca, cb, Fx, DF, PJ] at hrew; linarith only [h_r1, hQ_R1, hrew]
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km1_hl_r1_f11 (pa := pa) (pb := pb) (by linarith) (by linarith) (by linarith) (by linarith)
      have hA : (2 : ℝ) * (((qMinM 8 pa / pa) * ((1 - pa) * pa)) * (1 - 6 * pb) + ((1 / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa)) = PS1D_PolyReflect.eval2 [[(0, 4), (24, 0)], [(53, 0), (0, 306)], [(0, 98), (576, 0)]] pa pb := by
        rw [hba_m, hbb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hB : (625000000 : ℝ) * (((ca * cb / (ca + cb)) * (ca + cb)) * (Fx * DF)) = PS1D_PolyReflect.eval2 [[(580465971, 0), (0, 2073600624), (1180737000, 0), (0, 339000000)], [(0, 2171973000), (7587737000, 0), (0, 3822000000), (1000000000, 0)], [(1356000000, 0), (0, 4339000000), (1000000000, 0)]] pa pb := by
        rw [hcab_m, hFx_m]; simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hC : (1 : ℝ) * (4 * ((1 - pa) * pa) * (1 - 6 * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * (1 - 6 * pb) - ((pb / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa)) = PS1D_PolyReflect.eval2 [[], [(8, 0), (0, 49)], [(0, 55), (331, 0)], [(96, 0), (0, 576)]] pa pb := by
        rw [hqa_m, hqb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hD : (78125 : ℝ) * (DF * (ca + cb)) = PS1D_PolyReflect.eval2 [[(36273, 0), (0, 11125), (0, 62500)], [(0, 11125), (0, 125000)], [(0, 62500)]] pa pb := by
        simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 2321863884), (22225585800, 0), (0, 54489362976), (29693688000, 0), (0, 8136000000)], [(34809644463, 0), (0, 340139688198), (893772539944, 0), (0, 524000522000), (127734000000, 0)], [(0, 144079994158), (1459621251448, 0), (0, 4036737707424), (2290858512000, 0), (0, 501264000000)], [(227216026000, 0), (0, 2388259706000), (6781298512000, 0), (0, 3181472000000), (576000000000, 0)], [(0, 170800000000), (1626750000000, 0), (0, 3749264000000), (576000000000, 0)], [(96000000000, 0), (0, 576000000000)]]) pa pb =
          PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
            (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 4), (24, 0)], [(53, 0), (0, 306)], [(0, 98), (576, 0)]] [[(580465971, 0), (0, 2073600624), (1180737000, 0), (0, 339000000)], [(0, 2171973000), (7587737000, 0), (0, 3822000000), (1000000000, 0)], [(1356000000, 0), (0, 4339000000), (1000000000, 0)]]))
            (PS1D_PolyReflect.scale2 16000 (PS1D_PolyReflect.mul2 [[], [(8, 0), (0, 49)], [(0, 55), (331, 0)], [(96, 0), (0, 576)]] [[(36273, 0), (0, 11125), (0, 62500)], [(0, 11125), (0, 125000)], [(0, 62500)]]))) pa pb :=
        PS1D_PolyReflect.eval2_eq rfl pa pb
      simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
      rw [← hA, ← hB, ← hC, ← hD] at halg
      have hfact : f1_1 * (DF * ((1 - pa) * pa) * (1 - 6 * pb) * (ca + cb)) = (((qMinM 8 pa / pa) * ((1 - pa) * pa)) * (1 - 6 * pb) + ((1 / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa)) * (((ca * cb / (ca + cb)) * (ca + cb)) * (Fx * DF)) - (4 * ((1 - pa) * pa) * (1 - 6 * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * (1 - 6 * pb) - ((pb / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa)) * (DF * (ca + cb)) := by
        dsimp only [f1_1]; ring
      exact PS1D_Wave3B_Dispatch.combine_sub_pos (Ktot := (1250000000 : ℝ)) hfact halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
    have hcomb : 0 < (67 / 10 - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km1_hl_r1_comb (pa := pa) (pb := pb) (by linarith) (by linarith) (by linarith) (by linarith)
      have hA : (10 : ℝ) * ((67 / 10 - 4) * 2 * ((1 - pa) * pa) * (1 - 6 * pb) + (4 - 7 / 5) * (((qMinM 8 pa / pa) * ((1 - pa) * pa)) * (1 - 6 * pb) + ((1 / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa))) = PS1D_PolyReflect.eval2 [[(0, 52), (312, 0)], [(743, 0), (0, 4302)], [(0, 1328), (7812, 0)]] pa pb := by
        rw [hba_m, hbb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hB : (625000000 : ℝ) * (((ca * cb / (ca + cb)) * (ca + cb)) * (Fx * DF)) = PS1D_PolyReflect.eval2 [[(580465971, 0), (0, 2073600624), (1180737000, 0), (0, 339000000)], [(0, 2171973000), (7587737000, 0), (0, 3822000000), (1000000000, 0)], [(1356000000, 0), (0, 4339000000), (1000000000, 0)]] pa pb := by
        rw [hcab_m, hFx_m]; simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hC : (40 : ℝ) * ((67 / 10 - 4) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) * ((1 - pa) * pa) * (1 - 6 * pb) + (4 - 7 / 5) * (4 * ((1 - pa) * pa) * (1 - 6 * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * (1 - 6 * pb) - ((pb / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa))) = PS1D_PolyReflect.eval2 [[], [(1237, 0), (0, 7580), (297, 0), (162, 0)], [(0, 6287), (37826, 0), (27, 0), (0, 162)], [(10119, 0), (0, 60660), (0, 324)], [(27, 0), (0, 162)]] pa pb := by
        rw [hqa_m, hqb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hD : (78125 : ℝ) * (DF * (ca + cb)) = PS1D_PolyReflect.eval2 [[(36273, 0), (0, 11125), (0, 62500)], [(0, 11125), (0, 125000)], [(0, 62500)]] pa pb := by
        simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 30184230492), (288932615400, 0), (0, 708361718688), (386017944000, 0), (0, 105768000000)], [(454489410453, 0), (0, 4532645840874), (12328459257448, 0), (0, 7528515776000), (1811107500000, 0), (20250000000, 0)], [(0, 1971526796488), (20175142485124, 0), (0, 56489542376688), (31989811146000, 0), (0, 6909997500000), (0, 20250000000)], [(3172534420000, 0), (0, 33153190202000), (93193316098000, 0), (0, 43053777500000), (7731000000000, 0)], [(0, 2363453992000), (22275932202000, 0), (0, 50393331500000), (7690500000000, 0)], [(1265475750000, 0), (0, 7579354500000), (0, 81000000000)], [(3375000000, 0), (0, 20250000000)]]) pa pb =
          PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
            (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 52), (312, 0)], [(743, 0), (0, 4302)], [(0, 1328), (7812, 0)]] [[(580465971, 0), (0, 2073600624), (1180737000, 0), (0, 339000000)], [(0, 2171973000), (7587737000, 0), (0, 3822000000), (1000000000, 0)], [(1356000000, 0), (0, 4339000000), (1000000000, 0)]]))
            (PS1D_PolyReflect.scale2 2000 (PS1D_PolyReflect.mul2 [[], [(1237, 0), (0, 7580), (297, 0), (162, 0)], [(0, 6287), (37826, 0), (27, 0), (0, 162)], [(10119, 0), (0, 60660), (0, 324)], [(27, 0), (0, 162)]] [[(36273, 0), (0, 11125), (0, 62500)], [(0, 11125), (0, 125000)], [(0, 62500)]]))) pa pb :=
        PS1D_PolyReflect.eval2_eq rfl pa pb
      simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
      rw [← hA, ← hB, ← hC, ← hD] at halg
      have hfact : ((67 / 10 - 4) * f1_0 + (4 - 7 / 5) * f1_1) * (DF * ((1 - pa) * pa) * (1 - 6 * pb) * (ca + cb)) = ((67 / 10 - 4) * 2 * ((1 - pa) * pa) * (1 - 6 * pb) + (4 - 7 / 5) * (((qMinM 8 pa / pa) * ((1 - pa) * pa)) * (1 - 6 * pb) + ((1 / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa))) * (((ca * cb / (ca + cb)) * (ca + cb)) * (Fx * DF)) - ((67 / 10 - 4) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) * ((1 - pa) * pa) * (1 - 6 * pb) + (4 - 7 / 5) * (4 * ((1 - pa) * pa) * (1 - 6 * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * (1 - 6 * pb) - ((pb / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa))) * (DF * (ca + cb)) := by
        dsimp only [f1_0, f1_1]; ring
      exact PS1D_Wave3B_Dispatch.combine_sub_pos (Ktot := (6250000000 : ℝ)) hfact halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
    have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
    linarith only [hpos, hmain]
  · let f1_0 : ℝ := (ca + cb) / 2 * Fx - (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6)
    let f1_1 : ℝ := (ca * (qMinM 8 pa / pa) + cb * (1 / (1 - 6 * pb))) / 2 * Fx - (4 - 2 * (qMinM 8 pa) - (pb / (1 - 6 * pb)))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((ca * (qhat_a / pa) + cb * (qhat_b / pb)) / 2 * Fx) -
          ((1 - lam) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) +
           lam * (4 - 2 * (qMinM 8 pa) - (pb / (1 - 6 * pb)))) := by
        rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
      rw [← hqa_eq, ← hqb_eq] at hrew
      dsimp only [ca, cb, Fx, DF, PJ] at hrew; linarith only [h_rc, hQ_R1, hrew]
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km1_hl_rc_f11 (pa := pa) (pb := pb) (by linarith) (by linarith) (by linarith) (by linarith)
      have hA : (2000 : ℝ) * ((ca * ((qMinM 8 pa / pa) * ((1 - pa) * pa)) * (1 - 6 * pb) + cb * ((1 / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa)) / 2) = PS1D_PolyReflect.eval2 [[(0, 1356), (8136, 0)], [(21967, 0), (0, 129734)], [(0, 84222), (503264, 0)], [(96000, 0), (0, 576000)]] pa pb := by
        rw [hba_m, hbb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hB : (2500 : ℝ) * (Fx * DF) = PS1D_PolyReflect.eval2 [[(5051, 0), (0, 3144), (1000, 0)], [(0, 4000), (1000, 0)]] pa pb := by
        rw [hFx_m]; simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hC : (1 : ℝ) * (4 * ((1 - pa) * pa) * (1 - 6 * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * (1 - 6 * pb) - ((pb / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa)) = PS1D_PolyReflect.eval2 [[], [(8, 0), (0, 49)], [(0, 55), (331, 0)], [(96, 0), (0, 576)]] pa pb := by
        rw [hqa_m, hqb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hD : (625 : ℝ) * DF = PS1D_PolyReflect.eval2 [[(214, 0), (250, 0)], [(250, 0)]] pa pb := by
        simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 6849156), (45358200, 0), (0, 26935584), (8136000, 0)], [(102683317, 0), (0, 690362682), (535986696, 0), (0, 129734000)], [(0, 435113322), (2989011432, 0), (0, 2458218016), (503264000, 0)], [(767432000, 0), (0, 5176366000), (3562208000, 0), (0, 576000000)], [(0, 576000000), (3552000000, 0), (0, 576000000)]]) pa pb =
          PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
            (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 1356), (8136, 0)], [(21967, 0), (0, 129734)], [(0, 84222), (503264, 0)], [(96000, 0), (0, 576000)]] [[(5051, 0), (0, 3144), (1000, 0)], [(0, 4000), (1000, 0)]]))
            (PS1D_PolyReflect.scale2 8000 (PS1D_PolyReflect.mul2 [[], [(8, 0), (0, 49)], [(0, 55), (331, 0)], [(96, 0), (0, 576)]] [[(214, 0), (250, 0)], [(250, 0)]]))) pa pb :=
        PS1D_PolyReflect.eval2_eq rfl pa pb
      simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
      rw [← hA, ← hB, ← hC, ← hD] at halg
      have hfact : f1_1 * (DF * ((1 - pa) * pa) * (1 - 6 * pb)) = ((ca * ((qMinM 8 pa / pa) * ((1 - pa) * pa)) * (1 - 6 * pb) + cb * ((1 / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa)) / 2) * (Fx * DF) - (4 * ((1 - pa) * pa) * (1 - 6 * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * (1 - 6 * pb) - ((pb / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa)) * DF := by
        dsimp only [f1_1]; ring
      exact PS1D_Wave3B_Dispatch.combine_sub_pos (Ktot := (5000000 : ℝ)) hfact halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos)
    have hcomb : 0 < (67 / 10 - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km1_hl_rc_comb (pa := pa) (pb := pb) (by linarith) (by linarith) (by linarith) (by linarith)
      have hA : (10000 : ℝ) * (((67 / 10 - 4) * (ca + cb) * ((1 - pa) * pa) * (1 - 6 * pb) + (4 - 7 / 5) * (ca * ((qMinM 8 pa / pa) * ((1 - pa) * pa)) * (1 - 6 * pb) + cb * ((1 / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa))) / 2) = PS1D_PolyReflect.eval2 [[(0, 17628), (105768, 0)], [(303877, 0), (0, 1823378), (162000, 0)], [(0, 1140192), (6841268, 0), (0, 162000)], [(1275000, 0), (0, 7650000)]] pa pb := by
        rw [hba_m, hbb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hB : (2500 : ℝ) * (Fx * DF) = PS1D_PolyReflect.eval2 [[(5051, 0), (0, 3144), (1000, 0)], [(0, 4000), (1000, 0)]] pa pb := by
        rw [hFx_m]; simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hC : (40 : ℝ) * ((67 / 10 - 4) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) * ((1 - pa) * pa) * (1 - 6 * pb) + (4 - 7 / 5) * (4 * ((1 - pa) * pa) * (1 - 6 * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * (1 - 6 * pb) - ((pb / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa))) = PS1D_PolyReflect.eval2 [[], [(1237, 0), (0, 7580), (297, 0), (162, 0)], [(0, 6287), (37826, 0), (27, 0), (0, 162)], [(10119, 0), (0, 60660), (0, 324)], [(27, 0), (0, 162)]] pa pb := by
        rw [hqa_m, hqb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hD : (625 : ℝ) * DF = PS1D_PolyReflect.eval2 [[(214, 0), (250, 0)], [(250, 0)]] pa pb := by
        simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 89039028), (589656600, 0), (0, 350162592), (105768000, 0)], [(1340676727, 0), (0, 9293101566), (8792049432, 0), (0, 2441624000), (121500000, 0)], [(0, 5938449792), (41109383316, 0), (0, 35475306592), (7500014000, 0), (0, 121500000)], [(10407077000, 0), (0, 70159024000), (48043454000, 0), (0, 7690500000)], [(0, 7635528000), (47067918000, 0), (0, 7528500000)], [(0, 6750000), (40500000, 0)]]) pa pb =
          PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
            (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 17628), (105768, 0)], [(303877, 0), (0, 1823378), (162000, 0)], [(0, 1140192), (6841268, 0), (0, 162000)], [(1275000, 0), (0, 7650000)]] [[(5051, 0), (0, 3144), (1000, 0)], [(0, 4000), (1000, 0)]]))
            (PS1D_PolyReflect.scale2 1000 (PS1D_PolyReflect.mul2 [[], [(1237, 0), (0, 7580), (297, 0), (162, 0)], [(0, 6287), (37826, 0), (27, 0), (0, 162)], [(10119, 0), (0, 60660), (0, 324)], [(27, 0), (0, 162)]] [[(214, 0), (250, 0)], [(250, 0)]]))) pa pb :=
        PS1D_PolyReflect.eval2_eq rfl pa pb
      simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
      rw [← hA, ← hB, ← hC, ← hD] at halg
      have hfact : ((67 / 10 - 4) * f1_0 + (4 - 7 / 5) * f1_1) * (DF * ((1 - pa) * pa) * (1 - 6 * pb)) = (((67 / 10 - 4) * (ca + cb) * ((1 - pa) * pa) * (1 - 6 * pb) + (4 - 7 / 5) * (ca * ((qMinM 8 pa / pa) * ((1 - pa) * pa)) * (1 - 6 * pb) + cb * ((1 / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa))) / 2) * (Fx * DF) - ((67 / 10 - 4) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) * ((1 - pa) * pa) * (1 - 6 * pb) + (4 - 7 / 5) * (4 * ((1 - pa) * pa) * (1 - 6 * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * (1 - 6 * pb) - ((pb / (1 - 6 * pb)) * (1 - 6 * pb)) * ((1 - pa) * pa))) * DF := by
        dsimp only [f1_0, f1_1]; ring
      exact PS1D_Wave3B_Dispatch.combine_sub_pos (Ktot := (25000000 : ℝ)) hfact halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos)
    have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
    linarith only [hpos, hmain]

end MathStudio.PS1D_ColumnN3_Exact
