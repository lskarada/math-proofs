import MathStudio.Solutions.PS1D_Part7a2_hl

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

set_option maxHeartbeats 1600000 in
lemma lemma8_d7_km1_rest_hh {lam pa pb qhat_a qhat_b Q A B : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ 67 / 10) (hPhi_ge : (4 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 161 / 1000) (hpb_pos : 0 < pb) (hpb_hi : pb ≤ 161 / 1000)
    (hpa_lo : 1 / 8 < pa) (hpb_lo : 1 / 8 < pb)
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
  have h1b_pos : 0 < 1 - pb := by linarith
  have h1b_ne : 1 - pb ≠ 0 := ne_of_gt h1b_pos
  have hDb_pos : 0 < (1 - pb) * pb := mul_pos h1b_pos hpb_pos
  have hqb_eq : qtM 8 pb = qMinM 8 pb := qtM_eq_hi (m := 8) (by omega) (by omega) (by norm_num; linarith) (by linarith)
  have hbb_eq : qtM 8 pb / pb = qMinM 8 pb / pb := by rw [hqb_eq]
  have hba_lin : qhat_a / pa = (1 - lam) + lam * (qMinM 8 pa / pa) := by
    rw [← hba_eq, hqa_def]; exact lemma8_qhat_div (ne_of_gt hpa_pos)
  have hbb_lin : qhat_b / pb = (1 - lam) + lam * (qMinM 8 pb / pb) := by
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
    let f1_1 : ℝ := (qMinM 8 pa / pa + qMinM 8 pb / pb) * (ca * cb / (ca + cb)) * Fx - (4 - 2 * (qMinM 8 pa) - (qMinM 8 pb))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((qhat_a / pa + qhat_b / pb) * (ca * cb / (ca + cb)) * Fx) -
          ((1 - lam) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) +
           lam * (4 - 2 * (qMinM 8 pa) - (qMinM 8 pb))) := by
        rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
      rw [← hqa_eq, ← hqb_eq] at hrew
      dsimp only [ca, cb, Fx, DF, PJ] at hrew; linarith only [h_r1, hQ_R1, hrew]
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km1_hh_r1_f11 (pa := pa) (pb := pb) (by linarith) (by linarith) (by linarith) (by linarith)
      have hA : (2 : ℝ) * (((qMinM 8 pa / pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) + ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * ((1 - pa) * pa)) = PS1D_PolyReflect.eval2 [[(0, 0), (0, 4), (4, 0)], [(0, 4), (102, 0), (0, 147)], [(4, 0), (0, 147), (192, 0)]] pa pb := by
        rw [hba_m, hbb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hB : (625000000 : ℝ) * (((ca * cb / (ca + cb)) * (ca + cb)) * (Fx * DF)) = PS1D_PolyReflect.eval2 [[(580465971, 0), (0, 2073600624), (1180737000, 0), (0, 339000000)], [(0, 2171973000), (7587737000, 0), (0, 3822000000), (1000000000, 0)], [(1356000000, 0), (0, 4339000000), (1000000000, 0)]] pa pb := by
        rw [hcab_m, hFx_m]; simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hC : (2 : ℝ) * (4 * ((1 - pa) * pa) * ((1 - pb) * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * ((1 - pa) * pa)) = PS1D_PolyReflect.eval2 [[], [(0, 0), (20, 0), (0, 67), (96, 0)], [(0, 0), (0, 114), (161, 0), (0, 96)], [(0, 0), (192, 0), (0, 192)]] pa pb := by
        rw [hqa_m, hqb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hD : (78125 : ℝ) * (DF * (ca + cb)) = PS1D_PolyReflect.eval2 [[(36273, 0), (0, 11125), (0, 62500)], [(0, 11125), (0, 125000)], [(0, 62500)]] pa pb := by
        simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 0), (0, 2321863884), (10616266380, 0), (0, 13017350496), (6078948000, 0), (0, 1356000000)], [(0, 2321863884), (70386143538, 0), (0, 319375221385), (448428749728, 0), (0, 252390339000), (101833000000, 0)], [(11009755884, 0), (0, 316078118233), (1509460287160, 0), (0, 2176922333808), (1112324504000, 0), (0, 260088000000)], [(0, 14111892000), (449437651000, 0), (0, 2253981827000), (3041880504000, 0), (0, 1219824000000), (192000000000, 0)], [(5424000000, 0), (0, 256600000000), (1157597000000, 0), (0, 1220088000000), (192000000000, 0)], [(0, 0), (96000000000, 0), (0, 96000000000)]]) pa pb =
          PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
            (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 0), (0, 4), (4, 0)], [(0, 4), (102, 0), (0, 147)], [(4, 0), (0, 147), (192, 0)]] [[(580465971, 0), (0, 2073600624), (1180737000, 0), (0, 339000000)], [(0, 2171973000), (7587737000, 0), (0, 3822000000), (1000000000, 0)], [(1356000000, 0), (0, 4339000000), (1000000000, 0)]]))
            (PS1D_PolyReflect.scale2 8000 (PS1D_PolyReflect.mul2 [[], [(0, 0), (20, 0), (0, 67), (96, 0)], [(0, 0), (0, 114), (161, 0), (0, 96)], [(0, 0), (192, 0), (0, 192)]] [[(36273, 0), (0, 11125), (0, 62500)], [(0, 11125), (0, 125000)], [(0, 62500)]]))) pa pb :=
        PS1D_PolyReflect.eval2_eq rfl pa pb
      simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
      rw [← hA, ← hB, ← hC, ← hD] at halg
      have hfact : f1_1 * (DF * ((1 - pa) * pa) * ((1 - pb) * pb) * (ca + cb)) = (((qMinM 8 pa / pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) + ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * ((1 - pa) * pa)) * (((ca * cb / (ca + cb)) * (ca + cb)) * (Fx * DF)) - (4 * ((1 - pa) * pa) * ((1 - pb) * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * ((1 - pa) * pa)) * (DF * (ca + cb)) := by
        dsimp only [f1_1]; ring
      exact PS1D_Wave3B_Dispatch.combine_sub_pos (Ktot := (1250000000 : ℝ)) hfact halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
    have hcomb : 0 < (67 / 10 - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km1_hh_r1_comb (pa := pa) (pb := pb) (by linarith) (by linarith) (by linarith) (by linarith)
      have hA : (10 : ℝ) * ((67 / 10 - 4) * 2 * ((1 - pa) * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (((qMinM 8 pa / pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) + ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * ((1 - pa) * pa))) = PS1D_PolyReflect.eval2 [[(0, 0), (0, 52), (52, 0)], [(0, 52), (1380, 0), (0, 1965)], [(52, 0), (0, 1965), (2550, 0)]] pa pb := by
        rw [hba_m, hbb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hB : (625000000 : ℝ) * (((ca * cb / (ca + cb)) * (ca + cb)) * (Fx * DF)) = PS1D_PolyReflect.eval2 [[(580465971, 0), (0, 2073600624), (1180737000, 0), (0, 339000000)], [(0, 2171973000), (7587737000, 0), (0, 3822000000), (1000000000, 0)], [(1356000000, 0), (0, 4339000000), (1000000000, 0)]] pa pb := by
        rw [hcab_m, hFx_m]; simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hC : (40 : ℝ) * ((67 / 10 - 4) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) * ((1 - pa) * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (4 * ((1 - pa) * pa) * ((1 - pb) * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * ((1 - pa) * pa))) = PS1D_PolyReflect.eval2 [[], [(0, 0), (1445, 0), (0, 3943), (5019, 0), (27, 0)], [(0, 0), (0, 6495), (8939, 0), (0, 4965), (0, 27)], [(0, 0), (10119, 0), (0, 10065), (0, 54)], [(0, 0), (27, 0), (0, 27)]] pa pb := by
        rw [hqa_m, hqb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hD : (78125 : ℝ) * (DF * (ca + cb)) = PS1D_PolyReflect.eval2 [[(36273, 0), (0, 11125), (0, 62500)], [(0, 11125), (0, 125000)], [(0, 62500)]] pa pb := by
        simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 0), (0, 30184230492), (138011462940, 0), (0, 169225556448), (79026324000, 0), (0, 17628000000)], [(0, 30184230492), (916983898428, 0), (0, 4252887610135), (6043761486160, 0), (0, 3421873197000), (1346110750000, 0), (3375000000, 0)], [(143126826492, 0), (0, 4207502409463), (20330615587210, 0), (0, 29266217611200), (14883457592000, 0), (0, 3443925750000), (0, 3375000000)], [(0, 183454596000), (6061415545000, 0), (0, 30313947365000), (40613594334000, 0), (0, 16173902250000), (2536500000000, 0)], [(70512000000, 0), (0, 3478853992000), (15461673242000, 0), (0, 16164752250000), (2529750000000, 0)], [(0, 0), (1265475750000, 0), (0, 1251975750000), (0, 13500000000)], [(0, 0), (3375000000, 0), (0, 3375000000)]]) pa pb =
          PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
            (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 0), (0, 52), (52, 0)], [(0, 52), (1380, 0), (0, 1965)], [(52, 0), (0, 1965), (2550, 0)]] [[(580465971, 0), (0, 2073600624), (1180737000, 0), (0, 339000000)], [(0, 2171973000), (7587737000, 0), (0, 3822000000), (1000000000, 0)], [(1356000000, 0), (0, 4339000000), (1000000000, 0)]]))
            (PS1D_PolyReflect.scale2 2000 (PS1D_PolyReflect.mul2 [[], [(0, 0), (1445, 0), (0, 3943), (5019, 0), (27, 0)], [(0, 0), (0, 6495), (8939, 0), (0, 4965), (0, 27)], [(0, 0), (10119, 0), (0, 10065), (0, 54)], [(0, 0), (27, 0), (0, 27)]] [[(36273, 0), (0, 11125), (0, 62500)], [(0, 11125), (0, 125000)], [(0, 62500)]]))) pa pb :=
        PS1D_PolyReflect.eval2_eq rfl pa pb
      simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
      rw [← hA, ← hB, ← hC, ← hD] at halg
      have hfact : ((67 / 10 - 4) * f1_0 + (4 - 7 / 5) * f1_1) * (DF * ((1 - pa) * pa) * ((1 - pb) * pb) * (ca + cb)) = ((67 / 10 - 4) * 2 * ((1 - pa) * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (((qMinM 8 pa / pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) + ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * ((1 - pa) * pa))) * (((ca * cb / (ca + cb)) * (ca + cb)) * (Fx * DF)) - ((67 / 10 - 4) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) * ((1 - pa) * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (4 * ((1 - pa) * pa) * ((1 - pb) * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * ((1 - pa) * pa))) * (DF * (ca + cb)) := by
        dsimp only [f1_0, f1_1]; ring
      exact PS1D_Wave3B_Dispatch.combine_sub_pos (Ktot := (6250000000 : ℝ)) hfact halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
    have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
    linarith only [hpos, hmain]
  · let f1_0 : ℝ := (ca + cb) / 2 * Fx - (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6)
    let f1_1 : ℝ := (ca * (qMinM 8 pa / pa) + cb * (qMinM 8 pb / pb)) / 2 * Fx - (4 - 2 * (qMinM 8 pa) - (qMinM 8 pb))
    have hmain : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
      have hrew : (1 - lam) * f1_0 + lam * f1_1 =
          ((ca * (qhat_a / pa) + cb * (qhat_b / pb)) / 2 * Fx) -
          ((1 - lam) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) +
           lam * (4 - 2 * (qMinM 8 pa) - (qMinM 8 pb))) := by
        rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
      rw [← hqa_eq, ← hqb_eq] at hrew
      dsimp only [ca, cb, Fx, DF, PJ] at hrew; linarith only [h_rc, hQ_R1, hrew]
    have hf11 : 0 < f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km1_hh_rc_f11 (pa := pa) (pb := pb) (by linarith) (by linarith) (by linarith) (by linarith)
      have hA : (2000 : ℝ) * ((ca * ((qMinM 8 pa / pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) + cb * ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * ((1 - pa) * pa)) / 2) = PS1D_PolyReflect.eval2 [[(0, 0), (0, 1356), (1356, 0)], [(0, 1356), (42578, 0), (0, 104833), (96000, 0)], [(1356, 0), (0, 104833), (167088, 0), (0, 96000)], [(0, 0), (96000, 0), (0, 96000)]] pa pb := by
        rw [hba_m, hbb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hB : (2500 : ℝ) * (Fx * DF) = PS1D_PolyReflect.eval2 [[(5051, 0), (0, 3144), (1000, 0)], [(0, 4000), (1000, 0)]] pa pb := by
        rw [hFx_m]; simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hC : (2 : ℝ) * (4 * ((1 - pa) * pa) * ((1 - pb) * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * ((1 - pa) * pa)) = PS1D_PolyReflect.eval2 [[], [(0, 0), (20, 0), (0, 67), (96, 0)], [(0, 0), (0, 114), (161, 0), (0, 96)], [(0, 0), (192, 0), (0, 192)]] pa pb := by
        rw [hqa_m, hqb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hD : (625 : ℝ) * DF = PS1D_PolyReflect.eval2 [[(214, 0), (250, 0)], [(250, 0)]] pa pb := by
        simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 0), (0, 6849156), (11112420, 0), (0, 5619264), (1356000, 0)], [(0, 6849156), (207628742, 0), (0, 634160715), (843248952, 0), (0, 502657000), (96000000, 0)], [(12273156, 0), (0, 627858747), (1680006440, 0), (0, 1778710672), (660912000, 0), (0, 96000000)], [(0, 5424000), (855232000, 0), (0, 1748553000), (1236912000, 0), (0, 192000000)], [(0, 0), (0, 576000000), (672000000, 0), (0, 96000000)]]) pa pb =
          PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
            (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 0), (0, 1356), (1356, 0)], [(0, 1356), (42578, 0), (0, 104833), (96000, 0)], [(1356, 0), (0, 104833), (167088, 0), (0, 96000)], [(0, 0), (96000, 0), (0, 96000)]] [[(5051, 0), (0, 3144), (1000, 0)], [(0, 4000), (1000, 0)]]))
            (PS1D_PolyReflect.scale2 4000 (PS1D_PolyReflect.mul2 [[], [(0, 0), (20, 0), (0, 67), (96, 0)], [(0, 0), (0, 114), (161, 0), (0, 96)], [(0, 0), (192, 0), (0, 192)]] [[(214, 0), (250, 0)], [(250, 0)]]))) pa pb :=
        PS1D_PolyReflect.eval2_eq rfl pa pb
      simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
      rw [← hA, ← hB, ← hC, ← hD] at halg
      have hfact : f1_1 * (DF * ((1 - pa) * pa) * ((1 - pb) * pb)) = ((ca * ((qMinM 8 pa / pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) + cb * ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * ((1 - pa) * pa)) / 2) * (Fx * DF) - (4 * ((1 - pa) * pa) * ((1 - pb) * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * ((1 - pa) * pa)) * DF := by
        dsimp only [f1_1]; ring
      exact PS1D_Wave3B_Dispatch.combine_sub_pos (Ktot := (5000000 : ℝ)) hfact halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos)
    have hcomb : 0 < (67 / 10 - 4) * f1_0 + (4 - 7 / 5) * f1_1 := by
      have hc := PS1D_Wave3B_Certs.cert_d7_km1_hh_rc_comb (pa := pa) (pb := pb) (by linarith) (by linarith) (by linarith) (by linarith)
      have hA : (10000 : ℝ) * (((67 / 10 - 4) * (ca + cb) * ((1 - pa) * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (ca * ((qMinM 8 pa / pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) + cb * ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * ((1 - pa) * pa))) / 2) = PS1D_PolyReflect.eval2 [[(0, 0), (0, 17628), (17628, 0)], [(0, 17628), (571820, 0), (0, 1408135), (1275000, 0)], [(17628, 0), (0, 1408135), (2244450, 0), (0, 1275000)], [(0, 0), (1275000, 0), (0, 1275000)]] pa pb := by
        rw [hba_m, hbb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hB : (2500 : ℝ) * (Fx * DF) = PS1D_PolyReflect.eval2 [[(5051, 0), (0, 3144), (1000, 0)], [(0, 4000), (1000, 0)]] pa pb := by
        rw [hFx_m]; simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hC : (40 : ℝ) * ((67 / 10 - 4) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) * ((1 - pa) * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (4 * ((1 - pa) * pa) * ((1 - pb) * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * ((1 - pa) * pa))) = PS1D_PolyReflect.eval2 [[], [(0, 0), (1445, 0), (0, 3943), (5019, 0), (27, 0)], [(0, 0), (0, 6495), (8939, 0), (0, 4965), (0, 27)], [(0, 0), (10119, 0), (0, 10065), (0, 54)], [(0, 0), (27, 0), (0, 27)]] pa pb := by
        rw [hqa_m, hqb_m]; simp only [ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have hD : (625 : ℝ) * DF = PS1D_PolyReflect.eval2 [[(214, 0), (250, 0)], [(250, 0)]] pa pb := by
        simp only [DF, ca, cb, PJ, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
      have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 0), (0, 89039028), (144461460, 0), (0, 73050432), (17628000, 0)], [(0, 89039028), (2704967252, 0), (0, 8533507965), (11368333440, 0), (0, 6677263000), (1268250000, 0)], [(159551028, 0), (0, 8444140317), (22682435390, 0), (0, 23839835800), (8768328000, 0), (0, 1268250000)], [(0, 70512000), (11548477000, 0), (0, 23445150000), (16397106000, 0), (0, 2529750000)], [(0, 0), (0, 7635528000), (8890278000, 0), (0, 1254750000)], [(0, 0), (0, 6750000), (6750000, 0)]]) pa pb =
          PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
            (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 0), (0, 17628), (17628, 0)], [(0, 17628), (571820, 0), (0, 1408135), (1275000, 0)], [(17628, 0), (0, 1408135), (2244450, 0), (0, 1275000)], [(0, 0), (1275000, 0), (0, 1275000)]] [[(5051, 0), (0, 3144), (1000, 0)], [(0, 4000), (1000, 0)]]))
            (PS1D_PolyReflect.scale2 1000 (PS1D_PolyReflect.mul2 [[], [(0, 0), (1445, 0), (0, 3943), (5019, 0), (27, 0)], [(0, 0), (0, 6495), (8939, 0), (0, 4965), (0, 27)], [(0, 0), (10119, 0), (0, 10065), (0, 54)], [(0, 0), (27, 0), (0, 27)]] [[(214, 0), (250, 0)], [(250, 0)]]))) pa pb :=
        PS1D_PolyReflect.eval2_eq rfl pa pb
      simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
      rw [← hA, ← hB, ← hC, ← hD] at halg
      have hfact : ((67 / 10 - 4) * f1_0 + (4 - 7 / 5) * f1_1) * (DF * ((1 - pa) * pa) * ((1 - pb) * pb)) = (((67 / 10 - 4) * (ca + cb) * ((1 - pa) * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (ca * ((qMinM 8 pa / pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) + cb * ((qMinM 8 pb / pb) * ((1 - pb) * pb)) * ((1 - pa) * pa))) / 2) * (Fx * DF) - ((67 / 10 - 4) * (4 - 2 * pa - pb - (3 / 2 : ℝ) * PJ ^ 2 / 6) * ((1 - pa) * pa) * ((1 - pb) * pb) + (4 - 7 / 5) * (4 * ((1 - pa) * pa) * ((1 - pb) * pb) - 2 * ((qMinM 8 pa) * ((1 - pa) * pa)) * ((1 - pb) * pb) - ((qMinM 8 pb) * ((1 - pb) * pb)) * ((1 - pa) * pa))) * DF := by
        dsimp only [f1_0, f1_1]; ring
      exact PS1D_Wave3B_Dispatch.combine_sub_pos (Ktot := (25000000 : ℝ)) hfact halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos)
    have hpos := lemma8_comb_pos hlam0 hlam1 hA_le hB_le (by norm_num) hPhi_ge hf11 hcomb
    linarith only [hpos, hmain]

lemma lemma8_d7_km1_rest {lam pa pb qhat_a qhat_b Q A B : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA_le : A ≤ 7 / 5) (hB_le : B ≤ 67 / 10) (hPhi_ge : (4 : ℝ) ≤ (1 - lam) * A + lam * B)
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 161 / 1000) (hpb_pos : 0 < pb) (hpb_hi : pb ≤ 161 / 1000)
    (hnot_ll : 1 / 8 < pa ∨ 1 / 8 < pb)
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
  by_cases hpa_lo : pa ≤ 1 / 8
  · exact lemma8_d7_km1_rest_lh hlam0 hlam1 hA_le hB_le hPhi_ge hpa_pos hpa_hi hpb_pos hpb_hi hpa_lo (hnot_ll.resolve_left (not_lt.mpr hpa_lo)) hqa_def hqb_def hQ_R1 h_or
  · push_neg at hpa_lo
    by_cases hpb_lo : pb ≤ 1 / 8
    · exact lemma8_d7_km1_rest_hl hlam0 hlam1 hA_le hB_le hPhi_ge hpa_pos hpa_hi hpb_pos hpb_hi hpa_lo hpb_lo hqa_def hqb_def hQ_R1 h_or
    · push_neg at hpb_lo
      exact lemma8_d7_km1_rest_hh hlam0 hlam1 hA_le hB_le hPhi_ge hpa_pos hpa_hi hpb_pos hpb_hi hpa_lo hpb_lo hqa_def hqb_def hQ_R1 h_or

end MathStudio.PS1D_ColumnN3_Exact
