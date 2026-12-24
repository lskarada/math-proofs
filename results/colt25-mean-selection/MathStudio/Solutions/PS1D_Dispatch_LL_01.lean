import MathStudio.Solutions.PS1D_Dispatch_LL_Base

namespace MathStudio.PS1D_Wave3B_Dispatch

lemma lemma8_ll_cell_B1_L_r1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (17 / 500 : ℝ) ≤ s) (hs_hi : s ≤ (7 / 100 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : pa ≤ s / 2)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
    (h_end : (qhat_a / pa + qhat_b / (s - pa)) * ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (1 - 2 * (s - pa) - 2 * (161 / 1000)) / ((1 - 2 * pa - 2 * (161 / 1000)) + (1 - 2 * (s - pa) - 2 * (161 / 1000)))) * (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q) : False := by
  have hDF_pos : 0 < llDF s := by dsimp only [llDF]; linarith only [hs_lo, hs_hi]
  have hDF_ne : llDF s ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * (1 - s) := by linarith only [hs_lo, hs_hi]
  have hDp0_ne : (24 - 9 * (1 - s)) ≠ 0 := ne_of_gt hDp0_pos
  have hDa_pos : (0 : ℝ) < 1 - 6 * pa := by linarith only [hpa_hi]
  have hDa_ne : (1 - 6 * pa) ≠ 0 := ne_of_gt hDa_pos
  have hDb_pos : (0 : ℝ) < 1 - 6 * (s - pa) := by linarith only [hpb_hi]
  have hDb_ne : (1 - 6 * (s - pa)) ≠ 0 := ne_of_gt hDb_pos
  have hcb_pos : 0 < llCb s pa := by dsimp only [llCb]; linarith only [hpb_hi]
  have hcb_ne : llCb s pa ≠ 0 := ne_of_gt hcb_pos
  have hcab_pos : 0 < llCa pa + llCb s pa := by dsimp only [llCa, llCb]; linarith only [hpa_hi, hpb_hi]
  have hcab_ne : llCa pa + llCb s pa ≠ 0 := ne_of_gt hcab_pos
  let f1_0 : ℝ := 2 * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2))
  let f1_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)
  let f2_0 : ℝ := 2 * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (1 - s - pa)
  let f2_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -pa/25 + 2597*s/500 + 49/250
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(98, 0), (0, 20)], [(2597, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(402, 0), (20, 0)], [(0, 2597)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_L_r1_f11 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_L_r1_f20 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have hpos : 0 < f2_0 * (llDF s * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcab_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_L_r1_f1l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h10 := ll_r1_f10_eq s pa hDF_ne hDp0_ne hcb_ne hcab_ne
    have h11 := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(3023637445500, 0), (5803680000, 0), (0, 91283693540760), (0, 48662557887600), (6363497881440000, 0), (316591934400000, 0)], [(0, 100456357801730), (81449335963460, 0), (10686976473768804, 0), (0, 12285659440204560), (0, 44543528161776000), (0, 140152239360000)], [(1045924482240267, 0), (0, 10474136478387584), (0, 12814420630689324), (86630434277472000, 0), (15666254555616000, 0), (0, 141364440000000)], [(0, 993204258007157), (18689863649249884, 0), (0, 46224293622480000), (0, 34359798360672000), (19334043414000000, 0), (34020000000000, 0)], [(0, 724004512329000), (3336297562964000, 0), (19073281714488000, 0), (0, 39742148088000000), (0, 4485537000000000)], [(0, 981356729738000), (0, 488775600072000), (26033934177000000, 0), (8816904000000000, 0)], [(848827885500000, 0), (0, 5493150063000000), (2401096500000000, 0)], [(1127747250000000, 0), (0, 6766483500000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(402, 0), (20, 0)], [(0, 2597)]] [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(98, 0), (0, 20)], [(2597, 0)]] [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (3281250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcab_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_L_r1_f2l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h20 := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have h21_raw := ll_r1_f21_raw s pa (-297 / 250 : ℝ) (69 / 5 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hQ21 : (125 : ℝ) * (((6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(834, 0), (0, 125), (0, 30774)], [(0, 6729), (30774, 0), (62100, 0)], [(10350, 0), (0, 62100)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 387587853), (0, 0), (31097489664, 0)], [(4339217631, 0), (0, 30876213664), (0, 64668249600)], [(0, 5134998600), (64926749600, 0), (0, 52940400000)], [(0, 14349900000), (52940400000, 0), (124200000000, 0)], [(20700000000, 0), (0, 124200000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]])
          (PS1D_PolyReflect.scale2 32 (PS1D_PolyReflect.mul2 [[(834, 0), (0, 125), (0, 30774)], [(0, 6729), (30774, 0), (62100, 0)], [(10350, 0), (0, 62100)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (312500000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(0, 387587853), (0, 0), (31097489664, 0)], [(4339217631, 0), (0, 30876213664), (0, 64668249600)], [(0, 5134998600), (64926749600, 0), (0, 52940400000)], [(0, 14349900000), (52940400000, 0), (124200000000, 0)], [(20700000000, 0), (0, 124200000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(137036726748, 0), (16459236480, 0), (0, 5111624121240), (0, 1027879052400), (66904056000000, 0), (3328560000000, 0)], [(0, 3500700725142), (4871506160100, 0), (167700702433740, 0), (0, 127450130928000), (0, 503840556000000), (0, 3240000000000)], [(27448558142029, 0), (0, 164752321477340), (0, 403968959671200), (980732712000000, 0), (427374000000000, 0)], [(0, 52141597762200), (463193849099200, 0), (0, 369933682800000), (0, 870525000000000)], [(0, 7013398300000), (0, 114536533200000), (745565400000000, 0)], [(49862400000000, 0), (0, 299174400000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(402, 0), (20, 0)], [(0, 2597)]] [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(98, 0), (0, 20)], [(2597, 0)]] [[(0, 387587853), (0, 0), (31097489664, 0)], [(4339217631, 0), (0, 30876213664), (0, 64668249600)], [(0, 5134998600), (64926749600, 0), (0, 52940400000)], [(0, 14349900000), (52940400000, 0), (124200000000, 0)], [(20700000000, 0), (0, 124200000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (156250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B1_L_rc {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (17 / 500 : ℝ) ≤ s) (hs_hi : s ≤ (7 / 100 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : pa ≤ s / 2)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
    (h_end : ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (qhat_a / pa) + (1 - 2 * (s - pa) - 2 * (161 / 1000)) * (qhat_b / (s - pa))) / 2 * (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q) : False := by
  have hDF_pos : 0 < llDF s := by dsimp only [llDF]; linarith only [hs_lo, hs_hi]
  have hDF_ne : llDF s ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * (1 - s) := by linarith only [hs_lo, hs_hi]
  have hDp0_ne : (24 - 9 * (1 - s)) ≠ 0 := ne_of_gt hDp0_pos
  have hDa_pos : (0 : ℝ) < 1 - 6 * pa := by linarith only [hpa_hi]
  have hDa_ne : (1 - 6 * pa) ≠ 0 := ne_of_gt hDa_pos
  have hDb_pos : (0 : ℝ) < 1 - 6 * (s - pa) := by linarith only [hpb_hi]
  have hDb_ne : (1 - 6 * (s - pa)) ≠ 0 := ne_of_gt hDb_pos
  have hcb_pos : 0 < llCb s pa := by dsimp only [llCb]; linarith only [hpb_hi]
  have hcb_ne : llCb s pa ≠ 0 := ne_of_gt hcb_pos
  let f1_0 : ℝ := (llCa pa + llCb s pa) / 2 * llFx s pa - (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2))
  let f1_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)
  let f2_0 : ℝ := (llCa pa + llCb s pa) / 2 * llFx s pa - (1 - s - pa)
  let f2_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -3*pa/100 + 1297*s/250 + 49/250
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(98, 0), (0, 15)], [(2594, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(402, 0), (15, 0)], [(0, 2594)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_L_rc_f11 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_L_rc_f20 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have hpos : 0 < f2_0 * (llDF s * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcb_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_L_rc_f1l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h10 := ll_rc_f10_eq s pa hDF_ne hDp0_ne hcb_ne
    have h11 := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(3023637445500, 0), (8923637260000, 0), (68189923599240, 0), (140938087794300, 0), (0, 1375772854860000), (0, 2000062789200000), (0, 72802800000000)], [(0, 104915129499730), (0, 360421858342215), (6294809177902764, 0), (23511974665982580, 0), (12125946327804000, 0), (9271879656480000, 0), (0, 128731680000000)], [(1226914716417672, 0), (0, 3507897703097849), (0, 44019629784686148), (0, 23465768550570000), (0, 13516956517968000), (21246280398000000, 0), (0, 51030000000000)], [(0, 3401585517853714), (20421568254404568, 0), (24424636978806000, 0), (10601355932856000, 0), (0, 57035616912000000), (8977878000000000, 0)], [(2219767056360000, 0), (0, 9326538278030000), (0, 18710950468824000), (43988415381000000, 0), (0, 26549289000000000)], [(0, 2018881872076000), (11414672035956000, 0), (0, 5754294009000000), (12851730000000000, 0)], [(253489113000000, 0), (0, 4568942178000000), (18288045000000000, 0)], [(2252889000000000, 0), (0, 13517334000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(402, 0), (15, 0)], [(0, 2594)]] [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(98, 0), (0, 15)], [(2594, 0)]] [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (6562500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcb_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_L_rc_f2l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h20 := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have h21_raw := ll_rc_f21_raw s pa (-297 / 250 : ℝ) (69 / 5 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne
    have hQ21 : (125 : ℝ) * (((6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(834, 0), (0, 125), (0, 30774)], [(0, 6729), (30774, 0), (62100, 0)], [(10350, 0), (0, 62100)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 387587853), (0, 1143327000), (25874755664, 0), (77632176000, 0)], [(4910881131, 0), (0, 14539750664), (0, 176980513600), (0, 62534400000)], [(0, 11997546600), (97652437600, 0), (40861200000, 0), (0, 248400000000)], [(0, 12338700000), (0, 19726800000), (496800000000, 0)], [(41400000000, 0), (0, 248400000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]])
          (PS1D_PolyReflect.scale2 32 (PS1D_PolyReflect.mul2 [[(834, 0), (0, 125), (0, 30774)], [(0, 6729), (30774, 0), (62100, 0)], [(10350, 0), (0, 62100)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (625000000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(0, 387587853), (0, 1143327000), (25874755664, 0), (77632176000, 0)], [(4910881131, 0), (0, 14539750664), (0, 176980513600), (0, 62534400000)], [(0, 11997546600), (97652437600, 0), (40861200000, 0), (0, 248400000000)], [(0, 12338700000), (0, 19726800000), (496800000000, 0)], [(41400000000, 0), (0, 248400000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(137036726748, 0), (416582559360, 0), (0, 3556535813240), (0, 11595080439300), (0, 8052014700000), (0, 231120000000)], [(0, 3700350905670), (0, 6344477805615), (143234112481780, 0), (386343711174000, 0), (36151938000000, 0), (0, 270000000000)], [(32663383672658, 0), (0, 62455360147480), (0, 933939108272400), (0, 646506483600000), (49473000000000, 0)], [(0, 95837270474400), (475341958198400, 0), (1070843080800000, 0), (0, 485679600000000)], [(59847278200000, 0), (0, 524848015200000), (824020200000000, 0)], [(64590600000000, 0), (0, 387543600000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(402, 0), (15, 0)], [(0, 2594)]] [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(98, 0), (0, 15)], [(2594, 0)]] [[(0, 387587853), (0, 1143327000), (25874755664, 0), (77632176000, 0)], [(4910881131, 0), (0, 14539750664), (0, 176980513600), (0, 62534400000)], [(0, 11997546600), (97652437600, 0), (40861200000, 0), (0, 248400000000)], [(0, 12338700000), (0, 19726800000), (496800000000, 0)], [(41400000000, 0), (0, 248400000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (312500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B1_R_r1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (17 / 500 : ℝ) ≤ s) (hs_hi : s ≤ (7 / 100 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : s / 2 ≤ pa)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
    (h_end : (qhat_a / pa + qhat_b / (s - pa)) * ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (1 - 2 * (s - pa) - 2 * (161 / 1000)) / ((1 - 2 * pa - 2 * (161 / 1000)) + (1 - 2 * (s - pa) - 2 * (161 / 1000)))) * (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q) : False := by
  have hDF_pos : 0 < llDF s := by dsimp only [llDF]; linarith only [hs_lo, hs_hi]
  have hDF_ne : llDF s ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * (1 - s) := by linarith only [hs_lo, hs_hi]
  have hDp0_ne : (24 - 9 * (1 - s)) ≠ 0 := ne_of_gt hDp0_pos
  have hDa_pos : (0 : ℝ) < 1 - 6 * pa := by linarith only [hpa_hi]
  have hDa_ne : (1 - 6 * pa) ≠ 0 := ne_of_gt hDa_pos
  have hDb_pos : (0 : ℝ) < 1 - 6 * (s - pa) := by linarith only [hpb_hi]
  have hDb_ne : (1 - 6 * (s - pa)) ≠ 0 := ne_of_gt hDb_pos
  have hcb_pos : 0 < llCb s pa := by dsimp only [llCb]; linarith only [hpb_hi]
  have hcb_ne : llCb s pa ≠ 0 := ne_of_gt hcb_pos
  have hcab_pos : 0 < llCa pa + llCb s pa := by dsimp only [llCa, llCb]; linarith only [hpa_hi, hpb_hi]
  have hcab_ne : llCa pa + llCb s pa ≠ 0 := ne_of_gt hcab_pos
  let f1_0 : ℝ := 2 * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2))
  let f1_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)
  let f2_0 : ℝ := 2 * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (1 - s - pa)
  let f2_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -187*pa/500 + 791*s/500 + 23/50
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(230, 0), (0, 187)], [(791, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(270, 0), (187, 0)], [(0, 791)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_R_r1_f11 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_R_r1_f20 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have hpos : 0 < f2_0 * (llDF s * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcab_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_R_r1_f1l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h10 := ll_r1_f10_eq s pa hDF_ne hDp0_ne hcb_ne hcab_ne
    have h11 := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2985333157500, 0), (54264408000, 0), (229889188517400, 0), (0, 454994916249060), (4273991114400000, 0), (2960134586640000, 0)], [(0, 79615191223550), (0, 259394823339155), (5924854104562080, 0), (0, 7243566815784636), (0, 20182267370160000), (0, 1310423438016000)], [(740580931134585, 0), (0, 5368358748363073), (0, 5287677063365016), (31407348861072000, 0), (6522923826720000, 0), (0, 1321757514000000)], [(0, 627690007310471), (8301157915528652, 0), (0, 17792435106468000), (0, 9728767721304000), (8799777630000000, 0), (318087000000000, 0)], [(0, 663025164531000), (3594990714514000, 0), (5949248754816000, 0), (0, 14322659391000000), (0, 1981665000000000)], [(0, 104757787214000), (0, 1543012492716000), (9332329464000000, 0), (2521840500000000, 0)], [(394741156500000, 0), (0, 2568894939000000), (1202688000000000, 0)], [(343491750000000, 0), (0, 2060950500000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(270, 0), (187, 0)], [(0, 791)]] [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(230, 0), (0, 187)], [(791, 0)]] [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (3281250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcab_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_R_r1_f2l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h20 := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have h21_raw := ll_r1_f21_raw s pa (-297 / 250 : ℝ) (69 / 5 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hQ21 : (125 : ℝ) * (((6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(834, 0), (0, 125), (0, 30774)], [(0, 6729), (30774, 0), (62100, 0)], [(10350, 0), (0, 62100)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 387587853), (0, 0), (31097489664, 0)], [(4339217631, 0), (0, 30876213664), (0, 64668249600)], [(0, 5134998600), (64926749600, 0), (0, 52940400000)], [(0, 14349900000), (52940400000, 0), (124200000000, 0)], [(20700000000, 0), (0, 124200000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]])
          (PS1D_PolyReflect.scale2 32 (PS1D_PolyReflect.mul2 [[(834, 0), (0, 125), (0, 30774)], [(0, 6729), (30774, 0), (62100, 0)], [(10350, 0), (0, 62100)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (312500000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(0, 387587853), (0, 0), (31097489664, 0)], [(4339217631, 0), (0, 30876213664), (0, 64668249600)], [(0, 5134998600), (64926749600, 0), (0, 52940400000)], [(0, 14349900000), (52940400000, 0), (124200000000, 0)], [(20700000000, 0), (0, 124200000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(28405765980, 0), (153893861088, 0), (1672377624600, 0), (0, 9610669139940), (44935560000000, 0), (31122036000000, 0)], [(0, 854316610674), (0, 3322760480059), (61870900722360, 0), (0, 57300941776800), (0, 236187972000000), (0, 30294000000000)], [(9214630113487, 0), (0, 48313309882220), (0, 152752696720800), (369984382800000, 0), (190413000000000, 0)], [(0, 20322975486600), (165749175797600, 0), (0, 104868847200000), (0, 316922400000000)], [(2228305100000, 0), (0, 64545999600000), (247926600000000, 0)], [(15187200000000, 0), (0, 91123200000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(270, 0), (187, 0)], [(0, 791)]] [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(230, 0), (0, 187)], [(791, 0)]] [[(0, 387587853), (0, 0), (31097489664, 0)], [(4339217631, 0), (0, 30876213664), (0, 64668249600)], [(0, 5134998600), (64926749600, 0), (0, 52940400000)], [(0, 14349900000), (52940400000, 0), (124200000000, 0)], [(20700000000, 0), (0, 124200000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (156250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B1_R_rc {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (17 / 500 : ℝ) ≤ s) (hs_hi : s ≤ (7 / 100 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : s / 2 ≤ pa)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
    (h_end : ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (qhat_a / pa) + (1 - 2 * (s - pa) - 2 * (161 / 1000)) * (qhat_b / (s - pa))) / 2 * (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q) : False := by
  have hDF_pos : 0 < llDF s := by dsimp only [llDF]; linarith only [hs_lo, hs_hi]
  have hDF_ne : llDF s ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * (1 - s) := by linarith only [hs_lo, hs_hi]
  have hDp0_ne : (24 - 9 * (1 - s)) ≠ 0 := ne_of_gt hDp0_pos
  have hDa_pos : (0 : ℝ) < 1 - 6 * pa := by linarith only [hpa_hi]
  have hDa_ne : (1 - 6 * pa) ≠ 0 := ne_of_gt hDa_pos
  have hDb_pos : (0 : ℝ) < 1 - 6 * (s - pa) := by linarith only [hpb_hi]
  have hDb_ne : (1 - 6 * (s - pa)) ≠ 0 := ne_of_gt hDb_pos
  have hcb_pos : 0 < llCb s pa := by dsimp only [llCb]; linarith only [hpb_hi]
  have hcb_ne : llCb s pa ≠ 0 := ne_of_gt hcb_pos
  let f1_0 : ℝ := (llCa pa + llCb s pa) / 2 * llFx s pa - (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2))
  let f1_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)
  let f2_0 : ℝ := (llCa pa + llCb s pa) / 2 * llFx s pa - (1 - s - pa)
  let f2_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -167*pa/500 + 781*s/500 + 23/50
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(230, 0), (0, 167)], [(781, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(270, 0), (167, 0)], [(0, 781)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_R_rc_f11 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_R_rc_f20 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have hpos : 0 < f2_0 * (llDF s * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcb_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_R_rc_f1l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h10 := ll_rc_f10_eq s pa hDF_ne hDp0_ne hcb_ne
    have h11 := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2985333157500, 0), (8854753228000, 0), (247098964417400, 0), (498035393928540, 0), (0, 1593294181740000), (0, 1855402007760000), (0, 810537840000000)], [(0, 84015435633550), (0, 495310655071855), (2805736756565680, 0), (15998086345143924, 0), (6341039509356000, 0), (2941445725344000, 0), (0, 1433212704000000)], [(854236403025935, 0), (0, 1335434072588893), (0, 27261803400754856), (0, 8358792847110000), (0, 2144546581680000), (9701752158000000, 0), (0, 568134000000000)], [(0, 1983501796970661), (12662315283590932, 0), (4597246935152000, 0), (0, 2466645335064000), (0, 18745945686000000), (4361364000000000, 0)], [(111426421678000, 0), (0, 884949543120000), (2800891835856000, 0), (10702235961000000, 0), (0, 8805051000000000)], [(1338383326000, 0), (0, 850904179956000), (2252810718000000, 0), (2728755000000000, 0)], [(349521574500000, 0), (0, 3155938947000000), (6352857000000000, 0)], [(678298500000000, 0), (0, 4069791000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(270, 0), (167, 0)], [(0, 781)]] [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(230, 0), (0, 167)], [(781, 0)]] [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (6562500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcb_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B1_R_rc_f2l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h20 := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have h21_raw := ll_rc_f21_raw s pa (-297 / 250 : ℝ) (69 / 5 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne
    have hQ21 : (125 : ℝ) * (((6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(834, 0), (0, 125), (0, 30774)], [(0, 6729), (30774, 0), (62100, 0)], [(10350, 0), (0, 62100)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 387587853), (0, 1143327000), (25874755664, 0), (77632176000, 0)], [(4910881131, 0), (0, 14539750664), (0, 176980513600), (0, 62534400000)], [(0, 11997546600), (97652437600, 0), (40861200000, 0), (0, 248400000000)], [(0, 12338700000), (0, 19726800000), (496800000000, 0)], [(41400000000, 0), (0, 248400000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]])
          (PS1D_PolyReflect.scale2 32 (PS1D_PolyReflect.mul2 [[(834, 0), (0, 125), (0, 30774)], [(0, 6729), (30774, 0), (62100, 0)], [(10350, 0), (0, 62100)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (625000000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(0, 387587853), (0, 1143327000), (25874755664, 0), (77632176000, 0)], [(4910881131, 0), (0, 14539750664), (0, 176980513600), (0, 62534400000)], [(0, 11997546600), (97652437600, 0), (40861200000, 0), (0, 248400000000)], [(0, 12338700000), (0, 19726800000), (496800000000, 0)], [(41400000000, 0), (0, 248400000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(28405765980, 0), (221227444608, 0), (2240330676600, 0), (0, 1494965109540), (0, 24845878860000), (0, 2573136000000)], [(0, 887983402434), (0, 5884476192919), (30497171910760, 0), (178863036421200, 0), (45245038800000, 0), (0, 3006000000000)], [(10353499706917, 0), (0, 3322388906020), (0, 347243425212800), (0, 313164352800000), (45019800000000, 0)], [(0, 35989466775600), (159578466951600, 0), (477662734800000, 0), (0, 197703000000000)], [(28777184300000, 0), (0, 226617184800000), (272370600000000, 0)], [(19446900000000, 0), (0, 116681400000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(270, 0), (167, 0)], [(0, 781)]] [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(230, 0), (0, 167)], [(781, 0)]] [[(0, 387587853), (0, 1143327000), (25874755664, 0), (77632176000, 0)], [(4910881131, 0), (0, 14539750664), (0, 176980513600), (0, 62534400000)], [(0, 11997546600), (97652437600, 0), (40861200000, 0), (0, 248400000000)], [(0, 12338700000), (0, 19726800000), (496800000000, 0)], [(41400000000, 0), (0, 248400000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (312500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B2_L_r1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (7 / 100 : ℝ) ≤ s) (hs_hi : s ≤ (19 / 200 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : pa ≤ s / 2)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
    (h_end : (qhat_a / pa + qhat_b / (s - pa)) * ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (1 - 2 * (s - pa) - 2 * (161 / 1000)) / ((1 - 2 * pa - 2 * (161 / 1000)) + (1 - 2 * (s - pa) - 2 * (161 / 1000)))) * (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q) : False := by
  have hDF_pos : 0 < llDF s := by dsimp only [llDF]; linarith only [hs_lo, hs_hi]
  have hDF_ne : llDF s ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * (1 - s) := by linarith only [hs_lo, hs_hi]
  have hDp0_ne : (24 - 9 * (1 - s)) ≠ 0 := ne_of_gt hDp0_pos
  have hDa_pos : (0 : ℝ) < 1 - 6 * pa := by linarith only [hpa_hi]
  have hDa_ne : (1 - 6 * pa) ≠ 0 := ne_of_gt hDa_pos
  have hDb_pos : (0 : ℝ) < 1 - 6 * (s - pa) := by linarith only [hpb_hi]
  have hDb_ne : (1 - 6 * (s - pa)) ≠ 0 := ne_of_gt hDb_pos
  have hcb_pos : 0 < llCb s pa := by dsimp only [llCb]; linarith only [hpb_hi]
  have hcb_ne : llCb s pa ≠ 0 := ne_of_gt hcb_pos
  have hcab_pos : 0 < llCa pa + llCb s pa := by dsimp only [llCa, llCb]; linarith only [hpa_hi, hpb_hi]
  have hcab_ne : llCa pa + llCb s pa ≠ 0 := ne_of_gt hcab_pos
  let f1_0 : ℝ := 2 * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2))
  let f1_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)
  let f2_0 : ℝ := 2 * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (1 - s - pa)
  let f2_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -17*pa/250 + 949*s/500 + 109/250
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(218, 0), (0, 34)], [(949, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(282, 0), (34, 0)], [(0, 949)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_L_r1_f11 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_L_r1_f20 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have hpos : 0 < f2_0 * (llDF s * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcab_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_L_r1_f1l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h10 := ll_r1_f10_eq s pa hDF_ne hDp0_ne hcb_ne hcab_ne
    have h11 := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2988815365500, 0), (9866256000, 0), (200691653784840, 0), (0, 82726348408920), (4463946275040000, 0), (538206288480000, 0)], [(0, 81508048865930), (0, 207196377094250), (6013702742579244, 0), (0, 8502321289531752), (0, 18047343159216000), (0, 238258806912000)], [(767387946517027, 0), (0, 5846336837469970), (0, 5143085889657876), (34147921375296000, 0), (5182134735456000, 0), (0, 240319548000000)], [(0, 659636842934469), (9200684279383628, 0), (0, 20293012631736000), (0, 10780797998160000), (7687341774000000, 0), (57834000000000, 0)], [(0, 668150056201000), (3507860204512000, 0), (7151584265640000, 0), (0, 15235422390000000), (0, 1729917000000000)], [(0, 181576004746000), (0, 1410757527024000), (10537089435000000, 0), (3197745000000000, 0)], [(434271253500000, 0), (0, 2763453771000000), (946957500000000, 0)], [(412103250000000, 0), (0, 2472619500000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(282, 0), (34, 0)], [(0, 949)]] [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(218, 0), (0, 34)], [(949, 0)]] [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (3281250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcab_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_L_r1_f2l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h20 := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have h21_raw := ll_r1_f21_raw s pa (-128 / 125 : ℝ) (637 / 50 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hQ21 : (250 : ℝ) * (((6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(1649, 0), (0, 250), (0, 60864)], [(0, 13079), (60864, 0), (114660, 0)], [(19110, 0), (0, 114660)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 376560861), (0, 0), (30700517952, 0)], [(4115876159, 0), (0, 30479241952), (0, 59009786880)], [(0, 4163751480), (59268286880, 0), (0, 53954520000)], [(0, 14253920000), (53954520000, 0), (114660000000, 0)], [(19110000000, 0), (0, 114660000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]])
          (PS1D_PolyReflect.scale2 16 (PS1D_PolyReflect.mul2 [[(1649, 0), (0, 250), (0, 60864)], [(0, 13079), (60864, 0), (114660, 0)], [(19110, 0), (0, 114660)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (312500000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(0, 376560861), (0, 0), (30700517952, 0)], [(4115876159, 0), (0, 30479241952), (0, 59009786880)], [(0, 4163751480), (59268286880, 0), (0, 53954520000)], [(0, 14253920000), (53954520000, 0), (114660000000, 0)], [(19110000000, 0), (0, 114660000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(40685192124, 0), (27605784288, 0), (969110359944, 0), (0, 1733897350872), (46932696000000, 0), (5658552000000, 0)], [(0, 1128033409838), (0, 1272444097434), (64994373236724, 0), (0, 86341597510080), (0, 214679340000000), (0, 5508000000000)], [(10817710292125, 0), (0, 61939028839532), (0, 146877219995040), (406669573680000, 0), (165060000000000, 0)], [(0, 22162349280520), (186122548285120, 0), (0, 136505861160000), (0, 325423440000000)], [(1155573920000, 0), (0, 63114164520000), (266142780000000, 0)], [(16711890000000, 0), (0, 100271340000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(282, 0), (34, 0)], [(0, 949)]] [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(218, 0), (0, 34)], [(949, 0)]] [[(0, 376560861), (0, 0), (30700517952, 0)], [(4115876159, 0), (0, 30479241952), (0, 59009786880)], [(0, 4163751480), (59268286880, 0), (0, 53954520000)], [(0, 14253920000), (53954520000, 0), (114660000000, 0)], [(19110000000, 0), (0, 114660000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (156250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B2_L_rc {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (7 / 100 : ℝ) ≤ s) (hs_hi : s ≤ (19 / 200 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : pa ≤ s / 2)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
    (h_end : ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (qhat_a / pa) + (1 - 2 * (s - pa) - 2 * (161 / 1000)) * (qhat_b / (s - pa))) / 2 * (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q) : False := by
  have hDF_pos : 0 < llDF s := by dsimp only [llDF]; linarith only [hs_lo, hs_hi]
  have hDF_ne : llDF s ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * (1 - s) := by linarith only [hs_lo, hs_hi]
  have hDp0_ne : (24 - 9 * (1 - s)) ≠ 0 := ne_of_gt hDp0_pos
  have hDa_pos : (0 : ℝ) < 1 - 6 * pa := by linarith only [hpa_hi]
  have hDa_ne : (1 - 6 * pa) ≠ 0 := ne_of_gt hDa_pos
  have hDb_pos : (0 : ℝ) < 1 - 6 * (s - pa) := by linarith only [hpb_hi]
  have hDb_ne : (1 - 6 * (s - pa)) ≠ 0 := ne_of_gt hDb_pos
  have hcb_pos : 0 < llCb s pa := by dsimp only [llCb]; linarith only [hpb_hi]
  have hcb_ne : llCb s pa ≠ 0 := ne_of_gt hcb_pos
  let f1_0 : ℝ := (llCa pa + llCb s pa) / 2 * llFx s pa - (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2))
  let f1_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)
  let f2_0 : ℝ := (llCa pa + llCb s pa) / 2 * llFx s pa - (1 - s - pa)
  let f2_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := 113*pa/500 + 891*s/500 + 217/500
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(217, 0), (113, 0)], [(891, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(283, 0), (0, 113)], [(0, 891)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_L_rc_f11 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_L_rc_f20 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have hpos : 0 < f2_0 * (llDF s * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcb_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_L_rc_f1l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h10 := ll_rc_f10_eq s pa hDF_ne hDp0_ne hcb_ne
    have h11 := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2989105549500, 0), (8784629708000, 0), (229252268700460, 0), (821820005294940, 0), (0, 441549606780000), (0, 1004806449360000), (548447760000000, 0)], [(0, 86053845824795), (0, 441061267907715), (2829667971696116, 0), (14109298610131764, 0), (4435015960332000, 0), (902419860384000, 0), (969778656000000, 0)], [(880358726682338, 0), (0, 1677138545787409), (0, 27276285822651616), (0, 6520160298942000), (0, 101943773280000), (4033022238000000, 0), (384426000000000, 0)], [(0, 2074940661027571), (13446374469789852, 0), (4759720468300000, 0), (0, 5208168679704000), (0, 15861958146000000), (1877904000000000, 0)], [(244903520260000, 0), (0, 1731964955932000), (3322074895416000, 0), (11667342321000000, 0), (0, 8529111000000000)], [(0, 121285506114000), (0, 97789418316000), (1398471948000000, 0), (5243805000000000, 0)], [(339360169500000, 0), (0, 2980490517000000), (5665977000000000, 0)], [(773833500000000, 0), (0, 4643001000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(283, 0), (0, 113)], [(0, 891)]] [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(217, 0), (113, 0)], [(891, 0)]] [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (6562500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcb_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_L_rc_f2l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h20 := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have h21_raw := ll_rc_f21_raw s pa (-128 / 125 : ℝ) (637 / 50 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne
    have hQ21 : (250 : ℝ) * (((6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(1649, 0), (0, 250), (0, 60864)], [(0, 13079), (60864, 0), (114660, 0)], [(19110, 0), (0, 114660)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 376560861), (0, 1110799000), (25477783952, 0), (76461168000, 0)], [(4671275659, 0), (0, 14753626952), (0, 169565538880), (0, 47569920000)], [(0, 10720875480), (93372550880, 0), (17400360000, 0), (0, 229320000000)], [(0, 13224760000), (0, 8050440000), (458640000000, 0)], [(38220000000, 0), (0, 229320000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]])
          (PS1D_PolyReflect.scale2 16 (PS1D_PolyReflect.mul2 [[(1649, 0), (0, 250), (0, 60864)], [(0, 13079), (60864, 0), (114660, 0)], [(19110, 0), (0, 114660)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (625000000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(0, 376560861), (0, 1110799000), (25477783952, 0), (76461168000, 0)], [(4671275659, 0), (0, 14753626952), (0, 169565538880), (0, 47569920000)], [(0, 10720875480), (93372550880, 0), (17400360000, 0), (0, 229320000000)], [(0, 13224760000), (0, 8050440000), (458640000000, 0)], [(38220000000, 0), (0, 229320000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(41497126956, 0), (30661767984, 0), (943568157036, 0), (8109464024604, 0), (9504135636000, 0), (1741104000000, 0)], [(0, 1150711800567), (0, 3156881974731), (35151666170464, 0), (111579990988560, 0), (0, 15435366960000), (2034000000000, 0)], [(11928528713475, 0), (0, 17246944913308), (0, 340398685204640), (0, 218773424040000), (0, 2756160000000)], [(0, 38769952963680), (183374082420080, 0), (436154183040000, 0), (0, 116704800000000)], [(29058477840000, 0), (0, 223039016040000), (233542080000000, 0)], [(19352520000000, 0), (0, 116115120000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(283, 0), (0, 113)], [(0, 891)]] [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(217, 0), (113, 0)], [(891, 0)]] [[(0, 376560861), (0, 1110799000), (25477783952, 0), (76461168000, 0)], [(4671275659, 0), (0, 14753626952), (0, 169565538880), (0, 47569920000)], [(0, 10720875480), (93372550880, 0), (17400360000, 0), (0, 229320000000)], [(0, 13224760000), (0, 8050440000), (458640000000, 0)], [(38220000000, 0), (0, 229320000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (312500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B2_R_r1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (7 / 100 : ℝ) ≤ s) (hs_hi : s ≤ (19 / 200 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : s / 2 ≤ pa)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
    (h_end : (qhat_a / pa + qhat_b / (s - pa)) * ((1 - 2 * pa - 2 * (161 / 1000 : ℝ)) * (1 - 2 * (s - pa) - 2 * (161 / 1000)) / ((1 - 2 * pa - 2 * (161 / 1000)) + (1 - 2 * (s - pa) - 2 * (161 / 1000)))) * (1 + 2 * (1 - s - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (1 - s - 161 / 1000) / 5) + (s - pa) / (1 - 2 * (s - pa) - 2 * (161 / 1000))) < Q) : False := by
  have hDF_pos : 0 < llDF s := by dsimp only [llDF]; linarith only [hs_lo, hs_hi]
  have hDF_ne : llDF s ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * (1 - s) := by linarith only [hs_lo, hs_hi]
  have hDp0_ne : (24 - 9 * (1 - s)) ≠ 0 := ne_of_gt hDp0_pos
  have hDa_pos : (0 : ℝ) < 1 - 6 * pa := by linarith only [hpa_hi]
  have hDa_ne : (1 - 6 * pa) ≠ 0 := ne_of_gt hDa_pos
  have hDb_pos : (0 : ℝ) < 1 - 6 * (s - pa) := by linarith only [hpb_hi]
  have hDb_ne : (1 - 6 * (s - pa)) ≠ 0 := ne_of_gt hDb_pos
  have hcb_pos : 0 < llCb s pa := by dsimp only [llCb]; linarith only [hpb_hi]
  have hcb_ne : llCb s pa ≠ 0 := ne_of_gt hcb_pos
  have hcab_pos : 0 < llCa pa + llCb s pa := by dsimp only [llCa, llCb]; linarith only [hpa_hi, hpb_hi]
  have hcab_ne : llCa pa + llCb s pa ≠ 0 := ne_of_gt hcab_pos
  let f1_0 : ℝ := 2 * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2))
  let f1_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)
  let f2_0 : ℝ := 2 * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (1 - s - pa)
  let f2_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := 63*pa/500 + 899*s/500 + 109/250
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(218, 0), (63, 0)], [(899, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(282, 0), (0, 63)], [(0, 899)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_R_r1_f11 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_R_r1_f20 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have hpos : 0 < f2_0 * (llDF s * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcab_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_R_r1_f1l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h10 := ll_r1_f10_eq s pa hDF_ne hDp0_ne hcb_ne hcab_ne
    have h11 := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2988815365500, 0), (0, 18281592000), (200691653784840, 0), (153287057345940, 0), (4463946275040000, 0), (0, 997264593360000)], [(0, 81493539665930), (0, 192266391150345), (5660466228165384, 0), (0, 9065651130507636), (0, 14263386799536000), (441479553984000, 0)], [(759692077473777, 0), (0, 5747077534497627), (0, 4294618337857392), (31135117459824000, 0), (3333533271264000, 0), (445297986000000, 0)], [(0, 649269887910419), (8906438661758028, 0), (0, 19541863041804000), (0, 9240171808392000), (5907696606000000, 0), (0, 107163000000000)], [(0, 664763630151000), (3466255894974000, 0), (6796497520368000, 0), (0, 13580205093000000), (0, 1314873000000000)], [(0, 158341777046000), (0, 1404407732724000), (9883410822000000, 0), (3115381500000000, 0)], [(420112678500000, 0), (0, 2628842571000000), (648999000000000, 0)], [(390390750000000, 0), (0, 2342344500000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(282, 0), (0, 63)], [(0, 899)]] [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(218, 0), (63, 0)], [(899, 0)]] [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (3281250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcab_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_R_r1_f2l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h20 := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have h21_raw := ll_r1_f21_raw s pa (-128 / 125 : ℝ) (637 / 50 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hQ21 : (250 : ℝ) * (((6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(1649, 0), (0, 250), (0, 60864)], [(0, 13079), (60864, 0), (114660, 0)], [(19110, 0), (0, 114660)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 376560861), (0, 0), (30700517952, 0)], [(4115876159, 0), (0, 30479241952), (0, 59009786880)], [(0, 4163751480), (59268286880, 0), (0, 53954520000)], [(0, 14253920000), (53954520000, 0), (114660000000, 0)], [(19110000000, 0), (0, 114660000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]])
          (PS1D_PolyReflect.scale2 16 (PS1D_PolyReflect.mul2 [[(1649, 0), (0, 250), (0, 60864)], [(0, 13079), (60864, 0), (114660, 0)], [(19110, 0), (0, 114660)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (312500000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(0, 376560861), (0, 0), (30700517952, 0)], [(4115876159, 0), (0, 30479241952), (0, 59009786880)], [(0, 4163751480), (59268286880, 0), (0, 53954520000)], [(0, 14253920000), (53954520000, 0), (114660000000, 0)], [(19110000000, 0), (0, 114660000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(40685192124, 0), (0, 51151894416), (969110359944, 0), (3212809797204, 0), (46932696000000, 0), (0, 10484964000000)], [(0, 1087436668238), (0, 441599425889), (57540038815248, 0), (0, 101608446025440), (0, 174818196000000), (10206000000000, 0)], [(10389439842875, 0), (0, 61052036685692), (0, 123816085435680), (378445809240000, 0), (124659000000000, 0)], [(0, 21316425006520), (177940875501120, 0), (0, 133913298720000), (0, 281937420000000)], [(1336469920000, 0), (0, 59562920520000), (242060760000000, 0)], [(15831390000000, 0), (0, 94988340000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(282, 0), (0, 63)], [(0, 899)]] [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(218, 0), (63, 0)], [(899, 0)]] [[(0, 376560861), (0, 0), (30700517952, 0)], [(4115876159, 0), (0, 30479241952), (0, 59009786880)], [(0, 4163751480), (59268286880, 0), (0, 53954520000)], [(0, 14253920000), (53954520000, 0), (114660000000, 0)], [(19110000000, 0), (0, 114660000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (156250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

end MathStudio.PS1D_Wave3B_Dispatch
