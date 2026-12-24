import MathStudio.Solutions.PS1D_Dispatch_LL_01

namespace MathStudio.PS1D_Wave3B_Dispatch

lemma lemma8_ll_cell_B2_R_rc {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (7 / 100 : ℝ) ≤ s) (hs_hi : s ≤ (19 / 200 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : s / 2 ≤ pa)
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
  let lam0 : ℝ := 27*pa/250 + 903*s/500 + 109/250
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(218, 0), (54, 0)], [(903, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(282, 0), (0, 54)], [(0, 903)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_R_rc_f11 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_R_rc_f20 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have hpos : 0 < f2_0 * (llDF s * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcb_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_R_rc_f1l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h10 := ll_rc_f10_eq s pa hDF_ne hDp0_ne hcb_ne
    have h11 := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2988815365500, 0), (8800894564000, 0), (230657158524840, 0), (746176120076520, 0), (0, 689914250280000), (0, 1192480742880000), (262090080000000, 0)], [(0, 85902982651930), (0, 451033828188130), (2887603662336324, 0), (14672104771404312, 0), (4966725703032000, 0), (1487884894272000, 0), (463434048000000, 0)], [(881507461117237, 0), (0, 1642016012411818), (0, 27601364342866428), (0, 7223310340488000), (0, 800785297440000), (5523494004000000, 0), (183708000000000, 0)], [(0, 2082299755795343), (13425177058187116, 0), (5111789317758000, 0), (0, 4323811410432000), (0, 17277160518000000), (2520882000000000, 0)], [(256771893002000, 0), (0, 1708512410838000), (2772037299528000, 0), (12125169018000000, 0), (0, 8946288000000000)], [(0, 134637836262000), (0, 19528784928000), (1432530009000000, 0), (4889565000000000, 0)], [(340351843500000, 0), (0, 3051722061000000), (6057666000000000, 0)], [(784255500000000, 0), (0, 4705533000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(282, 0), (0, 54)], [(0, 903)]] [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(218, 0), (54, 0)], [(903, 0)]] [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (6562500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcb_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B2_R_rc_f2l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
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
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(40685192124, 0), (76170835072, 0), (1125601595944, 0), (5829488029032, 0), (2280504888000, 0), (832032000000, 0)], [(0, 1150692065566), (0, 3780191112754), (36432031083052, 0), (130715831316480, 0), (0, 2665003680000), (972000000000, 0)], [(12015330172815, 0), (0, 15523329415004), (0, 352860171687120), (0, 241654036320000), (7272720000000, 0)], [(0, 39116136441440), (184007033702640, 0), (450314077320000, 0), (0, 135140400000000)], [(29296968720000, 0), (0, 226440229320000), (244574640000000, 0)], [(19613160000000, 0), (0, 117678960000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(282, 0), (0, 54)], [(0, 903)]] [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(218, 0), (54, 0)], [(903, 0)]] [[(0, 376560861), (0, 1110799000), (25477783952, 0), (76461168000, 0)], [(4671275659, 0), (0, 14753626952), (0, 169565538880), (0, 47569920000)], [(0, 10720875480), (93372550880, 0), (17400360000, 0), (0, 229320000000)], [(0, 13224760000), (0, 8050440000), (458640000000, 0)], [(38220000000, 0), (0, 229320000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (312500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B3a_L_r1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (19 / 200 : ℝ) ≤ s) (hs_hi : s ≤ (107 / 1000 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : pa ≤ s / 2)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -41*pa/500 + 493*s/500 + 129/250
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(258, 0), (0, 41)], [(493, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(242, 0), (41, 0)], [(0, 493)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_L_r1_f11 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_L_r1_f20 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have hpos : 0 < f2_0 * (llDF s * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcab_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_L_r1_f1l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h10 := ll_r1_f10_eq s pa hDF_ne hDp0_ne hcb_ne hcab_ne
    have h11 := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2977208005500, 0), (11897544000, 0), (298016769560040, 0), (0, 99758243669580), (3830762406240000, 0), (649013465520000, 0)], [(0, 75219029727330), (0, 303770755335505), (4688607424791744, 0), (0, 7227657682995348), (0, 10764694490256000), (0, 287312090688000)], [(688908056823347, 0), (0, 4526079397938443), (0, 3141434772850248), (19568477068848000, 0), (2377511589600000, 0), (0, 289797102000000)], [(0, 567799353955133), (6574777631342596, 0), (0, 13063802625612000), (0, 4381200881352000), (4499116650000000, 0), (69741000000000, 0)], [(0, 655853232785000), (3559654510214000, 0), (3916002950208000, 0), (0, 8460966933000000), (0, 978075000000000)], [(41647011878000, 0), (0, 1679325599268000), (6261057432000000, 0), (1640101500000000, 0)], [(322515049500000, 0), (0, 2027214297000000), (552744000000000, 0)], [(214085250000000, 0), (0, 1284511500000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(242, 0), (41, 0)], [(0, 493)]] [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(258, 0), (0, 41)], [(493, 0)]] [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (3281250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcab_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_L_r1_f2l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h20 := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have h21_raw := ll_r1_f21_raw s pa (-609499 / 737500 : ℝ) (1151 / 100 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hQ21 : (737500 : ℝ) * (((6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(4831631, 0), (0, 737500), (0, 178363716)], [(0, 37478411), (178363716, 0), (305590500, 0)], [(50931750, 0), (0, 305590500)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 545874702879), (0, 0), (44939371563744, 0)], [(5747438979949, 0), (0, 44612989463744), (0, 77457569376000)], [(0, 4480281096000), (77838856876000, 0), (0, 81896803500000)], [(0, 20956617250000), (81896803500000, 0), (152795250000000, 0)], [(25465875000000, 0), (0, 152795250000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1475 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]])
          (PS1D_PolyReflect.scale2 8 (PS1D_PolyReflect.mul2 [[(4831631, 0), (0, 737500), (0, 178363716)], [(0, 37478411), (178363716, 0), (305590500, 0)], [(50931750, 0), (0, 305590500)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (460937500000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(0, 545874702879), (0, 0), (44939371563744, 0)], [(5747438979949, 0), (0, 44612989463744), (0, 77457569376000)], [(0, 4480281096000), (77838856876000, 0), (0, 81896803500000)], [(0, 20956617250000), (81896803500000, 0), (152795250000000, 0)], [(25465875000000, 0), (0, 152795250000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(14571065605668, 0), (48710103714264, 0), (4349535411301752, 0), (0, 3069942831377604), (59406474600000000, 0), (10064733300000000, 0)], [(0, 691130781295130), (0, 4846446625332011), (55090642455024696, 0), (0, 106937691123684000), (0, 198511748100000000), (0, 9796950000000000)], [(9465966228393407, 0), (0, 50308008575861092), (0, 115158958597884000), (362861973343500000, 0), (137940525000000000, 0)], [(0, 20687029727278000), (162924583478818000, 0), (0, 107117283369000000), (0, 258210830250000000)], [(4508241745750000, 0), (0, 69251113549500000), (198850738500000000, 0)], [(11463913875000000, 0), (0, 68783483250000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1475 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(242, 0), (41, 0)], [(0, 493)]] [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(258, 0), (0, 41)], [(493, 0)]] [[(0, 545874702879), (0, 0), (44939371563744, 0)], [(5747438979949, 0), (0, 44612989463744), (0, 77457569376000)], [(0, 4480281096000), (77838856876000, 0), (0, 81896803500000)], [(0, 20956617250000), (81896803500000, 0), (152795250000000, 0)], [(25465875000000, 0), (0, 152795250000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (230468750000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B3a_L_rc {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (19 / 200 : ℝ) ≤ s) (hs_hi : s ≤ (107 / 1000 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : pa ≤ s / 2)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -29*pa/500 + 487*s/500 + 129/250
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(258, 0), (0, 29)], [(487, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(242, 0), (29, 0)], [(0, 487)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_L_rc_f11 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_L_rc_f20 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have hpos : 0 < f2_0 * (llDF s * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcb_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_L_rc_f1l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h10 := ll_rc_f10_eq s pa hDF_ne hDp0_ne hcb_ne
    have h11 := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2977208005500, 0), (8790739836000, 0), (284903639500040, 0), (804357233452980, 0), (0, 913371827940000), (0, 1269184155120000), (0, 140752080000000)], [(0, 79608450873330), (0, 497724831175125), (2042592676341904, 0), (13289723615843388, 0), (3962898475236000, 0), (541718216928000, 0), (0, 248881248000000)], [(789163377258157, 0), (0, 1071883470673935), (0, 23842970933491352), (0, 4161372894018000), (1115990296560000, 0), (4036517226000000, 0), (0, 98658000000000)], [(0, 1746408065115247), (11553130824827964, 0), (635144187776000, 0), (0, 6526129888008000), (0, 9506932002000000), (1952748000000000, 0)], [(0, 237810062086000), (346857132192000, 0), (7349875445232000, 0), (4719005667000000, 0), (0, 5115177000000000)], [(329009358202000, 0), (0, 2846368849212000), (3397238226000000, 0), (2228985000000000, 0)], [(370821811500000, 0), (0, 2819907369000000), (3569859000000000, 0)], [(422959500000000, 0), (0, 2537757000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(242, 0), (29, 0)], [(0, 487)]] [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(258, 0), (0, 29)], [(487, 0)]] [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (6562500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcb_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_L_rc_f2l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h20 := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have h21_raw := ll_rc_f21_raw s pa (-609499 / 737500 : ℝ) (1151 / 100 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne
    have hQ21 : (737500 : ℝ) * (((6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(4831631, 0), (0, 737500), (0, 178363716)], [(0, 37478411), (178363716, 0), (305590500, 0)], [(50931750, 0), (0, 305590500)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 545874702879), (0, 1610249861000), (37235838913744, 0), (111765790896000, 0)], [(6552563910449, 0), (0, 22330359322744), (0, 239005655720000), (0, 43396752000000)], [(0, 13695713004000), (131189785324000, 0), (0, 16801675500000), (0, 305590500000000)], [(0, 21215783750000), (9266677500000, 0), (611181000000000, 0)], [(50931750000000, 0), (0, 305590500000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1475 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]])
          (PS1D_PolyReflect.scale2 8 (PS1D_PolyReflect.mul2 [[(4831631, 0), (0, 737500), (0, 178363716)], [(0, 37478411), (178363716, 0), (305590500, 0)], [(50931750, 0), (0, 305590500)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (921875000000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(0, 545874702879), (0, 1610249861000), (37235838913744, 0), (111765790896000, 0)], [(6552563910449, 0), (0, 22330359322744), (0, 239005655720000), (0, 43396752000000)], [(0, 13695713004000), (131189785324000, 0), (0, 16801675500000), (0, 305590500000000)], [(0, 21215783750000), (9266677500000, 0), (611181000000000, 0)], [(50931750000000, 0), (0, 305590500000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(14571065605668, 0), (77435982405016, 0), (4266611145545752, 0), (10600239536926524, 0), (0, 10718770167084000), (0, 659077200000000)], [(0, 705493720640506), (0, 6519290408678423), (15858141036554504, 0), (148136462097282000, 0), (12977967858000000, 0), (0, 769950000000000)], [(10323119186505613, 0), (0, 653282380712028), (0, 338776610843936000), (0, 254685812584500000), (19097149500000000, 0)], [(0, 37415040266273000), (166399708906488000, 0), (453158558034000000, 0), (0, 113592847500000000)], [(31173650738750000, 0), (0, 223743035857500000), (172974046500000000, 0)], [(12951399750000000, 0), (0, 77708398500000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1475 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(242, 0), (29, 0)], [(0, 487)]] [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(258, 0), (0, 29)], [(487, 0)]] [[(0, 545874702879), (0, 1610249861000), (37235838913744, 0), (111765790896000, 0)], [(6552563910449, 0), (0, 22330359322744), (0, 239005655720000), (0, 43396752000000)], [(0, 13695713004000), (131189785324000, 0), (0, 16801675500000), (0, 305590500000000)], [(0, 21215783750000), (9266677500000, 0), (611181000000000, 0)], [(50931750000000, 0), (0, 305590500000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (460937500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B3a_R_r1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (19 / 200 : ℝ) ≤ s) (hs_hi : s ≤ (107 / 1000 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : s / 2 ≤ pa)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -71*pa/125 + 543*s/250 + 213/500
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(213, 0), (0, 284)], [(1086, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(287, 0), (284, 0)], [(0, 1086)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_R_r1_f11 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_R_r1_f20 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have hpos : 0 < f2_0 * (llDF s * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcab_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_R_r1_f1l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h10 := ll_r1_f10_eq s pa hDF_ne hDp0_ne hcb_ne hcab_ne
    have h11 := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2990266285500, 0), (82412256000, 0), (188526014312940, 0), (0, 691008322003920), (4543094258640000, 0), (4495605468480000, 0)], [(0, 82317390978255), (0, 233738602738600), (6972934863373164, 0), (0, 7204691623288752), (0, 27963604329696000), (0, 1990161798912000)], [(789511323197937, 0), (0, 6150346733728640), (0, 7301308294547640), (42241044560256000, 0), (9968230449072000, 0), (0, 2007375048000000)], [(0, 687703657095366), (10006195524836392, 0), (0, 22391863204968000), (0, 14803601467392000), (12340054188000000, 0), (483084000000000, 0)], [(0, 675105440808000), (3612411506264000, 0), (8083761733368000, 0), (0, 19638054468000000), (0, 2813454000000000)], [(0, 246653646144000), (0, 1414438622136000), (12294456822000000, 0), (3437694000000000, 0)], [(470894499000000, 0), (0, 3112408494000000), (1722249000000000, 0)], [(471595500000000, 0), (0, 2829573000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(287, 0), (284, 0)], [(0, 1086)]] [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(213, 0), (0, 284)], [(1086, 0)]] [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (3281250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcab_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_R_r1_f2l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h20 := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have h21_raw := ll_r1_f21_raw s pa (-609499 / 737500 : ℝ) (1151 / 100 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hQ21 : (737500 : ℝ) * (((6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(4831631, 0), (0, 737500), (0, 178363716)], [(0, 37478411), (178363716, 0), (305590500, 0)], [(50931750, 0), (0, 305590500)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 545874702879), (0, 0), (44939371563744, 0)], [(5747438979949, 0), (0, 44612989463744), (0, 77457569376000)], [(0, 4480281096000), (77838856876000, 0), (0, 81896803500000)], [(0, 20956617250000), (81896803500000, 0), (152795250000000, 0)], [(25465875000000, 0), (0, 152795250000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1475 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]])
          (PS1D_PolyReflect.scale2 8 (PS1D_PolyReflect.mul2 [[(4831631, 0), (0, 737500), (0, 178363716)], [(0, 37478411), (178363716, 0), (305590500, 0)], [(50931750, 0), (0, 305590500)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (460937500000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(0, 545874702879), (0, 0), (44939371563744, 0)], [(5747438979949, 0), (0, 44612989463744), (0, 77457569376000)], [(0, 4480281096000), (77838856876000, 0), (0, 81896803500000)], [(0, 20956617250000), (81896803500000, 0), (152795250000000, 0)], [(25465875000000, 0), (0, 152795250000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(68033374560348, 0), (337406572069536, 0), (980085962228772, 0), (0, 21264969856371696), (70453133100000000, 0), (69716689200000000, 0)], [(0, 1949617703610257), (0, 4497340096045688), (127547101690478280, 0), (0, 74435469461616000), (0, 471377514600000000), (0, 67861800000000000)], [(17814300786654714, 0), (0, 98632931898542584), (0, 292656092023620000), (714145659594000000, 0), (398993400000000000, 0)], [(0, 34263000102406000), (297852297059236000, 0), (0, 221370264945000000), (0, 644671701000000000)], [(337609141500000, 0), (0, 99492952749000000), (465059092500000000, 0)], [(25253165250000000, 0), (0, 151518991500000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1475 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(287, 0), (284, 0)], [(0, 1086)]] [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(213, 0), (0, 284)], [(1086, 0)]] [[(0, 545874702879), (0, 0), (44939371563744, 0)], [(5747438979949, 0), (0, 44612989463744), (0, 77457569376000)], [(0, 4480281096000), (77838856876000, 0), (0, 81896803500000)], [(0, 20956617250000), (81896803500000, 0), (152795250000000, 0)], [(25465875000000, 0), (0, 152795250000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (230468750000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B3a_R_rc {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (19 / 200 : ℝ) ≤ s) (hs_hi : s ≤ (107 / 1000 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : s / 2 ≤ pa)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := 69*pa/500 + 909*s/500 + 213/500
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(213, 0), (69, 0)], [(909, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(287, 0), (0, 69)], [(0, 909)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_R_rc_f11 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_R_rc_f20 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have hpos : 0 < f2_0 * (llDF s * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcb_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_R_rc_f1l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h10 := ll_rc_f10_eq s pa hDF_ne hDp0_ne hcb_ne
    have h11 := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2990266285500, 0), (8800821804000, 0), (223872389402940, 0), (745167515342220, 0), (0, 642256990380000), (0, 1167800593680000), (334892880000000, 0)], [(0, 86676450660255), (0, 444444229428255), (2926969700170764, 0), (14607945502377732, 0), (4902797556252000, 0), (1342237653792000, 0), (592165728000000, 0)], [(885950584079832, 0), (0, 1677163954774173), (0, 27647640650709480), (0, 7167291902766000), (0, 591344256672000), (5206090806000000, 0), (234738000000000, 0)], [(0, 2091929350898229), (13485142092215748, 0), (5176265476944000, 0), (0, 4551593124888000), (0, 17081252406000000), (2388204000000000, 0)], [(268830601920000, 0), (0, 1783050596976000), (2814959659752000, 0), (12157415037000000, 0), (0, 8932599000000000)], [(0, 141370456086000), (26832030516000, 0), (1356143418000000, 0), (5024835000000000, 0)], [(336070930500000, 0), (0, 3020029083000000), (6021621000000000, 0)], [(789466500000000, 0), (0, 4736799000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(287, 0), (0, 69)], [(0, 909)]] [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(213, 0), (69, 0)], [(909, 0)]] [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (6562500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcb_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3a_R_rc_f2l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h20 := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have h21_raw := ll_rc_f21_raw s pa (-609499 / 737500 : ℝ) (1151 / 100 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne
    have hQ21 : (737500 : ℝ) * (((6 * (-609499 / 737500 : ℝ) + (1151 / 100 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(4831631, 0), (0, 737500), (0, 178363716)], [(0, 37478411), (178363716, 0), (305590500, 0)], [(50931750, 0), (0, 305590500)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 545874702879), (0, 1610249861000), (37235838913744, 0), (111765790896000, 0)], [(6552563910449, 0), (0, 22330359322744), (0, 239005655720000), (0, 43396752000000)], [(0, 13695713004000), (131189785324000, 0), (0, 16801675500000), (0, 305590500000000)], [(0, 21215783750000), (9266677500000, 0), (611181000000000, 0)], [(50931750000000, 0), (0, 305590500000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1475 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]])
          (PS1D_PolyReflect.scale2 8 (PS1D_PolyReflect.mul2 [[(4831631, 0), (0, 737500), (0, 178363716)], [(0, 37478411), (178363716, 0), (305590500, 0)], [(50931750, 0), (0, 305590500)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (921875000000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(0, 545874702879), (0, 1610249861000), (37235838913744, 0), (111765790896000, 0)], [(6552563910449, 0), (0, 22330359322744), (0, 239005655720000), (0, 43396752000000)], [(0, 13695713004000), (131189785324000, 0), (0, 16801675500000), (0, 305590500000000)], [(0, 21215783750000), (9266677500000, 0), (611181000000000, 0)], [(50931750000000, 0), (0, 305590500000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(68033374560348, 0), (118712880134824, 0), (1235632329394772, 0), (8354814264943236, 0), (5894754438924000, 0), (1568149200000000, 0)], [(0, 1839676831987849), (0, 5362961950895141), (57934911087047960, 0), (194304747709134000, 0), (0, 6793017138000000), (1831950000000000, 0)], [(18177069872338791, 0), (0, 26641387215344196), (0, 521635600325724000), (0, 321180380527500000), (9460030500000000, 0)], [(0, 56537351977661000), (272852837222916000, 0), (610458417468000000, 0), (0, 169460950500000000)], [(40499686796250000, 0), (0, 308227342252500000), (303214009500000000, 0)], [(24174173250000000, 0), (0, 145045039500000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1475 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(287, 0), (0, 69)], [(0, 909)]] [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(213, 0), (69, 0)], [(909, 0)]] [[(0, 545874702879), (0, 1610249861000), (37235838913744, 0), (111765790896000, 0)], [(6552563910449, 0), (0, 22330359322744), (0, 239005655720000), (0, 43396752000000)], [(0, 13695713004000), (131189785324000, 0), (0, 16801675500000), (0, 305590500000000)], [(0, 21215783750000), (9266677500000, 0), (611181000000000, 0)], [(50931750000000, 0), (0, 305590500000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (460937500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B3b1_L_r1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (107 / 1000 : ℝ) ≤ s) (hs_hi : s ≤ (29 / 250 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : pa ≤ s / 2)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-18260613 / 26300000 : ℝ) + (1069 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (6 * (-18260613 / 26300000 : ℝ) + (1069 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-18260613 / 26300000 : ℝ) + (1069 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -14*pa/125 + 2*s/125 + 31/50
  have hLnum : (250 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(155, 0), (0, 28)], [(4, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (250 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(95, 0), (28, 0)], [(0, 4)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_L_r1_f11 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_L_r1_f20 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have hpos : 0 < f2_0 * (llDF s * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcab_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_L_r1_f1l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h10 := ll_r1_f10_eq s pa hDF_ne hDp0_ne hcb_ne hcab_ne
    have h11 := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(1481059218750, 0), (8125152000, 0), (212269710033900, 0), (0, 68127581042640), (1503811688400000, 0), (443228708160000, 0)], [(0, 33537293341175), (0, 215112779798120), (1621180249888500, 0), (0, 2768165301054384), (0, 1592849180160000), (0, 196213135104000)], [(301738246939405, 0), (0, 1532942861912392), (0, 599642592424704), (2015144486208000, 0), (0, 210974515920000), (0, 197910216000000)], [(0, 235380886656924), (1890863968855088, 0), (0, 2649706404552000), (1113253876224000, 0), (601564320000000, 0), (47628000000000, 0)], [(0, 323584248454000), (1811123613856000, 0), (280575342504000, 0), (0, 647583804000000), (0, 102060000000000)], [(140871969284000, 0), (0, 992302369704000), (867806316000000, 0), (0, 11718000000000)], [(103878936000000, 0), (0, 636035616000000), (76572000000000, 0)], [(1737000000000, 0), (0, 10422000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(95, 0), (28, 0)], [(0, 4)]] [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(155, 0), (0, 28)], [(4, 0)]] [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (1640625000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcab_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_L_r1_f2l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h20 := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have h21_raw := ll_r1_f21_raw s pa (-18260613 / 26300000 : ℝ) (1069 / 100 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hQ21 : (13150000 : ℝ) * (((6 * (-18260613 / 26300000 : ℝ) + (1069 / 100 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(85791661, 0), (0, 13150000), (0, 3167399796)], [(0, 655323466), (3167399796, 0), (5060646000, 0)], [(843441000, 0), (0, 5060646000)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 2407278079581), (0, 0), (199385960600616, 0)], [(24673526768711, 0), (0, 197931070900616), (0, 316828095177000)], [(0, 15034870054500), (318527732677000, 0), (0, 372088101000000)], [(0, 93239358500000), (372088101000000, 0), (632580750000000, 0)], [(105430125000000, 0), (0, 632580750000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 6575 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]])
          (PS1D_PolyReflect.scale2 2 (PS1D_PolyReflect.mul2 [[(85791661, 0), (0, 13150000), (0, 3167399796)], [(0, 655323466), (3167399796, 0), (5060646000, 0)], [(843441000, 0), (0, 5060646000)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (2054687500000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(0, 2407278079581), (0, 0), (199385960600616, 0)], [(24673526768711, 0), (0, 197931070900616), (0, 316828095177000)], [(0, 15034870054500), (318527732677000, 0), (0, 372088101000000)], [(0, 93239358500000), (372088101000000, 0), (632580750000000, 0)], [(105430125000000, 0), (0, 632580750000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 101182635699180), (147556134289368, 0), (18227145719203980, 0), (0, 9319385727016848), (103955089500000000, 0), (30639394800000000, 0)], [(1024027759954331, 0), (0, 19645325308494488), (22913097329627112, 0), (0, 176115048958644000), (0, 165426789600000000), (0, 29824200000000000)], [(5852237686701144, 0), (0, 9983969201984264), (0, 45014650152264000), (239748102228000000, 0), (65565900000000000, 0)], [(0, 21491201051918000), (118886535448908000, 0), (0, 152257782000000), (0, 56294361000000000)], [(17185376241000000, 0), (0, 107247643146000000), (22846284000000000, 0)], [(382270500000000, 0), (0, 2293623000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 6575 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(95, 0), (28, 0)], [(0, 4)]] [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(155, 0), (0, 28)], [(4, 0)]] [[(0, 2407278079581), (0, 0), (199385960600616, 0)], [(24673526768711, 0), (0, 197931070900616), (0, 316828095177000)], [(0, 15034870054500), (318527732677000, 0), (0, 372088101000000)], [(0, 93239358500000), (372088101000000, 0), (632580750000000, 0)], [(105430125000000, 0), (0, 632580750000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (513671875000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B3b1_L_rc {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (107 / 1000 : ℝ) ≤ s) (hs_hi : s ≤ (29 / 250 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : pa ≤ s / 2)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-18260613 / 26300000 : ℝ) + (1069 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (6 * (-18260613 / 26300000 : ℝ) + (1069 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-18260613 / 26300000 : ℝ) + (1069 / 100 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -39*pa/500 - s/500 + 31/50
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(310, 0), (0, 39)], [(0, 1)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(190, 0), (39, 0)], [(1, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_L_rc_f11 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_L_rc_f20 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have hpos : 0 < f2_0 * (llDF s * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcb_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_L_rc_f1l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h10 := ll_rc_f10_eq s pa hDF_ne hDp0_ne hcb_ne
    have h11 := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2962118437500, 0), (8749129676000, 0), (355340262367800, 0), (1012587053049180, 0), (0, 786335081580000), (0, 1049432947920000), (0, 189287280000000)], [(0, 71440881276350), (0, 543357919071535), (931796297838120, 0), (10854758915325108, 0), (1998331224012000, 0), (0, 1292624518752000), (0, 334702368000000)], [(677265504351025, 0), (0, 444767109413541), (0, 19041474494430336), (384069757554000, 0), (4089300475536000, 0), (259941150000000, 0), (0, 132678000000000)], [(0, 1346888922384519), (9430893167863228, 0), (0, 5036962689204000), (0, 10122637666680000), (1219954662000000, 0), (394632000000000, 0)], [(0, 823646145598000), (2694565568164000, 0), (13283876718720000, 0), (0, 4275809055000000), (0, 184599000000000)], [(872955294554000, 0), (0, 6167825604324000), (5630034024000000, 0), (0, 278775000000000)], [(410974735500000, 0), (0, 2498549913000000), (196209000000000, 0)], [(0, 868500000000), (5211000000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(190, 0), (39, 0)], [(1, 0)]] [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(310, 0), (0, 39)], [(0, 1)]] [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (6562500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcb_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_L_rc_f2l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h20 := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have h21_raw := ll_rc_f21_raw s pa (-18260613 / 26300000 : ℝ) (1069 / 100 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne
    have hQ21 : (13150000 : ℝ) * (((6 * (-18260613 / 26300000 : ℝ) + (1069 / 100 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(85791661, 0), (0, 13150000), (0, 3167399796)], [(0, 655323466), (3167399796, 0), (5060646000, 0)], [(843441000, 0), (0, 5060646000)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 2407278079581), (0, 7101115279000), (165046484550616, 0), (495446206344000, 0)], [(28224084408211, 0), (0, 101281951401616), (0, 1032803204693000), (0, 113603295000000)], [(0, 54774560791500), (565575728349000, 0), (0, 201683158500000), (0, 1265161500000000)], [(0, 99700354750000), (104426203500000, 0), (2530323000000000, 0)], [(210860250000000, 0), (0, 1265161500000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 6575 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]])
          (PS1D_PolyReflect.scale2 2 (PS1D_PolyReflect.mul2 [[(85791661, 0), (0, 13150000), (0, 3167399796)], [(0, 655323466), (3167399796, 0), (5060646000, 0)], [(843441000, 0), (0, 5060646000)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (4109375000000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(0, 2407278079581), (0, 7101115279000), (165046484550616, 0), (495446206344000, 0)], [(28224084408211, 0), (0, 101281951401616), (0, 1032803204693000), (0, 113603295000000)], [(0, 54774560791500), (565575728349000, 0), (0, 201683158500000), (0, 1265161500000000)], [(0, 99700354750000), (104426203500000, 0), (2530323000000000, 0)], [(210860250000000, 0), (0, 1265161500000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 202365271398360), (0, 391423087622666), (32725282915613960, 0), (85483864033673676, 0), (0, 50426503093116000), (0, 3950996400000000)], [(2393958128978816, 0), (0, 29040796246003739), (0, 148827366051110992), (245150052234633000, 0), (24265160055000000, 0), (0, 4615650000000000)], [(7484835716058339, 0), (105166115994270816, 0), (0, 503655486413718000), (0, 544985209873500000), (33068173500000000, 0)], [(0, 69811031022633500), (224313098582451000, 0), (1043709096372000000, 0), (0, 51675160500000000)], [(85873277679750000, 0), (0, 518935677403500000), (22608400500000000, 0)], [(0, 102372750000000), (614236500000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 6575 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(190, 0), (39, 0)], [(1, 0)]] [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(310, 0), (0, 39)], [(0, 1)]] [[(0, 2407278079581), (0, 7101115279000), (165046484550616, 0), (495446206344000, 0)], [(28224084408211, 0), (0, 101281951401616), (0, 1032803204693000), (0, 113603295000000)], [(0, 54774560791500), (565575728349000, 0), (0, 201683158500000), (0, 1265161500000000)], [(0, 99700354750000), (104426203500000, 0), (2530323000000000, 0)], [(210860250000000, 0), (0, 1265161500000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (2054687500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

end MathStudio.PS1D_Wave3B_Dispatch
