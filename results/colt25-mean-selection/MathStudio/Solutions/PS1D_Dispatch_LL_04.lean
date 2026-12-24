import MathStudio.Solutions.PS1D_Dispatch_LL_03

namespace MathStudio.PS1D_Wave3B_Dispatch

lemma lemma8_ll_cell_B4_L_rc {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (1 / 8 : ℝ) ≤ s) (hs_hi : s ≤ (3 / 20 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : pa ≤ s / 2)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := 38*pa/125 + 221*s/100 + 157/500
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(157, 0), (152, 0)], [(1105, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(343, 0), (0, 152)], [(0, 1105)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_L_rc_f11 hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have hid := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_L_rc_f20 hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have hid := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have hpos : 0 < f2_0 * (llDF s * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcb_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_L_rc_f1l hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have h10 := ll_rc_f10_eq s pa hDF_ne hDp0_ne hcb_ne
    have h11 := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(3006516589500, 0), (8824672532000, 0), (147955735237660, 0), (618748347245760, 0), (0, 471010345200000), (0, 1168753501440000), (737735040000000, 0)], [(0, 95376668052695), (0, 383870333491180), (3615066636893936, 0), (15188010575266656, 0), (5329372782960000, 0), (1083316139136000, 0), (1304481024000000, 0)], [(955593246316308, 0), (0, 2121272359964808), (0, 29632237029950716), (0, 8514366394500000), (0, 198860515632000), (4750570944000000, 0), (517104000000000, 0)], [(0, 2290380041500505), (14566118934613060, 0), (7578425034502000, 0), (0, 4778986045392000), (0, 19527192162000000), (2207898000000000, 0)], [(543227441112000, 0), (0, 3048319455230000), (1092343438368000, 0), (15294382308000000, 0), (0, 10518390000000000)], [(0, 360200980670000), (1404917345520000, 0), (115584021000000, 0), (6586515000000000, 0)], [(289446772500000, 0), (0, 2897518635000000), (6965028000000000, 0)], [(959692500000000, 0), (0, 5758155000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(343, 0), (0, 152)], [(0, 1105)]] [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(157, 0), (152, 0)], [(1105, 0)]] [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (6562500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcb_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_L_rc_f2l hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have h20 := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have h21_raw := ll_rc_f21_raw s pa (-28539 / 91250 : ℝ) (208 / 25 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne
    have hQ21 : (45625 : ℝ) * (((6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(293983, 0), (0, 45625), (0, 10857138)], [(0, 2143498), (10857138, 0), (13665600, 0)], [(2277600, 0), (0, 13665600)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 129366572073), (0, 381612307000), (9008578023568, 0), (27050470512000, 0)], [(1408077592783, 0), (0, 5899891086568), (0, 52088675777600), (6492537600000, 0)], [(0, 2033104482600), (28305367365600, 0), (0, 31515628800000), (0, 54662400000000)], [(0, 6355587700000), (15912691200000, 0), (109324800000000, 0)], [(9110400000000, 0), (0, 54662400000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 365 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]])
          (PS1D_PolyReflect.scale2 32 (PS1D_PolyReflect.mul2 [[(293983, 0), (0, 45625), (0, 10857138)], [(0, 2143498), (10857138, 0), (13665600, 0)], [(2277600, 0), (0, 13665600)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (228125000000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(0, 129366572073), (0, 381612307000), (9008578023568, 0), (27050470512000, 0)], [(1408077592783, 0), (0, 5899891086568), (0, 52088675777600), (6492537600000, 0)], [(0, 2033104482600), (28305367365600, 0), (0, 31515628800000), (0, 54662400000000)], [(0, 6355587700000), (15912691200000, 0), (109324800000000, 0)], [(9110400000000, 0), (0, 54662400000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(34196092483884, 0), (57055162289824, 0), (0, 623566409460244), (673729805985216, 0), (4747751691744000, 0), (854835840000000, 0)], [(0, 734931629755879), (0, 893666644455260), (23522082140000924, 0), (54949645969264800, 0), (0, 4230712924800000), (998640000000000, 0)], [(5748295173460965, 0), (0, 12769107290942340), (0, 149173786038646800), (0, 62820517959600000), (2446405200000000, 0)], [(0, 15080154537998000), (79301103691938000, 0), (129325748318400000, 0), (0, 28361507400000000)], [(9092761816500000, 0), (0, 66541482774000000), (45389239200000000, 0)], [(3412129500000000, 0), (0, 20472777000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 365 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(343, 0), (0, 152)], [(0, 1105)]] [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(157, 0), (152, 0)], [(1105, 0)]] [[(0, 129366572073), (0, 381612307000), (9008578023568, 0), (27050470512000, 0)], [(1408077592783, 0), (0, 5899891086568), (0, 52088675777600), (6492537600000, 0)], [(0, 2033104482600), (28305367365600, 0), (0, 31515628800000), (0, 54662400000000)], [(0, 6355587700000), (15912691200000, 0), (109324800000000, 0)], [(9110400000000, 0), (0, 54662400000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (114062500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B4_R_r1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (1 / 8 : ℝ) ≤ s) (hs_hi : s ≤ (3 / 20 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : s / 2 ≤ pa)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -379*pa/500 + 137*s/50 + 157/500
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(157, 0), (0, 379)], [(1370, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(343, 0), (379, 0)], [(0, 1370)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_R_r1_f11 hs_lo hs_hi hhalf hpa_hi
    have hid := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_R_r1_f20 hs_lo hs_hi hhalf hpa_hi
    have hid := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have hpos : 0 < f2_0 * (llDF s * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcab_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_R_r1_f1l hs_lo hs_hi hhalf hpa_hi
    have h10 := ll_r1_f10_eq s pa hDF_ne hDp0_ne hcb_ne hcab_ne
    have h11 := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(3006516589500, 0), (109979736000, 0), (52270852227660, 0), (0, 922155471970020), (5429551674960000, 0), (5999417156880000, 0)], [(0, 91019176562695), (0, 114665014715495), (8215969808734416, 0), (0, 8380592143220412), (0, 35782412045184000), (0, 2655884935872000)], [(844834848990533, 0), (0, 7130874976086097), (0, 8648402098551228), (53307449450352000, 0), (13029901529904000, 0), (0, 2678856138000000)], [(0, 742795164455970), (11650515639778640, 0), (0, 27133619340636000), (0, 19119257347896000), (15839512416000000, 0), (644679000000000, 0)], [(0, 668318005748000), (3613194433054000, 0), (9762072207984000, 0), (0, 24905419659000000), (0, 3619728000000000)], [(0, 394481663480000), (0, 1217802952620000), (15113274111000000, 0), (4317934500000000, 0)], [(526997205000000, 0), (0, 3533091480000000), (2226649500000000, 0)], [(594922500000000, 0), (0, 3569535000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(343, 0), (379, 0)], [(0, 1370)]] [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(157, 0), (0, 379)], [(1370, 0)]] [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (3281250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcab_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_R_r1_f2l hs_lo hs_hi hhalf hpa_hi
    have h20 := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have h21_raw := ll_r1_f21_raw s pa (-28539 / 91250 : ℝ) (208 / 25 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hQ21 : (45625 : ℝ) * (((6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(293983, 0), (0, 45625), (0, 10857138)], [(0, 2143498), (10857138, 0), (13665600, 0)], [(2277600, 0), (0, 13665600)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 129366572073), (0, 0), (10914875933568, 0)], [(1217271439283, 0), (0, 10834110193568), (0, 13022610009600)], [(0, 42569406600), (13116962509600, 0), (0, 21776822400000)], [(0, 5146592900000), (21776822400000, 0), (27331200000000, 0)], [(4555200000000, 0), (0, 27331200000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 365 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]])
          (PS1D_PolyReflect.scale2 32 (PS1D_PolyReflect.mul2 [[(293983, 0), (0, 45625), (0, 10857138)], [(0, 2143498), (10857138, 0), (13665600, 0)], [(2277600, 0), (0, 13665600)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (114062500000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(0, 129366572073), (0, 0), (10914875933568, 0)], [(1217271439283, 0), (0, 10834110193568), (0, 13022610009600)], [(0, 42569406600), (13116962509600, 0), (0, 21776822400000)], [(0, 5146592900000), (21776822400000, 0), (27331200000000, 0)], [(4555200000000, 0), (0, 27331200000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(34196092483884, 0), (109257389093952, 0), (0, 827380158206244), (0, 6944449181840532), (20835953460000000, 0), (23022817380000000, 0)], [(0, 760888604122199), (0, 263603349586723), (42259046513789292, 0), (0, 22162382259021600), (0, 148483813320000000), (0, 22410270000000000)], [(5482796287752810, 0), (0, 33232326568117360), (0, 80203266878630400), (222137163969600000, 0), (127073655000000000, 0)], [(0, 8575913929042000), (81916205844252000, 0), (0, 76222693017600000), (0, 199285444800000000)], [(0, 829341573000000), (0, 22514965812000000), (127565353800000000, 0)], [(5490549000000000, 0), (0, 32943294000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 365 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(343, 0), (379, 0)], [(0, 1370)]] [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(157, 0), (0, 379)], [(1370, 0)]] [[(0, 129366572073), (0, 0), (10914875933568, 0)], [(1217271439283, 0), (0, 10834110193568), (0, 13022610009600)], [(0, 42569406600), (13116962509600, 0), (0, 21776822400000)], [(0, 5146592900000), (21776822400000, 0), (27331200000000, 0)], [(4555200000000, 0), (0, 27331200000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (57031250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B4_R_rc {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (1 / 8 : ℝ) ≤ s) (hs_hi : s ≤ (3 / 20 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : s / 2 ≤ pa)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -82*pa/125 - 93*s/125 + 93/125
  have hLnum : (125 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(93, 0), (0, 82)], [(0, 93)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (125 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(32, 0), (82, 0)], [(93, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_R_rc_f11 hs_lo hs_hi hhalf hpa_hi
    have hid := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_R_rc_f20 hs_lo hs_hi hhalf hpa_hi
    have hid := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have hpos : 0 < f2_0 * (llDF s * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcb_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_R_rc_f1l hs_lo hs_hi hhalf hpa_hi
    have h10 := ll_rc_f10_eq s pa hDF_ne hDp0_ne hcb_ne
    have h11 := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(736031757375, 0), (2194980213000, 0), (109889891869840, 0), (221398002960840, 0), (0, 454141895400000), (0, 422893668960000), (0, 397988640000000)], [(0, 15440952349680), (0, 160178157080770), (32526351636524, 0), (2823346410869304, 0), (674601090840000, 0), (0, 5182301376000), (0, 703733184000000)], [(144097984912572, 0), (79345441474078, 0), (0, 4063455445506508), (285840746424000, 0), (776149057728000, 0), (1016642340000000, 0), (0, 278964000000000)], [(0, 254712624231267), (1855363188106204, 0), (0, 2121832032410000), (0, 2213699693760000), (946826946000000, 0), (520506000000000, 0)], [(0, 323510995566000), (1235678992034000, 0), (3957868994040000, 0), (0, 2482986510000000), (539568000000000, 0)], [(321679644522000, 0), (0, 2180877055632000), (1957948317000000, 0), (0, 1040175000000000)], [(115253401500000, 0), (0, 653927409000000), (0, 225558000000000)], [(0, 80770500000000), (484623000000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(32, 0), (82, 0)], [(93, 0)]] [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(93, 0), (0, 82)], [(0, 93)]] [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (1640625000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcb_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_R_rc_f2l hs_lo hs_hi hhalf hpa_hi
    have h20 := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have h21_raw := ll_rc_f21_raw s pa (-28539 / 91250 : ℝ) (208 / 25 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne
    have hQ21 : (45625 : ℝ) * (((6 * (-28539 / 91250 : ℝ) + (208 / 25 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(293983, 0), (0, 45625), (0, 10857138)], [(0, 2143498), (10857138, 0), (13665600, 0)], [(2277600, 0), (0, 13665600)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 129366572073), (0, 381612307000), (9008578023568, 0), (27050470512000, 0)], [(1408077592783, 0), (0, 5899891086568), (0, 52088675777600), (6492537600000, 0)], [(0, 2033104482600), (28305367365600, 0), (0, 31515628800000), (0, 54662400000000)], [(0, 6355587700000), (15912691200000, 0), (109324800000000, 0)], [(9110400000000, 0), (0, 54662400000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 365 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]])
          (PS1D_PolyReflect.scale2 32 (PS1D_PolyReflect.mul2 [[(293983, 0), (0, 45625), (0, 10857138)], [(0, 2143498), (10857138, 0), (13665600, 0)], [(2277600, 0), (0, 13665600)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (228125000000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(0, 129366572073), (0, 381612307000), (9008578023568, 0), (27050470512000, 0)], [(1408077592783, 0), (0, 5899891086568), (0, 52088675777600), (6492537600000, 0)], [(0, 2033104482600), (28305367365600, 0), (0, 31515628800000), (0, 54662400000000)], [(0, 6355587700000), (15912691200000, 0), (109324800000000, 0)], [(9110400000000, 0), (0, 54662400000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 6945923221509), (3149352831016, 0), (729461727809744, 0), (780675814690344, 0), (0, 3781899733704000), (0, 461161440000000)], [(98290285609523, 0), (0, 693074327164130), (0, 4043604124998388), (6715713128467200, 0), (3685906696800000, 0), (0, 538740000000000)], [(0, 263552300161689), (3340207290386244, 0), (0, 1521802223192400), (0, 7928396245200000), (1985716800000000, 0)], [(0, 101000845773200), (0, 1830253692670800), (7609556340000000, 0), (0, 632165400000000)], [(568951751100000, 0), (0, 2618730651600000), (0, 2537859600000000)], [(0, 287174700000000), (1723048200000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 365 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(32, 0), (82, 0)], [(93, 0)]] [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(93, 0), (0, 82)], [(0, 93)]] [[(0, 129366572073), (0, 381612307000), (9008578023568, 0), (27050470512000, 0)], [(1408077592783, 0), (0, 5899891086568), (0, 52088675777600), (6492537600000, 0)], [(0, 2033104482600), (28305367365600, 0), (0, 31515628800000), (0, 54662400000000)], [(0, 6355587700000), (15912691200000, 0), (109324800000000, 0)], [(9110400000000, 0), (0, 54662400000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (28515625000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B5_L_r1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (3 / 20 : ℝ) ≤ s) (hs_hi : s ≤ (1 / 4 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : pa ≤ s / 2)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -79*pa/500 - 479*s/250 + 9/10
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(450, 0), (0, 79)], [(0, 958)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(50, 0), (79, 0)], [(958, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_L_r1_f11 hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have hid := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_L_r1_f20 hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have hid := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have hpos : 0 < f2_0 * (llDF s * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcab_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_L_r1_f1l hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have h10 := ll_r1_f10_eq s pa hDF_ne hDp0_ne hcb_ne hcab_ne
    have h11 := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2921492677500, 0), (22924536000, 0), (765177325281000, 0), (0, 192217103656020), (791479836000000, 0), (1250538140880000, 0)], [(0, 45245835617250), (0, 768005007369335), (133816325108580, 0), (0, 1083719265432012), (12377201457600000, 0), (0, 553601345472000)], [(425764829895880, 0), (50627239825439, 0), (2156383798233588, 0), (0, 27584830280016000), (0, 5846502866400000), (0, 558389538000000)], [(0, 279954195189202), (0, 1784329939498576), (10453410342684000, 0), (14906266482312000, 0), (0, 5524734600000000), (134379000000000, 0)], [(0, 646798583182000), (3759107109118000, 0), (0, 5772452883048000), (13166484273000000, 0), (1360800000000000, 0)], [(770273227732000, 0), (0, 2658083435892000), (0, 7257723417000000), (0, 3330571500000000)], [(0, 4990797000000), (140057532000000, 0), (0, 660676500000000)], [(0, 416011500000000), (2496069000000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(50, 0), (79, 0)], [(958, 0)]] [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(450, 0), (0, 79)], [(0, 958)]] [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (3281250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcab_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_L_r1_f2l hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have h20 := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have h21_raw := ll_r1_f21_raw s pa (0 : ℝ) (319 / 50 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hQ21 : (50 : ℝ) * (((6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(319, 0), (0, 50), (0, 11784)], [(0, 2233), (11784, 0), (11484, 0)], [(1914, 0), (0, 11484)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 345220989), (0, 0), (29572282560, 0)], [(2995439807, 0), (0, 29351006560), (0, 25443490560)], [(1659651240, 0), (25701990560, 0), (0, 62199240000)], [(0, 14038040000), (62199240000, 0), (57420000000, 0)], [(9570000000, 0), (0, 57420000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]])
          (PS1D_PolyReflect.scale2 80 (PS1D_PolyReflect.mul2 [[(319, 0), (0, 50), (0, 11784)], [(0, 2233), (11784, 0), (11484, 0)], [(1914, 0), (0, 11484)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (312500000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(0, 345220989), (0, 0), (29572282560, 0)], [(2995439807, 0), (0, 29351006560), (0, 25443490560)], [(1659651240, 0), (25701990560, 0), (0, 62199240000)], [(0, 14038040000), (62199240000, 0), (57420000000, 0)], [(9570000000, 0), (0, 57420000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 133580746500), (61667001840, 0), (12292704004200, 0), (0, 3939630895764), (8321400000000, 0), (13147812000000, 0)], [(1873281243530, 0), (0, 12791982642207), (0, 50399564664564), (0, 6475512329760), (125651016000000, 0), (0, 12798000000000)], [(0, 5747704024414), (54932350886368, 0), (84383209818240, 0), (0, 284448644040000), (0, 128889000000000)], [(3780171284080, 0), (0, 85081142828480), (146079459960000, 0), (301679820000000, 0)], [(7640654320000, 0), (488326080000, 0), (0, 206379180000000)], [(0, 7731060000000), (46386360000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(50, 0), (79, 0)], [(958, 0)]] [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(450, 0), (0, 79)], [(0, 958)]] [[(0, 345220989), (0, 0), (29572282560, 0)], [(2995439807, 0), (0, 29351006560), (0, 25443490560)], [(1659651240, 0), (25701990560, 0), (0, 62199240000)], [(0, 14038040000), (62199240000, 0), (57420000000, 0)], [(9570000000, 0), (0, 57420000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (156250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B5_L_rc {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (3 / 20 : ℝ) ≤ s) (hs_hi : s ≤ (1 / 4 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : pa ≤ s / 2)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -41*pa/500 - 977*s/500 + 9/10
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(450, 0), (0, 41)], [(0, 977)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(50, 0), (41, 0)], [(977, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_L_rc_f11 hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have hid := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_L_rc_f20 hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have hid := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have hpos : 0 < f2_0 * (llDF s * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcb_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_L_rc_f1l hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have h10 := ll_rc_f10_eq s pa hDF_ne hDp0_ne hcb_ne
    have h11 := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2921492677500, 0), (8629870044000, 0), (544955989781000, 0), (1606961260200420, 0), (0, 338019179220000), (0, 376466514480000), (0, 198994320000000)], [(0, 49549308371250), (0, 662658667146465), (0, 1622567225946080), (5520243696296652, 0), (0, 2400213815532000), (0, 4810583318688000), (0, 351866592000000)], [(428146993659445, 0), (936925774080381, 0), (0, 8995704044546408), (10009046751030000, 0), (9365261390640000, 0), (0, 7593002046000000), (0, 139482000000000)], [(0, 508904870035063), (5059125645129756, 0), (0, 16911822452104000), (0, 16858767051432000), (22649070942000000, 0), (0, 2905308000000000)], [(0, 2035406096566000), (7610232025800000, 0), (25135149288528000, 0), (0, 22154056857000000), (9766467000000000, 0)], [(1961216689258000, 0), (0, 12854891485548000), (10326177054000000, 0), (0, 5167935000000000)], [(522546583500000, 0), (0, 2027798001000000), (0, 6644889000000000)], [(0, 848524500000000), (5091147000000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(50, 0), (41, 0)], [(977, 0)]] [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(450, 0), (0, 41)], [(0, 977)]] [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (6562500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcb_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_L_rc_f2l hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have h20 := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have h21_raw := ll_rc_f21_raw s pa (0 : ℝ) (319 / 50 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne
    have hQ21 : (50 : ℝ) * (((6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(319, 0), (0, 50), (0, 11784)], [(0, 2233), (11784, 0), (11484, 0)], [(1914, 0), (0, 11484)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 345220989), (0, 1018351000), (24349548560, 0), (73133040000, 0)], [(3504615307, 0), (0, 16794159560), (0, 131007050560), (46536960000, 0)], [(0, 3313088760), (70646670560, 0), (0, 132004680000), (0, 114840000000)], [(0, 19261120000), (66327720000, 0), (229680000000, 0)], [(19140000000, 0), (0, 114840000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]])
          (PS1D_PolyReflect.scale2 80 (PS1D_PolyReflect.mul2 [[(319, 0), (0, 50), (0, 11784)], [(0, 2233), (11784, 0), (11484, 0)], [(1914, 0), (0, 11484)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (625000000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(0, 345220989), (0, 1018351000), (24349548560, 0), (73133040000, 0)], [(3504615307, 0), (0, 16794159560), (0, 131007050560), (46536960000, 0)], [(0, 3313088760), (70646670560, 0), (0, 132004680000), (0, 114840000000)], [(0, 19261120000), (66327720000, 0), (229680000000, 0)], [(19140000000, 0), (0, 114840000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 133580746500), (0, 362039106640), (10289431944200, 0), (28974752327844, 0), (0, 5664465204000), (0, 631728000000)], [(2085134297770, 0), (0, 5470129072153), (0, 90121828573976), (0, 76566705305040), (0, 11078673360000), (0, 738000000000)], [(0, 8907812794441), (49752282812292, 0), (177297091828160, 0), (53455683960000, 0), (0, 15460560000000)], [(12186473395520, 0), (0, 92359266279120), (0, 71733698160000), (48610800000000, 0)], [(0, 2313238760000), (32567695560000, 0), (0, 47887920000000)], [(0, 2579280000000), (15475680000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(50, 0), (41, 0)], [(977, 0)]] [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(450, 0), (0, 41)], [(0, 977)]] [[(0, 345220989), (0, 1018351000), (24349548560, 0), (73133040000, 0)], [(3504615307, 0), (0, 16794159560), (0, 131007050560), (46536960000, 0)], [(0, 3313088760), (70646670560, 0), (0, 132004680000), (0, 114840000000)], [(0, 19261120000), (66327720000, 0), (229680000000, 0)], [(19140000000, 0), (0, 114840000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (312500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B5_R_r1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (3 / 20 : ℝ) ≤ s) (hs_hi : s ≤ (1 / 4 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : s / 2 ≤ pa)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -171*pa/250 - 823*s/500 + 9/10
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(450, 0), (0, 342)], [(0, 823)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(50, 0), (342, 0)], [(823, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_R_r1_f11 hs_lo hs_hi hhalf hpa_hi
    have hid := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_R_r1_f20 hs_lo hs_hi hhalf hpa_hi
    have hid := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have hpos : 0 < f2_0 * (llDF s * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcab_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_R_r1_f1l hs_lo hs_hi hhalf hpa_hi
    have h10 := ll_r1_f10_eq s pa hDF_ne hDp0_ne hcb_ne hcab_ne
    have h11 := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2921492677500, 0), (99242928000, 0), (765177325281000, 0), (0, 832129739877960), (791479836000000, 0), (5413722078240000, 0)], [(0, 45285010457250), (0, 808485278536830), (1090181080331820, 0), (443659581750024, 0), (2126583985680000, 0), (0, 2396603293056000)], [(446543676312655, 0), (0, 217144805189358), (0, 140807462551668), (0, 19433586313728000), (0, 838288779552000), (0, 2417331924000000)], [(0, 307944973754137), (0, 989792270536356), (8425382791896000, 0), (10737862552080000, 0), (0, 703518858000000), (581742000000000, 0)], [(0, 655941933517000), (3871949897880000, 0), (0, 4814183263320000), (8686964070000000, 0), (236439000000000, 0)], [(707540812942000, 0), (0, 2675539369152000), (0, 5490756405000000), (0, 3109185000000000)], [(33237355500000, 0), (0, 223870383000000), (146677500000000, 0)], [(0, 357387750000000), (2144326500000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(50, 0), (342, 0)], [(823, 0)]] [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(450, 0), (0, 342)], [(0, 823)]] [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (3281250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcab_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_R_r1_f2l hs_lo hs_hi hhalf hpa_hi
    have h20 := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have h21_raw := ll_r1_f21_raw s pa (0 : ℝ) (319 / 50 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hQ21 : (50 : ℝ) * (((6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(319, 0), (0, 50), (0, 11784)], [(0, 2233), (11784, 0), (11484, 0)], [(1914, 0), (0, 11484)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 345220989), (0, 0), (29572282560, 0)], [(2995439807, 0), (0, 29351006560), (0, 25443490560)], [(1659651240, 0), (25701990560, 0), (0, 62199240000)], [(0, 14038040000), (62199240000, 0), (57420000000, 0)], [(9570000000, 0), (0, 57420000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]])
          (PS1D_PolyReflect.scale2 80 (PS1D_PolyReflect.mul2 [[(319, 0), (0, 50), (0, 11784)], [(0, 2233), (11784, 0), (11484, 0)], [(1914, 0), (0, 11484)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (312500000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(0, 345220989), (0, 0), (29572282560, 0)], [(2995439807, 0), (0, 29351006560), (0, 25443490560)], [(1659651240, 0), (25701990560, 0), (0, 62199240000)], [(0, 14038040000), (62199240000, 0), (57420000000, 0)], [(9570000000, 0), (0, 57420000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 133580746500), (266963476320, 0), (12292704004200, 0), (0, 17055110966472), (8321400000000, 0), (56918376000000, 0)], [(1767900923930, 0), (0, 14750010444686), (0, 30666281537196), (26090171939520, 0), (17668260000000, 0), (0, 55404000000000)], [(0, 4742632718959), (51176839267588, 0), (35305256283360, 0), (0, 205940419920000), (0, 19440000000000)], [(2282335111480, 0), (0, 67574873042880), (135838690440000, 0), (199017360000000, 0)], [(7181378920000, 0), (0, 5497346520000), (0, 164023020000000)], [(0, 6641610000000), (39849660000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(50, 0), (342, 0)], [(823, 0)]] [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(450, 0), (0, 342)], [(0, 823)]] [[(0, 345220989), (0, 0), (29572282560, 0)], [(2995439807, 0), (0, 29351006560), (0, 25443490560)], [(1659651240, 0), (25701990560, 0), (0, 62199240000)], [(0, 14038040000), (62199240000, 0), (57420000000, 0)], [(9570000000, 0), (0, 57420000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (156250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B5_R_rc {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (3 / 20 : ℝ) ≤ s) (hs_hi : s ≤ (1 / 4 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : s / 2 ≤ pa)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -149*pa/250 - 849*s/500 + 9/10
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(450, 0), (0, 298)], [(0, 849)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(50, 0), (298, 0)], [(849, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_R_rc_f11 hs_lo hs_hi hhalf hpa_hi
    have hid := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_R_rc_f20 hs_lo hs_hi hhalf hpa_hi
    have hid := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have hpos : 0 < f2_0 * (llDF s * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcb_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_R_rc_f1l hs_lo hs_hi hhalf hpa_hi
    have h10 := ll_rc_f10_eq s pa hDF_ne hDp0_ne hcb_ne
    have h11 := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2921492677500, 0), (8704447332000, 0), (545175981781000, 0), (1258884103334760, 0), (0, 1434092933160000), (0, 1215104617440000), (0, 1446348960000000)], [(0, 49586451923250), (0, 702434998028770), (0, 1229236762414780), (8331777124540056, 0), (201285683064000, 0), (0, 1930169110464000), (0, 2557469376000000)], [(447903202410165, 0), (1008145595298358, 0), (0, 11124422830641628), (6260605570584000, 0), (5757645504096000, 0), (0, 465513804000000), (0, 1013796000000000)], [(0, 598941367376631), (5279306074754572, 0), (0, 14538867476690000), (0, 12358028965248000), (14752475370000000, 0), (153090000000000, 0)], [(0, 1896932258742000), (7374582822074000, 0), (21793895205192000, 0), (0, 18739512198000000), (7176384000000000, 0)], [(1818682346346000, 0), (0, 12003152652576000), (10156022145000000, 0), (0, 6332715000000000)], [(523860439500000, 0), (0, 2408645637000000), (0, 4407102000000000)], [(0, 737356500000000), (4424139000000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(50, 0), (298, 0)], [(849, 0)]] [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(450, 0), (0, 298)], [(0, 849)]] [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (6562500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcb_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B5_R_rc_f2l hs_lo hs_hi hhalf hpa_hi
    have h20 := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have h21_raw := ll_rc_f21_raw s pa (0 : ℝ) (319 / 50 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne
    have hQ21 : (50 : ℝ) * (((6 * (0 : ℝ) + (319 / 50 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(319, 0), (0, 50), (0, 11784)], [(0, 2233), (11784, 0), (11484, 0)], [(1914, 0), (0, 11484)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 345220989), (0, 1018351000), (24349548560, 0), (73133040000, 0)], [(3504615307, 0), (0, 16794159560), (0, 131007050560), (46536960000, 0)], [(0, 3313088760), (70646670560, 0), (0, 132004680000), (0, 114840000000)], [(0, 19261120000), (66327720000, 0), (229680000000, 0)], [(19140000000, 0), (0, 114840000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]])
          (PS1D_PolyReflect.scale2 80 (PS1D_PolyReflect.mul2 [[(319, 0), (0, 50), (0, 11784)], [(0, 2233), (11784, 0), (11484, 0)], [(1914, 0), (0, 11484)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (625000000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(0, 345220989), (0, 1018351000), (24349548560, 0), (73133040000, 0)], [(3504615307, 0), (0, 16794159560), (0, 131007050560), (46536960000, 0)], [(0, 3313088760), (70646670560, 0), (0, 132004680000), (0, 114840000000)], [(0, 19261120000), (66327720000, 0), (229680000000, 0)], [(19140000000, 0), (0, 114840000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 133580746500), (0, 161426201920), (10881210424200, 0), (18798834368232, 0), (0, 36341898312000), (0, 4591584000000)], [(1985218142890, 0), (0, 7974114198834), (0, 79760909251316), (6671624090880, 0), (21451117920000, 0), (0, 5364000000000)], [(0, 7807487337417), (53013371850564, 0), (109358282000560, 0), (0, 11174294400000), (166320000000, 0)], [(9249361106240, 0), (0, 78471068039440), (0, 23633091240000), (29207520000000, 0)], [(0, 773670120000), (20189211720000, 0), (0, 37458000000000)], [(0, 2241360000000), (13448160000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(50, 0), (298, 0)], [(849, 0)]] [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(450, 0), (0, 298)], [(0, 849)]] [[(0, 345220989), (0, 1018351000), (24349548560, 0), (73133040000, 0)], [(3504615307, 0), (0, 16794159560), (0, 131007050560), (46536960000, 0)], [(0, 3313088760), (70646670560, 0), (0, 132004680000), (0, 114840000000)], [(0, 19261120000), (66327720000, 0), (229680000000, 0)], [(19140000000, 0), (0, 114840000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (312500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

end MathStudio.PS1D_Wave3B_Dispatch
