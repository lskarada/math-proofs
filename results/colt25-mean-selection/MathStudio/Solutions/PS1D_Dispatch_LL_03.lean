import MathStudio.Solutions.PS1D_Dispatch_LL_02

namespace MathStudio.PS1D_Wave3B_Dispatch

lemma lemma8_ll_cell_B3b1_R_r1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (107 / 1000 : ℝ) ≤ s) (hs_hi : s ≤ (29 / 250 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : s / 2 ≤ pa)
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
  let lam0 : ℝ := 117*pa/500 - 79*s/500 + 31/50
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(310, 0), (117, 0)], [(0, 79)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(190, 0), (0, 117)], [(79, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_R_r1_f11 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_R_r1_f20 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have hpos : 0 < f2_0 * (llDF s * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcab_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_R_r1_f1l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h10 := ll_r1_f10_eq s pa hDF_ne hDp0_ne hcb_ne hcab_ne
    have h11 := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2962118437500, 0), (0, 33951528000), (424539420067800, 0), (284675963642460, 0), (3007623376800000, 0), (0, 1852062816240000)], [(0, 67049340674350), (0, 403597852706595), (2617654035778200, 0), (0, 6541032277251324), (3528573859440000, 0), (819890600256000, 0)], [(590085681743555, 0), (0, 2894049507656937), (301328205555312, 0), (0, 1275955044912000), (0, 3703695909984000), (826981974000000, 0)], [(0, 452723271572001), (3269454748683012, 0), (0, 3992705398404000), (4940624394792000, 0), (0, 1955502486000000), (0, 199017000000000)], [(0, 641276115581000), (3547894760298000, 0), (0, 54917905968000), (1624937193000000, 0), (532413000000000, 0)], [(322171494766000, 0), (0, 1972361113596000), (590405778000000, 0), (0, 162931500000000)], [(183121951500000, 0), (0, 1036015209000000), (0, 376299000000000)], [(0, 34305750000000), (205834500000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(190, 0), (0, 117)], [(79, 0)]] [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(310, 0), (117, 0)], [(0, 79)]] [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (3281250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcab_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_R_r1_f2l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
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
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 202365271398360), (0, 616573846852002), (36454291438407960, 0), (38941718930748972, 0), (207910179000000000, 0), (0, 128028899700000000)], [(2506533508593484, 0), (0, 29960898134747623), (0, 40215842952087936), (0, 518946608422809000), (134199668700000000, 0), (124622550000000000, 0)], [(7012634529731781, 0), (0, 8369487939287536), (159645193216992000, 0), (150180025383000000, 0), (0, 340315425000000000)], [(0, 34378341692744500), (150344356486317000, 0), (32840572296000000, 0), (371603022750000000, 0)], [(36398518771500000, 0), (0, 178384729554000000), (0, 201209202000000000)], [(0, 7549842375000000), (45299054250000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 6575 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(190, 0), (0, 117)], [(79, 0)]] [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(310, 0), (117, 0)], [(0, 79)]] [[(0, 2407278079581), (0, 0), (199385960600616, 0)], [(24673526768711, 0), (0, 197931070900616), (0, 316828095177000)], [(0, 15034870054500), (318527732677000, 0), (0, 372088101000000)], [(0, 93239358500000), (372088101000000, 0), (632580750000000, 0)], [(105430125000000, 0), (0, 632580750000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (1027343750000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B3b1_R_rc {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (107 / 1000 : ℝ) ≤ s) (hs_hi : s ≤ (29 / 250 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : s / 2 ≤ pa)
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
  let lam0 : ℝ := pa/5 - 7*s/50 + 31/50
  have hLnum : (50 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(31, 0), (10, 0)], [(0, 7)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (50 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(19, 0), (0, 10)], [(7, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_R_rc_f11 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_R_rc_f20 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have hpos : 0 < f2_0 * (llDF s * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcb_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_R_rc_f1l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h10 := ll_rc_f10_eq s pa hDF_ne hDp0_ne hcb_ne
    have h11 := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(296211843750, 0), (870879410000, 0), (35522127836780, 0), (120084668263800, 0), (0, 19351698120000), (0, 59585047200000), (48535200000000, 0)], [(0, 7142085858035), (0, 52184484713130), (71937207345208, 0), (933510320054280, 0), (59204366568000, 0), (0, 284939968320000), (85821120000000, 0)], [(66661567307134, 0), (0, 48348327239818), (0, 1789216793285876), (240948603000000, 0), (603848322864000, 0), (0, 359303364000000), (34020000000000, 0)], [(0, 129835362303633), (931270080958596, 0), (0, 631801288438000), (0, 1255467151008000), (548549046000000, 0), (0, 125874000000000)], [(0, 89829219880000), (282108194030000, 0), (1508809817232000, 0), (0, 611821458000000), (121392000000000, 0)], [(94979021378000, 0), (0, 662696133768000), (572119047000000, 0), (35235000000000, 0)], [(41026648500000, 0), (0, 229284891000000), (0, 101250000000000)], [(0, 6079500000000), (36477000000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(19, 0), (0, 10)], [(7, 0)]] [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(31, 0), (10, 0)], [(0, 7)]] [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (656250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcb_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b1_R_rc_f2l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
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
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 20236527139836), (0, 112393389713060), (3056448406750796, 0), (12235853511827160, 0), (6069529726440000, 0), (1013076000000000, 0)], [(275757860276333, 0), (0, 1939161054677186), (0, 18468337438510372), (0, 7551214087938000), (0, 14971384650000000), (1183500000000000, 0)], [(322740718101873, 0), (8832179373115212, 0), (0, 23657743442409000), (0, 19377248070000000), (0, 9337815000000000)], [(0, 5712453923184500), (17189588371407000, 0), (78087296044500000, 0), (19424785500000000, 0)], [(7855756508250000, 0), (0, 44035130074500000), (0, 15570126000000000)], [(0, 716609250000000), (4299655500000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 6575 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(19, 0), (0, 10)], [(7, 0)]] [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(31, 0), (10, 0)], [(0, 7)]] [[(0, 2407278079581), (0, 7101115279000), (165046484550616, 0), (495446206344000, 0)], [(28224084408211, 0), (0, 101281951401616), (0, 1032803204693000), (0, 113603295000000)], [(0, 54774560791500), (565575728349000, 0), (0, 201683158500000), (0, 1265161500000000)], [(0, 99700354750000), (104426203500000, 0), (2530323000000000, 0)], [(210860250000000, 0), (0, 1265161500000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (205468750000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B3b2_L_r1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (29 / 250 : ℝ) ≤ s) (hs_hi : s ≤ (1 / 8 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : pa ≤ s / 2)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := 47*pa/125 + 567*s/250 + 83/250
  have hLnum : (250 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(83, 0), (94, 0)], [(567, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (250 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(167, 0), (0, 94)], [(0, 567)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_L_r1_f11 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_L_r1_f20 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have hpos : 0 < f2_0 * (llDF s * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcab_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_L_r1_f1l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h10 := ll_r1_f10_eq s pa hDF_ne hDp0_ne hcb_ne hcab_ne
    have h11 := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(1501952466750, 0), (0, 27277296000), (37084501638540, 0), (228714022071720, 0), (2643542652240000, 0), (0, 1487982091680000)], [(0, 44782718355455), (0, 24440337497230), (3117907274501664, 0), (0, 5697902933054568), (0, 7245726835536000), (658715524992000, 0)], [(403322147601032, 0), (0, 3316611265534598), (0, 2075999900010156), (18646698872448000, 0), (1341038773872000, 0), (664412868000000, 0)], [(0, 347236346715727), (5126829231318724, 0), (0, 11762239608576000), (0, 5557582336176000), (2909625138000000, 0), (0, 159894000000000)], [(0, 328258117889000), (1684949168768000, 0), (4108766125104000, 0), (0, 8013396654000000), (0, 644679000000000)], [(0, 141133782618000), (0, 586784466792000), (5917064841000000, 0), (2013957000000000, 0)], [(232038490500000, 0), (0, 1436886693000000), (267934500000000, 0)], [(246219750000000, 0), (0, 1477318500000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(167, 0), (0, 94)], [(0, 567)]] [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(83, 0), (94, 0)], [(567, 0)]] [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (1640625000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcab_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_L_r1_f2l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h20 := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have h21_raw := ll_r1_f21_raw s pa (-41797 / 72500 : ℝ) (249 / 25 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hQ21 : (36250 : ℝ) * (((6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(235659, 0), (0, 36250), (0, 8701224)], [(0, 1775004), (8701224, 0), (12997800, 0)], [(2166300, 0), (0, 12997800)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 52601376717), (0, 0), (4379576970432, 0)], [(525702381087, 0), (0, 4347491950432), (0, 6428820062400)], [(0, 234652175400), (6466302562400, 0), (0, 8345115600000)], [(0, 2052995100000), (8345115600000, 0), (12997800000000, 0)], [(2166300000000, 0), (0, 12997800000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 145 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]])
          (PS1D_PolyReflect.scale2 16 (PS1D_PolyReflect.mul2 [[(235659, 0), (0, 36250), (0, 8701224)], [(0, 1775004), (8701224, 0), (12997800, 0)], [(2166300, 0), (0, 12997800)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (45312500000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(0, 52601376717), (0, 0), (4379576970432, 0)], [(525702381087, 0), (0, 4347491950432), (0, 6428820062400)], [(0, 234652175400), (6466302562400, 0), (0, 8345115600000)], [(0, 2052995100000), (8345115600000, 0), (12997800000000, 0)], [(2166300000000, 0), (0, 12997800000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(6176666440254, 0), (0, 10878676636128), (0, 127973961933684), (688321025310888, 0), (4030054020000000, 0), (0, 2268413640000000)], [(0, 129731391375673), (235518164834242, 0), (5318195048412396, 0), (0, 9818789672385600), (0, 13173886260000000), (2208060000000000, 0)], [(953271344617719, 0), (0, 6132552016910884), (0, 8810751837655200), (33065494773600000, 0), (8780040000000000, 0)], [(0, 1609627572561800), (14513469333140800, 0), (0, 13735453078800000), (0, 23947741800000000)], [(0, 73484081700000), (0, 3848322094800000), (19589459400000000, 0)], [(1104969600000000, 0), (0, 6629817600000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 145 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(167, 0), (0, 94)], [(0, 567)]] [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(83, 0), (94, 0)], [(567, 0)]] [[(0, 52601376717), (0, 0), (4379576970432, 0)], [(525702381087, 0), (0, 4347491950432), (0, 6428820062400)], [(0, 234652175400), (6466302562400, 0), (0, 8345115600000)], [(0, 2052995100000), (8345115600000, 0), (12997800000000, 0)], [(2166300000000, 0), (0, 12997800000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (11328125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B3b2_L_rc {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (29 / 250 : ℝ) ≤ s) (hs_hi : s ≤ (1 / 8 : ℝ))
    (hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : pa ≤ s / 2)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := -49*pa/500 - 69*s/125 + 86/125
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(344, 0), (0, 49)], [(0, 276)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(156, 0), (49, 0)], [(276, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_L_rc_f11 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_L_rc_f20 hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have hid := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have hpos : 0 < f2_0 * (llDF s * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcb_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_L_rc_f1l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h10 := ll_rc_f10_eq s pa hDF_ne hDp0_ne hcb_ne
    have h11 := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2952252181500, 0), (8722927516000, 0), (401397940396720, 0), (1144049061085380, 0), (0, 718035634260000), (0, 917045100720000), (0, 237822480000000)], [(0, 66113337726940), (0, 573766940399105), (268166286031172, 0), (9481165134210828, 0), (887051372004000, 0), (0, 2247645510432000), (0, 420523488000000)], [(610904580006796, 0), (0, 70020522256983), (0, 16304075657626756), (2945715941970000, 0), (5612492931696000, 0), (0, 1749881070000000), (0, 166698000000000)], [(0, 1116669021955244), (8211090522208928, 0), (0, 8275196767778000), (0, 12004482429720000), (7133769972000000, 0), (0, 438858000000000)], [(0, 1159009216384000), (4053767136170000, 0), (16580840861880000, 0), (0, 9304552845000000), (2572101000000000, 0)], [(1179530414904000, 0), (0, 8045377383924000), (6926615919000000, 0), (0, 1722600000000000)], [(437680998000000, 0), (0, 2345722488000000), (0, 1682181000000000)], [(0, 239706000000000), (1438236000000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(156, 0), (49, 0)], [(276, 0)]] [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(344, 0), (0, 49)], [(0, 276)]] [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (6562500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcb_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_L_rc_f2l hs_lo hs_hi (le_of_lt hpa_pos) hhalf
    have h20 := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have h21_raw := ll_rc_f21_raw s pa (-41797 / 72500 : ℝ) (249 / 25 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne
    have hQ21 : (36250 : ℝ) * (((6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(235659, 0), (0, 36250), (0, 8701224)], [(0, 1775004), (8701224, 0), (12997800, 0)], [(2166300, 0), (0, 12997800)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 52601376717), (0, 155166303000), (3622280540432, 0), (10874485488000, 0)], [(603285532587, 0), (0, 2268309887432), (0, 22140828294400), (0, 934785600000)], [(0, 1084919099400), (12097487706400, 0), (0, 6942937200000), (0, 25995600000000)], [(0, 2299896300000), (3545122800000, 0), (51991200000000, 0)], [(4332600000000, 0), (0, 25995600000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 145 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]])
          (PS1D_PolyReflect.scale2 16 (PS1D_PolyReflect.mul2 [[(235659, 0), (0, 36250), (0, 8701224)], [(0, 1775004), (8701224, 0), (12997800, 0)], [(2166300, 0), (0, 12997800)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (90625000000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(0, 52601376717), (0, 155166303000), (3622280540432, 0), (10874485488000, 0)], [(603285532587, 0), (0, 2268309887432), (0, 22140828294400), (0, 934785600000)], [(0, 1084919099400), (12097487706400, 0), (0, 6942937200000), (0, 25995600000000)], [(0, 2299896300000), (3545122800000, 0), (51991200000000, 0)], [(4332600000000, 0), (0, 25995600000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 8246714366628), (0, 18655791528912), (917940156035888, 0), (2409190028608452, 0), (0, 1209874189332000), (0, 109473840000000)], [(124298128389120, 0), (0, 665851635381881), (0, 6070073632515404), (601874858307600, 0), (197453324400000, 0), (0, 127890000000000)], [(0, 299387159154132), (3729784493507552, 0), (694035829410800, 0), (0, 5452408611600000), (105809400000000, 0)], [(0, 413767133745600), (0, 1142479042186400), (11842767240000000, 0), (3384856800000000, 0)], [(1246229998800000, 0), (0, 5942870512800000), (0, 6575581800000000)], [(0, 535467600000000), (3212805600000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 145 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(156, 0), (49, 0)], [(276, 0)]] [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(344, 0), (0, 49)], [(0, 276)]] [[(0, 52601376717), (0, 155166303000), (3622280540432, 0), (10874485488000, 0)], [(603285532587, 0), (0, 2268309887432), (0, 22140828294400), (0, 934785600000)], [(0, 1084919099400), (12097487706400, 0), (0, 6942937200000), (0, 25995600000000)], [(0, 2299896300000), (3545122800000, 0), (51991200000000, 0)], [(4332600000000, 0), (0, 25995600000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (45312500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B3b2_R_r1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (29 / 250 : ℝ) ≤ s) (hs_hi : s ≤ (1 / 8 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : s / 2 ≤ pa)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa - (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (qhat_a / pa + qhat_b / (s - pa)) * (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := 153*pa/500 - 377*s/500 + 86/125
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(344, 0), (153, 0)], [(0, 377)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(156, 0), (0, 153)], [(377, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_R_r1_f11 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_R_r1_f20 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have hpos : 0 < f2_0 * (llDF s * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcab_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_R_r1_f1l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h10 := ll_r1_f10_eq s pa hDF_ne hDp0_ne hcb_ne hcab_ne
    have h11 := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2952252181500, 0), (0, 44398152000), (507265768476720, 0), (372268567840140, 0), (2469417088320000, 0), (0, 2421928298160000)], [(0, 61729674892940), (0, 479229240084375), (1609178841787032, 0), (0, 5701193849107116), (9594662332752000, 0), (1072164631104000, 0)], [(537168772829431, 0), (0, 1994441742048765), (1723737615419160, 0), (0, 11540160841392000), (0, 6107685462144000), (1081437966000000, 0)], [(0, 393238989342663), (1550108190742956, 0), (791087928156000, 0), (9328648784904000, 0), (0, 4648990626000000), (0, 260253000000000)], [(0, 636892291159000), (3566207997882000, 0), (0, 2077712955216000), (6463691541000000, 0), (1161783000000000, 0)], [(470275322858000, 0), (0, 2150921759148000), (0, 2271963564000000), (0, 1144165500000000)], [(113501344500000, 0), (0, 557735067000000), (0, 739638000000000)], [(0, 163712250000000), (982273500000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(156, 0), (0, 153)], [(377, 0)]] [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(344, 0), (153, 0)], [(0, 377)]] [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (3281250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcab_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_R_r1_f2l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h20 := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have h21_raw := ll_r1_f21_raw s pa (-41797 / 72500 : ℝ) (249 / 25 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hQ21 : (36250 : ℝ) * (((6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(235659, 0), (0, 36250), (0, 8701224)], [(0, 1775004), (8701224, 0), (12997800, 0)], [(2166300, 0), (0, 12997800)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 52601376717), (0, 0), (4379576970432, 0)], [(525702381087, 0), (0, 4347491950432), (0, 6428820062400)], [(0, 234652175400), (6466302562400, 0), (0, 8345115600000)], [(0, 2052995100000), (8345115600000, 0), (12997800000000, 0)], [(2166300000000, 0), (0, 12997800000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 145 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]])
          (PS1D_PolyReflect.scale2 16 (PS1D_PolyReflect.mul2 [[(235659, 0), (0, 36250), (0, 8701224)], [(0, 1775004), (8701224, 0), (12997800, 0)], [(2166300, 0), (0, 12997800)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (45312500000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(0, 52601376717), (0, 0), (4379576970432, 0)], [(525702381087, 0), (0, 4347491950432), (0, 6428820062400)], [(0, 234652175400), (6466302562400, 0), (0, 8345115600000)], [(0, 2052995100000), (8345115600000, 0), (12997800000000, 0)], [(2166300000000, 0), (0, 12997800000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 8246714366628), (0, 17706782184336), (1047468485763888, 0), (1120352307154956, 0), (3764601360000000, 0), (0, 3692205180000000)], [(123823623716832, 0), (0, 862126568832767), (0, 3857451737423160), (0, 10521116972287200), (12646843740000000, 0), (3593970000000000, 0)], [(0, 233631774860689), (2440379169162004, 0), (9649893406572000, 0), (0, 13058593246800000), (0, 16243335000000000)], [(0, 161115230164200), (0, 2912408144584800), (7009149828000000, 0), (23786078400000000, 0)], [(971699412700000, 0), (0, 2558308741200000), (0, 15544899000000000)], [(0, 734697600000000), (4408185600000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 145 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(156, 0), (0, 153)], [(377, 0)]] [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(344, 0), (153, 0)], [(0, 377)]] [[(0, 52601376717), (0, 0), (4379576970432, 0)], [(525702381087, 0), (0, 4347491950432), (0, 6428820062400)], [(0, 234652175400), (6466302562400, 0), (0, 8345115600000)], [(0, 2052995100000), (8345115600000, 0), (12997800000000, 0)], [(2166300000000, 0), (0, 12997800000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (22656250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B3b2_R_rc {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (29 / 250 : ℝ) ≤ s) (hs_hi : s ≤ (1 / 8 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : s / 2 ≤ pa)
    (hba_lin : qhat_a / pa = (1 - lam) + lam * (1 / (1 - 6 * pa)))
    (hbb_lin : qhat_b / (s - pa) = (1 - lam) + lam * (1 / (1 - 6 * (s - pa))))
    (hQ_R1 : Q ≤ (1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
        lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2))
    (hQ_R2 : Q ≤ (1 - lam) * (1 - s - pa) + lam * (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa)))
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
  let f2_1 : ℝ := (llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa - (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa))
  have hf1_lt : (1 - lam) * f1_0 + lam * f1_1 < 0 := by
    have hrew : (1 - lam) * f1_0 + lam * f1_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) +
         lam * (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) := by
      rw [hba_lin, hbb_lin]; dsimp only [f1_0, f1_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R1, hrew]
  have hf2_lt : (1 - lam) * f2_0 + lam * f2_1 < 0 := by
    have hrew : (1 - lam) * f2_0 + lam * f2_1 = (llCa pa * (qhat_a / pa) + llCb s pa * (qhat_b / (s - pa))) / 2 * llFx s pa -
        ((1 - lam) * (1 - s - pa) + lam * (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s) - pa / (1 - 6 * pa))) := by
      rw [hba_lin, hbb_lin]; dsimp only [f2_0, f2_1]; ring
    dsimp only [llCa, llCb, llFx, llDF] at hrew; linarith only [h_end, hQ_R2, hrew]
  let lam0 : ℝ := 13*pa/50 - 73*s/100 + 86/125
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(344, 0), (130, 0)], [(0, 365)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(156, 0), (0, 130)], [(365, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_R_rc_f11 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_R_rc_f20 hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have hid := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have hpos : 0 < f2_0 * (llDF s * llCb s pa) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcb_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_R_rc_f1l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h10 := ll_rc_f10_eq s pa hDF_ne hDp0_ne hcb_ne
    have h11 := ll_rc_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(2952252181500, 0), (8670984580000, 0), (401244716396720, 0), (1386484123649400, 0), (45377602920000, 0), (0, 332935293600000), (630957600000000, 0)], [(0, 66087511350940), (0, 546062933224270), (0, 5582087217668), (7523584770797640, 0), (0, 924392776248000), (0, 4253111876160000), (1115674560000000, 0)], [(597167841109811, 0), (0, 119754874473262), (0, 14822764952148860), (5555208454416000, 0), (8123856408000000, 0), (0, 6712860420000000), (442260000000000, 0)], [(0, 1054065519897435), (8058325936356220, 0), (0, 9926384176594000), (0, 15137771948640000), (12630173490000000, 0), (0, 2568510000000000)], [(0, 1255291806746000), (4217277688506000, 0), (18906090325560000, 0), (0, 11679886890000000), (4374540000000000, 0)], [(1278636325210000, 0), (0, 8637598913760000), (7044551505000000, 0), (0, 910575000000000)], [(436767457500000, 0), (0, 2080649745000000), (0, 3239730000000000)], [(0, 317002500000000), (1902015000000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(156, 0), (0, 130)], [(365, 0)]] [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(344, 0), (130, 0)], [(0, 365)]] [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (6562500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcb_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B3b2_R_rc_f2l hs_lo hs_hi hhalf (by linarith only [hpb_pos])
    have h20 := ll_rc_f20_eq s pa hDF_ne hcb_ne
    have h21_raw := ll_rc_f21_raw s pa (-41797 / 72500 : ℝ) (249 / 25 : ℝ) hDF_ne hDa_ne hDb_ne hcb_ne
    have hQ21 : (36250 : ℝ) * (((6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa))) =
        PS1D_PolyReflect.eval2 [[(235659, 0), (0, 36250), (0, 8701224)], [(0, 1775004), (8701224, 0), (12997800, 0)], [(2166300, 0), (0, 12997800)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 52601376717), (0, 155166303000), (3622280540432, 0), (10874485488000, 0)], [(603285532587, 0), (0, 2268309887432), (0, 22140828294400), (0, 934785600000)], [(0, 1084919099400), (12097487706400, 0), (0, 6942937200000), (0, 25995600000000)], [(0, 2299896300000), (3545122800000, 0), (51991200000000, 0)], [(4332600000000, 0), (0, 25995600000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 145 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]])
          (PS1D_PolyReflect.scale2 16 (PS1D_PolyReflect.mul2 [[(235659, 0), (0, 36250), (0, 8701224)], [(0, 1775004), (8701224, 0), (12997800, 0)], [(2166300, 0), (0, 12997800)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (90625000000 : ℝ) * (f2_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(0, 52601376717), (0, 155166303000), (3622280540432, 0), (10874485488000, 0)], [(603285532587, 0), (0, 2268309887432), (0, 22140828294400), (0, 934785600000)], [(0, 1084919099400), (12097487706400, 0), (0, 6942937200000), (0, 25995600000000)], [(0, 2299896300000), (3545122800000, 0), (51991200000000, 0)], [(4332600000000, 0), (0, 25995600000000)]] s pa :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(0, 8246714366628), (0, 39371569378560), (856831666803888, 0), (3453274236368760, 0), (1936672668840000, 0), (290440800000000, 0)], [(134598152012688, 0), (0, 395325489540478), (0, 7093861712464340), (0, 8388889687992000), (0, 4462656828000000), (339300000000000, 0)], [(0, 418787667446405), (3276928372918580, 0), (8161212054838000, 0), (3939251058000000, 0), (0, 3144528000000000)], [(0, 63844165494000), (0, 2618900331186000), (4816652742000000, 0), (9519975000000000, 0)], [(1047136224500000, 0), (0, 3875551272000000), (0, 10963566000000000)], [(0, 708136500000000), (4248819000000000, 0)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 145 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(156, 0), (0, 130)], [(365, 0)]] [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(344, 0), (130, 0)], [(0, 365)]] [[(0, 52601376717), (0, 155166303000), (3622280540432, 0), (10874485488000, 0)], [(603285532587, 0), (0, 2268309887432), (0, 22140828294400), (0, 934785600000)], [(0, 1084919099400), (12097487706400, 0), (0, 6942937200000), (0, 25995600000000)], [(0, 2299896300000), (3545122800000, 0), (51991200000000, 0)], [(4332600000000, 0), (0, 25995600000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (45312500000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcb_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

lemma lemma8_ll_cell_B4_L_r1 {lam s pa qhat_a qhat_b Q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hs_lo : (1 / 8 : ℝ) ≤ s) (hs_hi : s ≤ (3 / 20 : ℝ))
    (_hpa_pos : 0 < pa) (hpa_hi : pa ≤ 1 / 8) (_hpb_pos : 0 < s - pa) (hpb_hi : s - pa ≤ 1 / 8)
    (hhalf : pa ≤ s / 2)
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
  let lam0 : ℝ := 101*pa/250 + 54*s/25 + 157/500
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(157, 0), (202, 0)], [(1080, 0)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(343, 0), (0, 202)], [(0, 1080)]] s pa := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_L_r1_f11 hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have hid := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hpos : 0 < f1_1 * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_L_r1_f20 hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have hid := ll_r1_f20_eq s pa hDF_ne hcb_ne hcab_ne
    have hpos : 0 < f2_0 * (llDF s * (llCa pa + llCb s pa)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hcab_pos))
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_L_r1_f1l hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
    have h10 := ll_r1_f10_eq s pa hDF_ne hDp0_ne hcb_ne hcab_ne
    have h11 := ll_r1_f11_eq s pa hDF_ne hDa_ne hDb_ne hcb_ne hcab_ne
    have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 3 [[(3006516589500, 0), (0, 58617168000), (52270852227660, 0), (491491834664760, 0), (5429551674960000, 0), (0, 3197578537440000)], [(0, 90935023202695), (0, 25239016432930), (6123269425109436, 0), (0, 11754763664941944), (0, 13267820127744000), (1415537617536000, 0)], [(800198808539683, 0), (0, 6558986058295358), (0, 3621425548107816), (35554286323296000, 0), (2023814440368000, 0), (1427780844000000, 0)], [(0, 682666825316480), (9942644852763760, 0), (0, 22778228712960000), (0, 10037877075792000), (5247027072000000, 0), (0, 343602000000000)], [(0, 648676734658000), (3363339241940000, 0), (7710340450968000, 0), (0, 15130635318000000), (0, 1149876000000000)], [(0, 259723142820000), (0, 1175763790080000), (11287902222000000, 0), (3856869000000000, 0)], [(444877470000000, 0), (0, 2744356320000000), (450549000000000, 0)], [(468990000000000, 0), (0, 2813940000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(343, 0), (0, 202)], [(0, 1080)]] [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(157, 0), (202, 0)], [(1080, 0)]] [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) [[(15, 0)], [(9, 0)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (3281250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos (mul_pos hDF_pos hDp0_pos) hDa_pos) hDb_pos) hcab_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km1_ll_B4_L_r1_f2l hs_lo hs_hi (by linarith only [hpb_hi]) hhalf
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
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(34196092483884, 0), (0, 58232170440576), (0, 827380158206244), (3701263152326616, 0), (20835953460000000, 0), (0, 12270736440000000)], [(0, 677287963390679), (1387221535382390, 0), (26391946359934824, 0), (0, 50591559048859200), (0, 61914050640000000), (11944260000000000, 0)], [(4658804520728640, 0), (0, 30694271399034640), (0, 37748423830108800), (160348483435200000, 0), (39308310000000000, 0)], [(0, 7213480207228000), (67073522718168000, 0), (0, 69167138947200000), (0, 113803437600000000)], [(0, 462650232000000), (0, 16888897008000000), (88520763600000000, 0)], [(4328316000000000, 0), (0, 25969896000000000)]]) s pa =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 365 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(343, 0), (0, 202)], [(0, 1080)]] [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(157, 0), (202, 0)], [(1080, 0)]] [[(0, 129366572073), (0, 0), (10914875933568, 0)], [(1217271439283, 0), (0, 10834110193568), (0, 13022610009600)], [(0, 42569406600), (13116962509600, 0), (0, 21776822400000)], [(0, 5146592900000), (21776822400000, 0), (27331200000000, 0)], [(4555200000000, 0), (0, 27331200000000)]]))) s pa :=
      PS1D_PolyReflect.eval2_eq rfl s pa
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDaDbe] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (57031250000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos (mul_pos hDF_pos hDa_pos) hDb_pos) hcab_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · linarith only [h1, hf1_lt]
  · linarith only [h2, hf2_lt]

end MathStudio.PS1D_Wave3B_Dispatch
