import MathStudio.Solutions.PS1D_Dispatch_Km2Lam_4

namespace MathStudio.PS1D_Wave3B_Dispatch

noncomputable def llDF (s : ℝ) : ℝ := 1 - 2 * (161 / 1000 : ℝ) - 2 * ((1 - s) - 161 / 1000) / 5
noncomputable def llCa (pa : ℝ) : ℝ := 1 - 2 * pa - 2 * (161 / 1000 : ℝ)
noncomputable def llCb (s pa : ℝ) : ℝ := 1 - 2 * (s - pa) - 2 * (161 / 1000 : ℝ)
noncomputable def llFx (s pa : ℝ) : ℝ := 1 + 2 * ((1 - s) - 161 / 1000) / llDF s + (s - pa) / llCb s pa

private lemma ll_Fx_mul (s pa : ℝ) (hDF : llDF s ≠ 0) (hcb : llCb s pa ≠ 0) :
    llFx s pa * (llDF s * llCb s pa) = (llDF s + 2 * ((1 - s) - 161 / 1000)) * llCb s pa + (s - pa) * llDF s := by
  dsimp only [llFx]
  have h1 : (2 * ((1 - s) - 161 / 1000) / llDF s) * llDF s = 2 * ((1 - s) - 161 / 1000) := div_mul_cancel₀ _ hDF
  have h2 : ((s - pa) / llCb s pa) * llCb s pa = s - pa := div_mul_cancel₀ _ hcb
  calc (1 + 2 * ((1 - s) - 161 / 1000) / llDF s + (s - pa) / llCb s pa) * (llDF s * llCb s pa)
      = llDF s * llCb s pa + ((2 * ((1 - s) - 161 / 1000) / llDF s) * llDF s) * llCb s pa +
          (((s - pa) / llCb s pa) * llCb s pa) * llDF s := by ring
    _ = (llDF s + 2 * ((1 - s) - 161 / 1000)) * llCb s pa + (s - pa) * llDF s := by rw [h1, h2]; ring

lemma ll_r1_L0_mul (s pa : ℝ) (hDF : llDF s ≠ 0) (hcb : llCb s pa ≠ 0) (hcab : llCa pa + llCb s pa ≠ 0) :
    (312500000 : ℝ) * ((2 * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa) * (llDF s * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 2026881000), (4453500000, 0), (4500000000, 0)], [(1525500000, 0), (0, 4500000000)]] s pa := by
  have hcab_m : (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * (llCa pa + llCb s pa) = llCa pa * llCb s pa := div_mul_cancel₀ _ hcab
  calc _ = (312500000 : ℝ) * (2 * ((llCa pa * llCb s pa / (llCa pa + llCb s pa)) * (llCa pa + llCb s pa)) * llFx s pa * llDF s) := by ring
    _ = (312500000 : ℝ) * (2 * llCa pa * (llFx s pa * (llDF s * llCb s pa))) := by rw [hcab_m]; ring
    _ = PS1D_PolyReflect.eval2 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 2026881000), (4453500000, 0), (4500000000, 0)], [(1525500000, 0), (0, 4500000000)]] s pa := by rw [ll_Fx_mul s pa hDF hcb]; simp only [llDF, llCa, llCb, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring

lemma ll_r1_L1_mul (s pa : ℝ) (hDF : llDF s ≠ 0) (hDa : 1 - 6 * pa ≠ 0) (hDb : 1 - 6 * (s - pa) ≠ 0) (hcb : llCb s pa ≠ 0) (hcab : llCa pa + llCb s pa ≠ 0) :
    (312500000 : ℝ) * (((1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa) * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]] s pa := by
  have hba : (1 / (1 - 6 * pa)) * (1 - 6 * pa) = 1 := div_mul_cancel₀ _ hDa
  have hbb : (1 / (1 - 6 * (s - pa))) * (1 - 6 * (s - pa)) = 1 := div_mul_cancel₀ _ hDb
  have hcab_m : (llCa pa * llCb s pa / (llCa pa + llCb s pa)) * (llCa pa + llCb s pa) = llCa pa * llCb s pa := div_mul_cancel₀ _ hcab
  calc _ = (312500000 : ℝ) * ((((1 / (1 - 6 * pa)) * (1 - 6 * pa)) * (1 - 6 * (s - pa)) + ((1 / (1 - 6 * (s - pa))) * (1 - 6 * (s - pa))) * (1 - 6 * pa)) *
             ((llCa pa * llCb s pa / (llCa pa + llCb s pa)) * (llCa pa + llCb s pa)) * llFx s pa * llDF s) := by ring
    _ = (312500000 : ℝ) * (((1 - 6 * (s - pa)) + (1 - 6 * pa)) * llCa pa * (llFx s pa * (llDF s * llCb s pa))) := by rw [hba, hbb, hcab_m]; ring
    _ = PS1D_PolyReflect.eval2 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]] s pa := by rw [ll_Fx_mul s pa hDF hcb]; simp only [llDF, llCa, llCb, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring

lemma ll_r1_DFDr (s pa : ℝ) : (78125 : ℝ) * (llDF s * (llCa pa + llCb s pa)) = PS1D_PolyReflect.eval2 [[(36273, 0)], [(0, 11125)], [(0, 62500)]] s pa := by
  simp only [llDF, llCa, llCb, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring

lemma ll_r1_f10_eq (s pa : ℝ) (hDF : llDF s ≠ 0) (hDp0 : 24 - 9 * (1 - s) ≠ 0) (hcb : llCb s pa ≠ 0) (hcab : llCa pa + llCb s pa ≠ 0) :
    (312500000 : ℝ) * (((2 * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa) - (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2))) *
      (llDF s * (24 - 9 * (1 - s)) * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]] s pa := by
  have hp0 : (6 * (1 - s) ^ 2 / (24 - 9 * (1 - s))) * (24 - 9 * (1 - s)) = 6 * (1 - s) ^ 2 := div_mul_cancel₀ _ hDp0
  have hR0b : (2 : ℝ) * (((4 - 2 * pa - (s - pa) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) * (24 - 9 * (1 - s)) -
      (6 * (1 - s) ^ 2 / (24 - 9 * (1 - s))) * (24 - 9 * (1 - s))) * ((1 - 6 * pa) * (1 - 6 * (s - pa)))) =
      PS1D_PolyReflect.eval2 [[(108, 0), (0, 30), (0, 3978), (1080, 0), (3240, 0)], [(0, 582), (4140, 0), (0, 2970), (0, 5832), (1944, 0)], [(0, 471), (1998, 0), (5616, 0), (0, 3888)], [(423, 0), (0, 3024), (2916, 0)], [(162, 0), (0, 972)]] s pa := by
    rw [hp0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]]) s pa =
      PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
        (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 2026881000), (4453500000, 0), (4500000000, 0)], [(1525500000, 0), (0, 4500000000)]] [[(15, 0)], [(9, 0)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
        (PS1D_PolyReflect.scale2 2000 (PS1D_PolyReflect.mul2 [[(108, 0), (0, 30), (0, 3978), (1080, 0), (3240, 0)], [(0, 582), (4140, 0), (0, 2970), (0, 5832), (1944, 0)], [(0, 471), (1998, 0), (5616, 0), (0, 3888)], [(423, 0), (0, 3024), (2916, 0)], [(162, 0), (0, 972)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
    PS1D_PolyReflect.eval2_eq rfl s pa
  simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
  have hL0 := ll_r1_L0_mul s pa hDF hcb hcab
  have hDFDr := ll_r1_DFDr s pa
  rw [← hL0, ← hDp0e, ← hDaDbe, ← hR0b, ← hDFDr] at halg
  have hsc : (1 : ℝ) * ((312500000 : ℝ) * (((2 * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa) - (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2))) *
      (llDF s * (24 - 9 * (1 - s)) * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)))) = (1 : ℝ) * PS1D_PolyReflect.eval2 [[(872021565, 0), (0, 0), (0, 94208636340), (0, 0), (2261370960000, 0)], [(0, 32796186651), (90998636340, 0), (1397009205396, 0), (0, 4407181920000), (0, 1001087424000)], [(190434364566, 0), (0, 1383425205396), (1105210800000, 0), (2206510848000, 0), (0, 1009746000000)], [(0, 128030634000), (1072406160000, 0), (0, 2182166136000), (2100492000000, 0), (243000000000, 0)], [(0, 143592702000), (990242712000, 0), (0, 691119000000), (0, 486000000000)], [(56479500000, 0), (0, 399627000000), (364500000000, 0)], [(20250000000, 0), (0, 121500000000)]] s pa := by
    rw [halg]; ring
  exact mul_left_cancel₀ (by positivity : (1 : ℝ) ≠ 0) hsc

lemma ll_r1_f11_eq (s pa : ℝ) (hDF : llDF s ≠ 0) (hDa : 1 - 6 * pa ≠ 0) (hDb : 1 - 6 * (s - pa) ≠ 0) (hcb : llCb s pa ≠ 0) (hcab : llCa pa + llCb s pa ≠ 0) :
    (6562500000 : ℝ) * ((((1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa) - (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) *
      (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]] s pa := by
  have hqa : (pa / (1 - 6 * pa)) * (1 - 6 * pa) = pa := div_mul_cancel₀ _ hDa
  have hqb : ((s - pa) / (1 - 6 * (s - pa))) * (1 - 6 * (s - pa)) = s - pa := div_mul_cancel₀ _ hDb
  have hR1 : (21 : ℝ) * ((4 - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2) * (1 - 6 * pa) * (1 - 6 * (s - pa)) -
      2 * ((pa / (1 - 6 * pa)) * (1 - 6 * pa)) * (1 - 6 * (s - pa)) -
      (((s - pa) / (1 - 6 * (s - pa))) * (1 - 6 * (s - pa))) * (1 - 6 * pa)) =
      PS1D_PolyReflect.eval2 [[(76, 0), (0, 21), (0, 3114)], [(0, 413), (3114, 0), (0, 2304)], [(0, 512), (2304, 0), (4608, 0)], [(768, 0), (0, 4608)]] s pa := by
    rw [hqa, hqb]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]]) s pa =
      PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
        (PS1D_PolyReflect.scale2 21 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]])
        (PS1D_PolyReflect.scale2 4000 (PS1D_PolyReflect.mul2 [[(76, 0), (0, 21), (0, 3114)], [(0, 413), (3114, 0), (0, 2304)], [(0, 512), (2304, 0), (4608, 0)], [(768, 0), (0, 4608)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
    PS1D_PolyReflect.eval2_eq rfl s pa
  simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
  have hL1 := ll_r1_L1_mul s pa hDF hDa hDb hcb hcab
  have hDFDr := ll_r1_DFDr s pa
  rw [← hL1, ← hR1, ← hDFDr] at halg
  have hsc : (1 : ℝ) * ((6562500000 : ℝ) * ((((1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa) - (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) *
      (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)))) = (1 : ℝ) * PS1D_PolyReflect.eval2 [[(1162793391, 0), (0, 0), (354733488000, 0)], [(0, 15828861173), (0, 350086692000), (581467968000, 0)], [(234637607000, 0), (0, 576039468000), (0, 1833111936000)], [(0, 333571156000), (1833111936000, 0), (0, 370944000000)], [(0, 93824000000), (370944000000, 0), (1152000000000, 0)], [(192000000000, 0), (0, 1152000000000)]] s pa := by
    rw [halg]; ring
  exact mul_left_cancel₀ (by positivity : (1 : ℝ) ≠ 0) hsc

lemma ll_r1_f20_eq (s pa : ℝ) (hDF : llDF s ≠ 0) (hcb : llCb s pa ≠ 0) (hcab : llCa pa + llCb s pa ≠ 0) :
    (312500000 : ℝ) * (((2 * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa) - (1 - s - pa)) * (llDF s * (llCa pa + llCb s pa))) = PS1D_PolyReflect.eval2 [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]] s pa := by
  have hPJ : 1 - s - pa = PS1D_PolyReflect.eval2 [[(1, 0), (0, 1)], [(0, 1)]] s pa := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]]) s pa =
      PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
        (PS1D_PolyReflect.scale2 1 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 2026881000), (4453500000, 0), (4500000000, 0)], [(1525500000, 0), (0, 4500000000)]])
        (PS1D_PolyReflect.scale2 4000 (PS1D_PolyReflect.mul2 [[(1, 0), (0, 1)], [(0, 1)]] [[(36273, 0)], [(0, 11125)], [(0, 62500)]]))) s pa :=
    PS1D_PolyReflect.eval2_eq rfl s pa
  simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
  have hL0 := ll_r1_L0_mul s pa hDF hcb hcab
  have hDFDr := ll_r1_DFDr s pa
  rw [← hL0, ← hPJ, ← hDFDr] at halg
  have hsc : (1 : ℝ) * ((312500000 : ℝ) * (((2 * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa) - (1 - s - pa)) * (llDF s * (llCa pa + llCb s pa)))) = (1 : ℝ) * PS1D_PolyReflect.eval2 [[(435373971, 0), (0, 0), (0, 4623000000)], [(0, 1837289000), (4409000000, 0), (4500000000, 0)], [(1731000000, 0), (0, 4750000000)], [(0, 250000000)]] s pa := by
    rw [halg]; ring
  exact mul_left_cancel₀ (by positivity : (1 : ℝ) ≠ 0) hsc

lemma ll_r1_f21_raw (s pa c0 c1 : ℝ) (hDF : llDF s ≠ 0) (hDa : 1 - 6 * pa ≠ 0) (hDb : 1 - 6 * (s - pa) ≠ 0) (hcb : llCb s pa ≠ 0) (hcab : llCa pa + llCb s pa ≠ 0) :
    (((1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa) - (6 * c0 + c1 * (1 - s) - pa / (1 - 6 * pa))) *
      (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) =
    (1 / (312500000 : ℝ)) * PS1D_PolyReflect.eval2 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]] s pa -
      ((6 * c0 + c1 * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa)) *
        ((1 / (78125 : ℝ)) * PS1D_PolyReflect.eval2 [[(36273, 0)], [(0, 11125)], [(0, 62500)]] s pa) := by
  have hqa : (pa / (1 - 6 * pa)) * (1 - 6 * pa) = pa := div_mul_cancel₀ _ hDa
  have hL1 := ll_r1_L1_mul s pa hDF hDa hDb hcb hcab
  have hDFDr := ll_r1_DFDr s pa
  have hL1' : ((1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa) * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa)) = (1 / (312500000 : ℝ)) * PS1D_PolyReflect.eval2 [[(580465971, 0), (0, 145092000), (0, 4623000000)], [(0, 3768278913), (4888776000, 0), (18369000000, 0)], [(7606143000, 0), (0, 17860500000), (0, 13500000000)], [(0, 4576500000), (13500000000, 0)]] s pa := by
    rw [← hL1]; ring
  have hDFDr' : llDF s * (llCa pa + llCb s pa) = (1 / (78125 : ℝ)) * PS1D_PolyReflect.eval2 [[(36273, 0)], [(0, 11125)], [(0, 62500)]] s pa := by
    rw [← hDFDr]; ring
  calc _ = (((1 / (1 - 6 * pa) + 1 / (1 - 6 * (s - pa))) * llCa pa * llCb s pa / (llCa pa + llCb s pa) * llFx s pa) * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * (llCa pa + llCb s pa))) -
             ((6 * c0 + c1 * (1 - s)) * (1 - 6 * pa) - (pa / (1 - 6 * pa)) * (1 - 6 * pa)) * (1 - 6 * (s - pa)) *
               (llDF s * (llCa pa + llCb s pa)) := by ring
    _ = _ := by rw [hqa, hL1', hDFDr']

lemma ll_rc_L0_mul (s pa : ℝ) (hDF : llDF s ≠ 0) (hcb : llCb s pa ≠ 0) :
    (625000000 : ℝ) * (((llCa pa + llCb s pa) / 2 * llFx s pa) * (llDF s * llCb s pa)) = PS1D_PolyReflect.eval2 [[(580465971, 0), (1567197000, 0)], [(0, 2883025500), (0, 3837000000)], [(4515000000, 0), (2250000000, 0)], [(0, 2250000000)]] s pa := by
  calc _ = (625000000 : ℝ) * ((llCa pa + llCb s pa) / 2 * (llFx s pa * (llDF s * llCb s pa))) := by ring
    _ = PS1D_PolyReflect.eval2 [[(580465971, 0), (1567197000, 0)], [(0, 2883025500), (0, 3837000000)], [(4515000000, 0), (2250000000, 0)], [(0, 2250000000)]] s pa := by rw [ll_Fx_mul s pa hDF hcb]; simp only [llDF, llCa, llCb, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring

lemma ll_rc_L1_mul (s pa : ℝ) (hDF : llDF s ≠ 0) (hDa : 1 - 6 * pa ≠ 0) (hDb : 1 - 6 * (s - pa) ≠ 0) (hcb : llCb s pa ≠ 0) :
    (625000000 : ℝ) * (((llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa) * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]] s pa := by
  have hba : (1 / (1 - 6 * pa)) * (1 - 6 * pa) = 1 := div_mul_cancel₀ _ hDa
  have hbb : (1 / (1 - 6 * (s - pa))) * (1 - 6 * (s - pa)) = 1 := div_mul_cancel₀ _ hDb
  calc _ = (625000000 : ℝ) * ((llCa pa * ((1 / (1 - 6 * pa)) * (1 - 6 * pa)) * (1 - 6 * (s - pa)) +
             llCb s pa * ((1 / (1 - 6 * (s - pa))) * (1 - 6 * (s - pa))) * (1 - 6 * pa)) / 2 *
             (llFx s pa * (llDF s * llCb s pa))) := by ring
    _ = PS1D_PolyReflect.eval2 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]] s pa := by rw [hba, hbb, ll_Fx_mul s pa hDF hcb]; simp only [llDF, llCa, llCb, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring

lemma ll_rc_DFDr (s pa : ℝ) : (156250 : ℝ) * (llDF s * llCb s pa) = PS1D_PolyReflect.eval2 [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]] s pa := by
  simp only [llDF, llCa, llCb, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring

lemma ll_rc_f10_eq (s pa : ℝ) (hDF : llDF s ≠ 0) (hDp0 : 24 - 9 * (1 - s) ≠ 0) (hcb : llCb s pa ≠ 0) :
    (625000000 : ℝ) * ((((llCa pa + llCb s pa) / 2 * llFx s pa) - (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2))) *
      (llDF s * (24 - 9 * (1 - s)) * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]] s pa := by
  have hp0 : (6 * (1 - s) ^ 2 / (24 - 9 * (1 - s))) * (24 - 9 * (1 - s)) = 6 * (1 - s) ^ 2 := div_mul_cancel₀ _ hDp0
  have hR0b : (2 : ℝ) * (((4 - 2 * pa - (s - pa) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2)) * (24 - 9 * (1 - s)) -
      (6 * (1 - s) ^ 2 / (24 - 9 * (1 - s))) * (24 - 9 * (1 - s))) * ((1 - 6 * pa) * (1 - 6 * (s - pa)))) =
      PS1D_PolyReflect.eval2 [[(108, 0), (0, 30), (0, 3978), (1080, 0), (3240, 0)], [(0, 582), (4140, 0), (0, 2970), (0, 5832), (1944, 0)], [(0, 471), (1998, 0), (5616, 0), (0, 3888)], [(423, 0), (0, 3024), (2916, 0)], [(162, 0), (0, 972)]] s pa := by
    rw [hp0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hDp0e : 24 - 9 * (1 - s) = PS1D_PolyReflect.eval2 [[(15, 0)], [(9, 0)]] s pa := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hDaDbe : (1 - 6 * pa) * (1 - 6 * (s - pa)) = PS1D_PolyReflect.eval2 [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]] s pa := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]]) s pa =
      PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
        (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(580465971, 0), (1567197000, 0)], [(0, 2883025500), (0, 3837000000)], [(4515000000, 0), (2250000000, 0)], [(0, 2250000000)]] [[(15, 0)], [(9, 0)]]) [[(1, 0), (0, 0), (0, 36)], [(0, 6), (36, 0)]]))
        (PS1D_PolyReflect.scale2 2000 (PS1D_PolyReflect.mul2 [[(108, 0), (0, 30), (0, 3978), (1080, 0), (3240, 0)], [(0, 582), (4140, 0), (0, 2970), (0, 5832), (1944, 0)], [(0, 471), (1998, 0), (5616, 0), (0, 3888)], [(423, 0), (0, 3024), (2916, 0)], [(162, 0), (0, 972)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
    PS1D_PolyReflect.eval2_eq rfl s pa
  simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
  have hL0 := ll_rc_L0_mul s pa hDF hcb
  have hDFDr := ll_rc_DFDr s pa
  rw [← hL0, ← hDp0e, ← hDaDbe, ← hR0b, ← hDFDr] at halg
  have hsc : (1 : ℝ) * ((625000000 : ℝ) * ((((llCa pa + llCb s pa) / 2 * llFx s pa) - (4 - 2 * pa - (s - pa) - 6 * (1 - s) ^ 2 / (24 - 9 * (1 - s)) - (3 / 2 : ℝ) * (pa ^ 2 + (s - pa) ^ 2))) *
      (llDF s * (24 - 9 * (1 - s)) * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa))) = (1 : ℝ) * PS1D_PolyReflect.eval2 [[(872021565, 0), (2572335000, 0), (0, 18443636340), (0, 73344060000), (0, 466169040000), (0, 693360000000)], [(0, 34082354151), (0, 77716272660), (1037894295396, 0), (3756966444000, 0), (1255788576000, 0), (0, 1226016000000)], [(255850569066, 0), (0, 479902341396), (0, 6316570746000), (0, 632863152000), (3351294000000, 0), (0, 486000000000)], [(0, 480845331000), (3068796342000, 0), (0, 356588136000), (0, 4717548000000), (1458000000000, 0)], [(0, 136389702000), (165104712000, 0), (4202901000000, 0), (0, 1701000000000)], [(248188500000, 0), (0, 1651131000000), (972000000000, 0)], [(40500000000, 0), (0, 243000000000)]] s pa := by
    rw [halg]; ring
  exact mul_left_cancel₀ (by positivity : (1 : ℝ) ≠ 0) hsc

lemma ll_rc_f11_eq (s pa : ℝ) (hDF : llDF s ≠ 0) (hDa : 1 - 6 * pa ≠ 0) (hDb : 1 - 6 * (s - pa) ≠ 0) (hcb : llCb s pa ≠ 0) :
    (13125000000 : ℝ) * ((((llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa) - (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) *
      (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) = PS1D_PolyReflect.eval2 [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]] s pa := by
  have hqa : (pa / (1 - 6 * pa)) * (1 - 6 * pa) = pa := div_mul_cancel₀ _ hDa
  have hqb : ((s - pa) / (1 - 6 * (s - pa))) * (1 - 6 * (s - pa)) = s - pa := div_mul_cancel₀ _ hDb
  have hR1 : (21 : ℝ) * ((4 - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2) * (1 - 6 * pa) * (1 - 6 * (s - pa)) -
      2 * ((pa / (1 - 6 * pa)) * (1 - 6 * pa)) * (1 - 6 * (s - pa)) -
      (((s - pa) / (1 - 6 * (s - pa))) * (1 - 6 * (s - pa))) * (1 - 6 * pa)) =
      PS1D_PolyReflect.eval2 [[(76, 0), (0, 21), (0, 3114)], [(0, 413), (3114, 0), (0, 2304)], [(0, 512), (2304, 0), (4608, 0)], [(768, 0), (0, 4608)]] s pa := by
    rw [hqa, hqb]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]]) s pa =
      PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
        (PS1D_PolyReflect.scale2 21 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]])
        (PS1D_PolyReflect.scale2 4000 (PS1D_PolyReflect.mul2 [[(76, 0), (0, 21), (0, 3114)], [(0, 413), (3114, 0), (0, 2304)], [(0, 512), (2304, 0), (4608, 0)], [(768, 0), (0, 4608)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
    PS1D_PolyReflect.eval2_eq rfl s pa
  simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
  have hL1 := ll_rc_L1_mul s pa hDF hDa hDb hcb
  have hDFDr := ll_rc_DFDr s pa
  rw [← hL1, ← hR1, ← hDFDr] at halg
  have hsc : (1 : ℝ) * ((13125000000 : ℝ) * ((((llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa) - (4 - 2 * (pa / (1 - 6 * pa)) - ((s - pa) / (1 - 6 * (s - pa))) - (2 / 21 : ℝ) * (8 * (1 - s) - 6) ^ 2)) *
      (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa))) = (1 : ℝ) * PS1D_PolyReflect.eval2 [[(1162793391, 0), (3430069000, 0), (245056074000, 0), (750294000000, 0)], [(0, 17543895673), (0, 282042985000), (0, 457117032000), (3110112000000, 0)], [(228035107000, 0), (275815532000, 0), (0, 6498279936000), (0, 820224000000)], [(0, 593639156000), (3315463936000, 0), (859392000000, 0), (0, 2304000000000)], [(0, 57472000000), (0, 423168000000), (4608000000000, 0)], [(384000000000, 0), (0, 2304000000000)]] s pa := by
    rw [halg]; ring
  exact mul_left_cancel₀ (by positivity : (1 : ℝ) ≠ 0) hsc

lemma ll_rc_f20_eq (s pa : ℝ) (hDF : llDF s ≠ 0) (hcb : llCb s pa ≠ 0) :
    (625000000 : ℝ) * ((((llCa pa + llCb s pa) / 2 * llFx s pa) - (1 - s - pa)) * (llDF s * llCb s pa)) = PS1D_PolyReflect.eval2 [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]] s pa := by
  have hPJ : 1 - s - pa = PS1D_PolyReflect.eval2 [[(1, 0), (0, 1)], [(0, 1)]] s pa := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]]) s pa =
      PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
        (PS1D_PolyReflect.scale2 1 [[(580465971, 0), (1567197000, 0)], [(0, 2883025500), (0, 3837000000)], [(4515000000, 0), (2250000000, 0)], [(0, 2250000000)]])
        (PS1D_PolyReflect.scale2 4000 (PS1D_PolyReflect.mul2 [[(1, 0), (0, 1)], [(0, 1)]] [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]]))) s pa :=
    PS1D_PolyReflect.eval2_eq rfl s pa
  simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
  have hL0 := ll_rc_L0_mul s pa hDF hcb
  have hDFDr := ll_rc_DFDr s pa
  rw [← hL0, ← hPJ, ← hDFDr] at halg
  have hsc : (1 : ℝ) * ((625000000 : ℝ) * ((((llCa pa + llCb s pa) / 2 * llFx s pa) - (1 - s - pa)) * (llDF s * llCb s pa))) = (1 : ℝ) * PS1D_PolyReflect.eval2 [[(435373971, 0), (1284289000, 0), (428000000, 0)], [(0, 2479433500), (0, 4167500000), (500000000, 0)], [(4756500000, 0), (2250000000, 0)], [(0, 2750000000)]] s pa := by
    rw [halg]; ring
  exact mul_left_cancel₀ (by positivity : (1 : ℝ) ≠ 0) hsc

lemma ll_rc_f21_raw (s pa c0 c1 : ℝ) (hDF : llDF s ≠ 0) (hDa : 1 - 6 * pa ≠ 0) (hDb : 1 - 6 * (s - pa) ≠ 0) (hcb : llCb s pa ≠ 0) :
    (((llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa) - (6 * c0 + c1 * (1 - s) - pa / (1 - 6 * pa))) *
      (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) =
    (1 / (625000000 : ℝ)) * PS1D_PolyReflect.eval2 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]] s pa -
      ((6 * c0 + c1 * (1 - s)) * (1 - 6 * pa) - pa) * (1 - 6 * (s - pa)) *
        ((1 / (156250 : ℝ)) * PS1D_PolyReflect.eval2 [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]] s pa) := by
  have hqa : (pa / (1 - 6 * pa)) * (1 - 6 * pa) = pa := div_mul_cancel₀ _ hDa
  have hL1 := ll_rc_L1_mul s pa hDF hDa hDb hcb
  have hDFDr := ll_rc_DFDr s pa
  have hL1' : ((llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa) * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa) = (1 / (625000000 : ℝ)) * PS1D_PolyReflect.eval2 [[(580465971, 0), (1567197000, 0), (0, 10273734000), (0, 27738000000)], [(0, 4624423413), (1735143000, 0), (63612000000, 0), (27000000000, 0)], [(10595643000, 0), (0, 29047500000), (0, 54000000000)], [(0, 6826500000), (27000000000, 0)]] s pa := by
    rw [← hL1]; ring
  have hDFDr' : llDF s * llCb s pa = (1 / (156250 : ℝ)) * PS1D_PolyReflect.eval2 [[(36273, 0), (107000, 0)], [(0, 64625), (125000, 0)], [(0, 125000)]] s pa := by
    rw [← hDFDr]; ring
  calc _ = (((llCa pa * (1 / (1 - 6 * pa)) + llCb s pa * (1 / (1 - 6 * (s - pa)))) / 2 * llFx s pa) * (llDF s * (1 - 6 * pa) * (1 - 6 * (s - pa)) * llCb s pa)) -
             ((6 * c0 + c1 * (1 - s)) * (1 - 6 * pa) - (pa / (1 - 6 * pa)) * (1 - 6 * pa)) * (1 - 6 * (s - pa)) *
               (llDF s * llCb s pa) := by ring
    _ = _ := by rw [hqa, hL1', hDFDr']

end MathStudio.PS1D_Wave3B_Dispatch
