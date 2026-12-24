import MathStudio.Solutions.PS1D_Dispatch_Common

namespace MathStudio.PS1D_Wave3B_Dispatch

private noncomputable def kmDF (P : ℝ) : ℝ := 1 - 2 * (161 / 1000 : ℝ) - 2 * (P - 161 / 1000) / 5
private noncomputable def kmL0 (P yv : ℝ) : ℝ := (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * (1 + 2 * (P - 161 / 1000) / kmDF P)

private lemma km_f10_eq (P yv : ℝ) (hDF : kmDF P ≠ 0) (hDp0 : 24 - 9 * P ≠ 0) :
    (1250000 : ℝ) * ((kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) *
      (kmDF P * (24 - 9 * P) * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]] P yv := by
  have hL0 : kmL0 P yv * kmDF P = (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * (kmDF P + 2 * (P - 161 / 1000)) := lemma8_L0_mul hDF
  have hp0 : (6 * P ^ 2 / (24 - 9 * P)) * (24 - 9 * P) = 6 * P ^ 2 := div_mul_cancel₀ _ hDp0
  calc _ = (1250000 : ℝ) * ((kmL0 P yv * kmDF P) * (24 - 9 * P) * (1 - 6 * yv) -
             ((4 - 2 * (1 - P) - (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)) * (24 - 9 * P) -
               (6 * P ^ 2 / (24 - 9 * P)) * (24 - 9 * P)) * (1 - 6 * yv) * kmDF P) := by ring
    _ = PS1D_PolyReflect.eval2 [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]] P yv := by
          rw [hL0, hp0]; simp only [kmDF, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring

private lemma km_f11_eq (P yv : ℝ) (hDF : kmDF P ≠ 0) (hDbt : 1 - 6 * yv ≠ 0) :
    (26250000 : ℝ) * (((1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) *
      (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]] P yv := by
  have hL0 : kmL0 P yv * kmDF P = (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * (kmDF P + 2 * (P - 161 / 1000)) := lemma8_L0_mul hDF
  have hbt : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt
  have hqs : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt
  calc _ = (26250000 : ℝ) * (((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (kmL0 P yv * kmDF P) -
             ((4 - 2 * (1 - P) - 2 * (6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2) * (1 - 6 * yv) -
               2 * ((6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv))) * kmDF P) := by ring
    _ = PS1D_PolyReflect.eval2 [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]] P yv := by
          rw [hbt, hL0, hqs]; simp only [kmDF, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring

private lemma km_f20_eq (P yv : ℝ) (hDF : kmDF P ≠ 0) :
    (1250000 : ℝ) * ((kmL0 P yv - (2 * P - 1)) * kmDF P) = PS1D_PolyReflect.eval2 [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]] P yv := by
  have hL0 : kmL0 P yv * kmDF P = (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * (kmDF P + 2 * (P - 161 / 1000)) := lemma8_L0_mul hDF
  calc _ = (1250000 : ℝ) * (kmL0 P yv * kmDF P - (2 * P - 1) * kmDF P) := by ring
    _ = PS1D_PolyReflect.eval2 [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]] P yv := by
          rw [hL0]; simp only [kmDF, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring

private lemma km_f21_eq (P yv c0 c1 : ℝ) (hDF : kmDF P ≠ 0) (hDbt : 1 - 6 * yv ≠ 0) :
    ((1 / (1 - 6 * yv)) * kmL0 P yv - (6 * c0 + c1 * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) *
      (kmDF P * (1 - 6 * yv)) =
    (1 / (1250000 : ℝ)) * PS1D_PolyReflect.eval2 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]] P yv -
      ((6 * c0 + c1 * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) *
        ((1 / (625 : ℝ)) * PS1D_PolyReflect.eval2 [[(464, 0)], [(0, 250)]] P yv) := by
  have hL0 : kmL0 P yv * kmDF P = (1 - 2 * (161 / 1000 : ℝ) - 2 * yv) * (kmDF P + 2 * (P - 161 / 1000)) := lemma8_L0_mul hDF
  have hbt : (1 / (1 - 6 * yv)) * (1 - 6 * yv) = 1 := div_mul_cancel₀ _ hDbt
  have hqs : (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv) = 6 * yv ^ 2 := div_mul_cancel₀ _ hDbt
  have hL0p : kmL0 P yv * kmDF P = (1 / (1250000 : ℝ)) * PS1D_PolyReflect.eval2 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]] P yv := by
    rw [hL0]; simp only [kmDF, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hDFp : kmDF P = (1 / (625 : ℝ)) * PS1D_PolyReflect.eval2 [[(464, 0)], [(0, 250)]] P yv := by
    simp only [kmDF, PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  calc _ = ((1 / (1 - 6 * yv)) * (1 - 6 * yv)) * (kmL0 P yv * kmDF P) -
             ((6 * c0 + c1 * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) -
               (6 * yv ^ 2 / (1 - 6 * yv)) * (1 - 6 * yv)) * kmDF P := by ring
    _ = _ := by rw [hbt, hqs, hL0p, hDFp]; ring

lemma lemma8_cell_d7_km2_lam_839_857_a {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (839 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (857 / 1000 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ yv) (hBhi : yv ≤ (5/16 - P/4 : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := 9*P/500 + 3317*yv/500 + 33/250
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_839_857_a_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_839_857_a_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(66, 0), (3317, 0)], [(9, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(434, 0), (0, 3317)], [(0, 9)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_839_857_a_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(67136298000, 0), (2941388257296, 0), (0, 24638387595048), (35272900152000, 0), (0, 13962606336000)], [(0, 336522207750), (0, 8759159997582), (77043135340143, 0), (0, 72483179013000), (12758933376000, 0)], [(431200026000, 0), (9317648227411, 0), (0, 78340777953000), (39794916546000, 0), (0, 2821108500000)], [(0, 173942997000), (0, 4390616426000), (33698685612000, 0), (0, 6590241000000)], [(14245992000, 0), (784481673000, 0), (0, 5219745750000)], [(2352375000, 0), (0, 14114250000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(434, 0), (0, 3317)], [(0, 9)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(66, 0), (3317, 0)], [(9, 0)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (13125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_839_857_a_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-87873 / 398000 : ℝ) (31 / 4 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (199000 : ℝ) * ((6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 1656619), (12327714, 0), (0, 16716000), (7164000, 0)], [(4129250, 0), (0, 27163500), (14328000, 0)], [(0, 1194000), (7164000, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(1608243943, 0), (0, 11649267592), (15512448000, 0), (0, 6648192000)], [(0, 4390409500), (30575585000, 0), (0, 21654384000), (3582000000, 0)], [(3172657000, 0), (0, 20229942000), (7164000000, 0)], [(0, 597000000), (3582000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 199 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 2 (PS1D_PolyReflect.mul2 [[(0, 1656619), (12327714, 0), (0, 16716000), (7164000, 0)], [(4129250, 0), (0, 27163500), (14328000, 0)], [(0, 1194000), (7164000, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (248750000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(1608243943, 0), (0, 11649267592), (15512448000, 0), (0, 6648192000)], [(0, 4390409500), (30575585000, 0), (0, 21654384000), (3582000000, 0)], [(3172657000, 0), (0, 20229942000), (7164000000, 0)], [(0, 597000000), (3582000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(108531502006, 0), (1480836036614, 0), (0, 15646001894871), (23426762973000, 0), (0, 11026026432000)], [(0, 181979496556), (0, 5900672399617), (50435481043500, 0), (0, 43746502728000), (5940747000000, 0)], [(129019338250, 0), (4140923181000, 0), (0, 31453634535000), (11897613000000, 0)], [(0, 6319543500), (0, 957580239000), (5972985000000, 0)], [(0, 2686500000), (16119000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 199 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(434, 0), (0, 3317)], [(0, 9)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(66, 0), (3317, 0)], [(9, 0)]] [[(1608243943, 0), (0, 11649267592), (15512448000, 0), (0, 6648192000)], [(0, 4390409500), (30575585000, 0), (0, 21654384000), (3582000000, 0)], [(3172657000, 0), (0, 20229942000), (7164000000, 0)], [(0, 597000000), (3582000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (124375000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

lemma lemma8_cell_d7_km2_lam_839_857_b {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (839 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (857 / 1000 : ℝ))
    (hBlo : (5/16 - P/4 : ℝ) ≤ yv) (hBhi : yv ≤ (1/8 : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := 349/500
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_839_857_b_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_839_857_b_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(349, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(151, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_839_857_b_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(374406378000, 0), (0, 2916148666056), (4897652760000, 0), (0, 2170651392000)], [(0, 1292039295750), (9132948357771, 0), (0, 8257359033000), (1983526272000, 0)], [(1491582095000, 0), (0, 9743899764000), (4632685218000, 0), (0, 438574500000)], [(0, 672629338000), (4174832778000, 0), (0, 834340500000)], [(103032375000, 0), (0, 618194250000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(151, 0)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(349, 0)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (13125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_839_857_b_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-87873 / 398000 : ℝ) (31 / 4 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (199000 : ℝ) * ((6 * (-87873 / 398000 : ℝ) + (31 / 4 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 1656619), (12327714, 0), (0, 16716000), (7164000, 0)], [(4129250, 0), (0, 27163500), (14328000, 0)], [(0, 1194000), (7164000, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(1608243943, 0), (0, 11649267592), (15512448000, 0), (0, 6648192000)], [(0, 4390409500), (30575585000, 0), (0, 21654384000), (3582000000, 0)], [(3172657000, 0), (0, 20229942000), (7164000000, 0)], [(0, 597000000), (3582000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 199 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 2 (PS1D_PolyReflect.mul2 [[(0, 1656619), (12327714, 0), (0, 16716000), (7164000, 0)], [(4129250, 0), (0, 27163500), (14328000, 0)], [(0, 1194000), (7164000, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (248750000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(1608243943, 0), (0, 11649267592), (15512448000, 0), (0, 6648192000)], [(0, 4390409500), (30575585000, 0), (0, 21654384000), (3582000000, 0)], [(3172657000, 0), (0, 20229942000), (7164000000, 0)], [(0, 597000000), (3582000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(299934368134, 0), (0, 2164362744787), (2801666673000, 0), (0, 1160109504000)], [(0, 781150957750), (5365488582500, 0), (0, 3418102008000), (625059000000, 0)], [(568653146500, 0), (0, 3620271879000), (1250118000000, 0)], [(0, 104176500000), (625059000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 199 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(151, 0)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(349, 0)]] [[(1608243943, 0), (0, 11649267592), (15512448000, 0), (0, 6648192000)], [(0, 4390409500), (30575585000, 0), (0, 21654384000), (3582000000, 0)], [(3172657000, 0), (0, 20229942000), (7164000000, 0)], [(0, 597000000), (3582000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (124375000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

lemma lemma8_cell_d7_km2_lam_857_875_a {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (857 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (7 / 8 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ yv) (hBhi : yv ≤ (5/16 - P/4 : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := -1453*P/250 - 3411*yv/500 + 613/100
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_857_875_a_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_857_875_a_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(3065, 0), (0, 3411)], [(0, 2906)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(0, 2565), (3411, 0)], [(2906, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_857_875_a_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(3323330538000, 0), (0, 28271580072360), (61773900375384, 0), (0, 50883041160000), (14358290688000, 0)], [(0, 13523738751750), (108339631754799, 0), (0, 181251714272769), (100081868355000, 0), (0, 13120507008000)], [(21091034611000, 0), (0, 156310508656374), (183218239728000, 0), (0, 55017092970000), (2901055500000, 0)], [(0, 15723891960000), (107049391128000, 0), (0, 76053952134000), (9240682500000, 0)], [(5597254847000, 0), (0, 35436238707000), (11116257750000, 0)], [(0, 759555750000), (4557334500000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(0, 2565), (3411, 0)], [(2906, 0)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(3065, 0), (0, 3411)], [(0, 2906)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (13125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_857_875_a_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-406757 / 1075000 : ℝ) (873 / 100 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (537500 : ℝ) * ((6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 4982771), (36346626, 0), (0, 45150000), (19350000, 0)], [(11679875, 0), (0, 76529250), (38700000, 0)], [(0, 3225000), (19350000, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(9631033651, 0), (0, 68589162856), (83798400000, 0), (0, 35913600000)], [(0, 25202919000), (174084914000, 0), (0, 116977200000), (19350000000, 0)], [(17665475000, 0), (0, 112442850000), (38700000000, 0)], [(0, 3225000000), (19350000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1075 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 4 (PS1D_PolyReflect.mul2 [[(0, 4982771), (36346626, 0), (0, 45150000), (19350000, 0)], [(11679875, 0), (0, 76529250), (38700000, 0)], [(0, 3225000), (19350000, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (1343750000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(9631033651, 0), (0, 68589162856), (83798400000, 0), (0, 35913600000)], [(0, 25202919000), (174084914000, 0), (0, 116977200000), (19350000000, 0)], [(17665475000, 0), (0, 112442850000), (38700000000, 0)], [(0, 3225000000), (19350000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(12988925879470, 0), (0, 107111188755763), (220651156301133, 0), (0, 186394263975000), (61250644800000, 0)], [(0, 49232650451628), (391160175599618, 0), (0, 617500315677000), (325342850400000, 0), (0, 33001425000000)], [(60751519244500, 0), (0, 442163027779500), (447533827275000, 0), (0, 94118400000000)], [(0, 29048272675000), (189161723550000, 0), (0, 89232525000000)], [(4685925000000, 0), (0, 28115550000000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1075 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(0, 2565), (3411, 0)], [(2906, 0)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(3065, 0), (0, 3411)], [(0, 2906)]] [[(9631033651, 0), (0, 68589162856), (83798400000, 0), (0, 35913600000)], [(0, 25202919000), (174084914000, 0), (0, 116977200000), (19350000000, 0)], [(17665475000, 0), (0, 112442850000), (38700000000, 0)], [(0, 3225000000), (19350000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (671875000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

lemma lemma8_cell_d7_km2_lam_857_875_b {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (857 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (7 / 8 : ℝ))
    (hBlo : (5/16 - P/4 : ℝ) ≤ yv) (hBhi : yv ≤ (1/8 : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := -693*P/500 - 693*yv/125 + 304/125
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_857_875_b_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_857_875_b_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(1216, 0), (0, 2772)], [(0, 693)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(0, 716), (2772, 0)], [(693, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_857_875_b_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(1315760298000, 0), (0, 12837584078304), (36471638897568, 0), (0, 36116061408000), (11668478976000, 0)], [(0, 4941860127750), (44555830977756, 0), (0, 100974890562588), (69525661716000, 0), (0, 10662575616000)], [(6963936188000, 0), (0, 57073821403647), (96724693485000, 0), (0, 37234450008000), (2357586000000, 0)], [(0, 4622999107000), (34170980964000, 0), (0, 39202245810000), (6090430500000, 0)], [(1470573366000, 0), (0, 9777181446000), (5722447500000, 0)], [(0, 181132875000), (1086797250000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(0, 716), (2772, 0)], [(693, 0)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(1216, 0), (0, 2772)], [(0, 693)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (13125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_857_875_b_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-406757 / 1075000 : ℝ) (873 / 100 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (537500 : ℝ) * ((6 * (-406757 / 1075000 : ℝ) + (873 / 100 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 4982771), (36346626, 0), (0, 45150000), (19350000, 0)], [(11679875, 0), (0, 76529250), (38700000, 0)], [(0, 3225000), (19350000, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(9631033651, 0), (0, 68589162856), (83798400000, 0), (0, 35913600000)], [(0, 25202919000), (174084914000, 0), (0, 116977200000), (19350000000, 0)], [(17665475000, 0), (0, 112442850000), (38700000000, 0)], [(0, 3225000000), (19350000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1075 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 4 (PS1D_PolyReflect.mul2 [[(0, 4982771), (36346626, 0), (0, 45150000), (19350000, 0)], [(11679875, 0), (0, 76529250), (38700000, 0)], [(0, 3225000), (19350000, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (1343750000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(9631033651, 0), (0, 68589162856), (83798400000, 0), (0, 35913600000)], [(0, 25202919000), (174084914000, 0), (0, 116977200000), (19350000000, 0)], [(17665475000, 0), (0, 112442850000), (38700000000, 0)], [(0, 3225000000), (19350000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(5361409838158, 0), (0, 49767268181284), (130540046995116, 0), (0, 128584426500000), (49776249600000, 0)], [(0, 17797296313184), (159019594419779, 0), (0, 345347567829000), (222098061600000, 0), (0, 26819100000000)], [(18716082733500, 0), (0, 148625998851000), (219907989900000, 0), (0, 60342975000000)], [(0, 7709399587500), (52961172525000, 0), (0, 40228650000000)], [(1117462500000, 0), (0, 6704775000000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1075 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(0, 716), (2772, 0)], [(693, 0)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(1216, 0), (0, 2772)], [(0, 693)]] [[(9631033651, 0), (0, 68589162856), (83798400000, 0), (0, 35913600000)], [(0, 25202919000), (174084914000, 0), (0, 116977200000), (19350000000, 0)], [(17665475000, 0), (0, 112442850000), (38700000000, 0)], [(0, 3225000000), (19350000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (671875000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

lemma lemma8_cell_d7_km2_lam_875_883_a {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (7 / 8 : ℝ) ≤ P) (hAhi : P ≤ (883 / 1000 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ yv) (hBhi : yv ≤ (3/4 - 3*P/4 : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := -293*P/100 - 3401*yv/500 + 451/125
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_875_883_a_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_875_883_a_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(1804, 0), (0, 3401)], [(0, 1465)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(0, 1304), (3401, 0)], [(1465, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_875_883_a_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(1954187178000, 0), (0, 18208052736576), (47912408911944, 0), (0, 45465685272000), (14316196608000, 0)], [(0, 7745078175750), (66806678974176, 0), (0, 137383442741979), (88944535449000, 0), (0, 13082041728000)], [(11684554160000, 0), (0, 91806438879235), (135927246669000, 0), (0, 48281300802000), (2892550500000, 0)], [(0, 8401645623000), (59680906190000, 0), (0, 56090427852000), (7995267000000, 0)], [(2895253330000, 0), (0, 18745005105000), (8240910750000, 0)], [(0, 382914375000), (2297486250000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(0, 1304), (3401, 0)], [(1465, 0)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(1804, 0), (0, 3401)], [(0, 1465)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (13125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_875_883_a_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-41797 / 72500 : ℝ) (249 / 25 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (36250 : ℝ) * ((6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 379141), (2709846, 0), (0, 3045000), (1305000, 0)], [(832300, 0), (0, 5428800), (2610000, 0)], [(0, 217500), (1305000, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(1459033297, 0), (0, 10211343352), (11303040000, 0), (0, 4844160000)], [(0, 3651159600), (24991397600, 0), (0, 15778320000), (2610000000, 0)], [(2471960000, 0), (0, 15701760000), (5220000000, 0)], [(0, 435000000), (2610000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 145 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 8 (PS1D_PolyReflect.mul2 [[(0, 379141), (2709846, 0), (0, 3045000), (1305000, 0)], [(832300, 0), (0, 5428800), (2610000, 0)], [(0, 217500), (1305000, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (181250000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(1459033297, 0), (0, 10211343352), (11303040000, 0), (0, 4844160000)], [(0, 3651159600), (24991397600, 0), (0, 15778320000), (2610000000, 0)], [(2471960000, 0), (0, 15701760000), (5220000000, 0)], [(0, 435000000), (2610000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(1194631351834, 0), (0, 10547185843240), (24804392415861, 0), (0, 22035365655000), (8237494080000, 0)], [(0, 4131140303840), (34865119430365, 0), (0, 66115432033800), (38651340360000, 0), (0, 4438305000000)], [(4703429827000, 0), (0, 35646516742000), (44036567280000, 0), (0, 10788435000000)], [(0, 2096868200000), (13958201700000, 0), (0, 8261955000000)], [(318637500000, 0), (0, 1911825000000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 145 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(0, 1304), (3401, 0)], [(1465, 0)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(1804, 0), (0, 3401)], [(0, 1465)]] [[(1459033297, 0), (0, 10211343352), (11303040000, 0), (0, 4844160000)], [(0, 3651159600), (24991397600, 0), (0, 15778320000), (2610000000, 0)], [(2471960000, 0), (0, 15701760000), (5220000000, 0)], [(0, 435000000), (2610000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (90625000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

lemma lemma8_cell_d7_km2_lam_875_883_b {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (7 / 8 : ℝ) ≤ P) (hAhi : P ≤ (883 / 1000 : ℝ))
    (hBlo : (3/4 - 3*P/4 : ℝ) ≤ yv) (hBhi : yv ≤ (1 - P : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := -1567*P/125 - 267*yv/50 + 3053/250
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_875_883_b_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_875_883_b_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (250 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(3053, 0), (0, 1335)], [(0, 3134)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (250 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(0, 2803), (1335, 0)], [(3134, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_875_883_b_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(3312563349000, 0), (0, 25854915110232), (44551240149240, 0), (0, 27792642024000), (5619559680000, 0)], [(0, 13668323983875), (102520590368433, 0), (0, 133798866991965), (54773685351000, 0), (0, 5135114880000)], [(21698793169000, 0), (0, 153195089310786), (138228513984000, 0), (0, 30804523722000), (1135417500000, 0)], [(0, 16485180456000), (108658395660000, 0), (0, 57512138958000), (5314774500000, 0)], [(5963582633000, 0), (0, 37167001923000), (8313036750000, 0)], [(0, 819149250000), (4914895500000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(0, 2803), (1335, 0)], [(3134, 0)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(3053, 0), (0, 1335)], [(0, 3134)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (6562500000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_875_883_b_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-41797 / 72500 : ℝ) (249 / 25 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (36250 : ℝ) * ((6 * (-41797 / 72500 : ℝ) + (249 / 25 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 379141), (2709846, 0), (0, 3045000), (1305000, 0)], [(832300, 0), (0, 5428800), (2610000, 0)], [(0, 217500), (1305000, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(1459033297, 0), (0, 10211343352), (11303040000, 0), (0, 4844160000)], [(0, 3651159600), (24991397600, 0), (0, 15778320000), (2610000000, 0)], [(2471960000, 0), (0, 15701760000), (5220000000, 0)], [(0, 435000000), (2610000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 145 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 8 (PS1D_PolyReflect.mul2 [[(0, 379141), (2709846, 0), (0, 3045000), (1305000, 0)], [(832300, 0), (0, 5428800), (2610000, 0)], [(0, 217500), (1305000, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (181250000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(1459033297, 0), (0, 10211343352), (11303040000, 0), (0, 4844160000)], [(0, 3651159600), (24991397600, 0), (0, 15778320000), (2610000000, 0)], [(2471960000, 0), (0, 15701760000), (5220000000, 0)], [(0, 435000000), (2610000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(1966224328013, 0), (0, 14657695639343), (21941130300435, 0), (0, 14329047465000), (3233476800000, 0)], [(0, 7364773080664), (54094808686174, 0), (0, 61730054268000), (24429892320000, 0), (0, 1742175000000)], [(9064381533200, 0), (0, 63009767479200), (48046317240000, 0), (0, 7574220000000)], [(0, 4310373820000), (27515895420000, 0), (0, 9921915000000)], [(681645000000, 0), (0, 4089870000000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 145 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(0, 2803), (1335, 0)], [(3134, 0)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(3053, 0), (0, 1335)], [(0, 3134)]] [[(1459033297, 0), (0, 10211343352), (11303040000, 0), (0, 4844160000)], [(0, 3651159600), (24991397600, 0), (0, 15778320000), (2610000000, 0)], [(2471960000, 0), (0, 15701760000), (5220000000, 0)], [(0, 435000000), (2610000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (45312500000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

lemma lemma8_cell_d7_km2_lam_883_891_a {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (883 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (891 / 1000 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ yv) (hBhi : yv ≤ (3/4 - 3*P/4 : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := 173*P/100 + 173*yv/50 - 111/100
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_883_891_a_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_883_891_a_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (100 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(0, 111), (346, 0)], [(173, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (100 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(211, 0), (0, 346)], [(0, 173)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_883_891_a_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(0, 121424132400), (1233777634584, 0), (0, 3754781931024), (4108447728000, 0), (0, 1456455168000)], [(533636185650, 0), (0, 5011900886481), (12471679648134, 0), (0, 8677178874000), (1330898688000, 0)], [(0, 938055093000), (7754273396567, 0), (0, 13355254299000), (4899587616000, 0), (0, 294273000000)], [(792969697000, 0), (0, 5719790422000), (5808257898000, 0), (0, 833773500000)], [(0, 311470751000), (2016480006000, 0), (0, 885933000000)], [(45217875000, 0), (0, 271307250000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(211, 0), (0, 346)], [(0, 173)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(0, 111), (346, 0)], [(173, 0)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (2625000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_883_891_a_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-4528407 / 6650000 : ℝ) (1061 / 100 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (3325000 : ℝ) * ((6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 36860221), (261061326, 0), (0, 279300000), (119700000, 0)], [(78503250, 0), (0, 510919500), (239400000, 0)], [(0, 19950000), (119700000, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(35390946013, 0), (0, 245759485528), (259190400000, 0), (0, 111081600000)], [(0, 86772426500), (591363959000, 0), (0, 361813200000), (59850000000, 0)], [(57765225000, 0), (0, 366541350000), (119700000000, 0)], [(0, 9975000000), (59850000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 3325 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 2 (PS1D_PolyReflect.mul2 [[(0, 36860221), (261061326, 0), (0, 279300000), (119700000, 0)], [(78503250, 0), (0, 510919500), (239400000, 0)], [(0, 19950000), (119700000, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (4156250000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(35390946013, 0), (0, 245759485528), (259190400000, 0), (0, 111081600000)], [(0, 86772426500), (591363959000, 0), (0, 361813200000), (59850000000, 0)], [(57765225000, 0), (0, 366541350000), (119700000000, 0)], [(0, 9975000000), (59850000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(0, 1513684976134), (15951777139003, 0), (0, 49652299906194), (47377599150000, 0), (0, 19217116800000)], [(7157021430862, 0), (0, 65295178849597), (150261332682000, 0), (0, 89329317000000), (10354050000000, 0)], [(0, 10073384879750), (78234236303500, 0), (0, 104803195350000), (25885125000000, 0)], [(5262691962500, 0), (0, 35027501775000), (20708100000000, 0)], [(0, 862837500000), (5177025000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 3325 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(211, 0), (0, 346)], [(0, 173)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 111), (346, 0)], [(173, 0)]] [[(35390946013, 0), (0, 245759485528), (259190400000, 0), (0, 111081600000)], [(0, 86772426500), (591363959000, 0), (0, 361813200000), (59850000000, 0)], [(57765225000, 0), (0, 366541350000), (119700000000, 0)], [(0, 9975000000), (59850000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (415625000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

lemma lemma8_cell_d7_km2_lam_883_891_b {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (883 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (891 / 1000 : ℝ))
    (hBlo : (3/4 - 3*P/4 : ℝ) ≤ yv) (hBhi : yv ≤ (1 - P : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := 1569*P/250 + 1569*yv/250 - 2737/500
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_883_891_b_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_883_891_b_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(0, 2737), (3138, 0)], [(3138, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(3237, 0), (0, 3138)], [(0, 3138)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_883_891_b_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(0, 2976248982000), (25092503727528, 0), (0, 53846062475472), (45115536816000, 0), (0, 13209122304000)], [(12428043200250, 0), (0, 99816939845295), (168956010868302, 0), (0, 92478469986000), (12070404864000, 0)], [(0, 20230223363000), (150203359441302, 0), (0, 177007658148000), (52058333880000, 0), (0, 2668869000000)], [(15832419184000, 0), (0, 107578595838000), (75127284252000, 0), (0, 8896230000000)], [(0, 5869854831000), (37077217236000, 0), (0, 11148529500000)], [(820194750000, 0), (0, 4921168500000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(3237, 0), (0, 3138)], [(0, 3138)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(0, 2737), (3138, 0)], [(3138, 0)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (13125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_883_891_b_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-4528407 / 6650000 : ℝ) (1061 / 100 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (3325000 : ℝ) * ((6 * (-4528407 / 6650000 : ℝ) + (1061 / 100 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 36860221), (261061326, 0), (0, 279300000), (119700000, 0)], [(78503250, 0), (0, 510919500), (239400000, 0)], [(0, 19950000), (119700000, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(35390946013, 0), (0, 245759485528), (259190400000, 0), (0, 111081600000)], [(0, 86772426500), (591363959000, 0), (0, 361813200000), (59850000000, 0)], [(57765225000, 0), (0, 366541350000), (119700000000, 0)], [(0, 9975000000), (59850000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 3325 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 2 (PS1D_PolyReflect.mul2 [[(0, 36860221), (261061326, 0), (0, 279300000), (119700000, 0)], [(78503250, 0), (0, 510919500), (239400000, 0)], [(0, 19950000), (119700000, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (4156250000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(35390946013, 0), (0, 245759485528), (259190400000, 0), (0, 111081600000)], [(0, 86772426500), (591363959000, 0), (0, 361813200000), (59850000000, 0)], [(57765225000, 0), (0, 366541350000), (119700000000, 0)], [(0, 9975000000), (59850000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(0, 41521092311678), (338025737367965, 0), (0, 660679652845482), (525786978150000, 0), (0, 174287030400000)], [(162194908068322, 0), (0, 1269360973340482), (1915485674421000, 0), (0, 949082866200000), (93904650000000, 0)], [(0, 204599210091000), (1472155677171000, 0), (0, 1400502388950000), (281713950000000, 0)], [(99067500525000, 0), (0, 641357328150000), (281713950000000, 0)], [(0, 15650775000000), (93904650000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 3325 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(3237, 0), (0, 3138)], [(0, 3138)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 2737), (3138, 0)], [(3138, 0)]] [[(35390946013, 0), (0, 245759485528), (259190400000, 0), (0, 111081600000)], [(0, 86772426500), (591363959000, 0), (0, 361813200000), (59850000000, 0)], [(57765225000, 0), (0, 366541350000), (119700000000, 0)], [(0, 9975000000), (59850000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (2078125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

lemma lemma8_cell_d7_km2_lam_891_898_a {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (891 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (449 / 500 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ yv) (hBhi : yv ≤ (3/4 - 3*P/4 : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := 509*P/500 + 761*yv/250 - 227/500
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_891_898_a_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_891_898_a_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(0, 227), (1522, 0)], [(509, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(727, 0), (0, 1522)], [(0, 509)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_891_898_a_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(0, 250991382000), (3328239884088, 0), (0, 13530946607568), (16888270896000, 0), (0, 6406718976000)], [(1185521600250, 0), (0, 13719944665629), (46264954265838, 0), (0, 36026717202000), (5854415616000, 0)], [(0, 2306439889000), (21693278139911, 0), (0, 49976935059000), (20343941856000, 0), (0, 1294461000000)], [(2128768569000, 0), (0, 16390028782000), (21978370122000, 0), (0, 3453313500000)], [(0, 885517883000), (5879271798000, 0), (0, 3396987000000)], [(133039875000, 0), (0, 798239250000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(727, 0), (0, 1522)], [(0, 509)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(0, 227), (1522, 0)], [(509, 0)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (13125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_891_898_a_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-1203699 / 1512500 : ℝ) (283 / 25 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (756250 : ℝ) * ((6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 8904847), (62504082, 0), (0, 63525000), (27225000, 0)], [(18392000, 0), (0, 119427000), (54450000, 0)], [(0, 4537500), (27225000, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(34132566289, 0), (0, 235194427384), (235804800000, 0), (0, 101059200000)], [(0, 81978898000), (556221188000, 0), (0, 329168400000), (54450000000, 0)], [(53627200000, 0), (0, 339913200000), (108900000000, 0)], [(0, 9075000000), (54450000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 3025 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 8 (PS1D_PolyReflect.mul2 [[(0, 8904847), (62504082, 0), (0, 63525000), (27225000, 0)], [(18392000, 0), (0, 119427000), (54450000, 0)], [(0, 4537500), (27225000, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (3781250000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(34132566289, 0), (0, 235194427384), (235804800000, 0), (0, 101059200000)], [(0, 81978898000), (556221188000, 0), (0, 329168400000), (54450000000, 0)], [(53627200000, 0), (0, 339913200000), (108900000000, 0)], [(0, 9075000000), (54450000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(0, 2461858143014), (40084189821563, 0), (0, 178654584677874), (176401102350000, 0), (0, 76906051200000)], [(15903029603288, 0), (0, 174131346856153), (537588556143000, 0), (0, 337645393800000), (41436450000000, 0)], [(0, 25080866741000), (210509464746000, 0), (0, 359472003000000), (96730425000000, 0)], [(13908272400000, 0), (0, 94974884400000), (69151500000000, 0)], [(0, 2309587500000), (13857525000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 3025 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(727, 0), (0, 1522)], [(0, 509)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 227), (1522, 0)], [(509, 0)]] [[(34132566289, 0), (0, 235194427384), (235804800000, 0), (0, 101059200000)], [(0, 81978898000), (556221188000, 0), (0, 329168400000), (54450000000, 0)], [(53627200000, 0), (0, 339913200000), (108900000000, 0)], [(0, 9075000000), (54450000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (1890625000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

lemma lemma8_cell_d7_km2_lam_891_898_b {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (891 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (449 / 500 : ℝ))
    (hBlo : (3/4 - 3*P/4 : ℝ) ≤ yv) (hBhi : yv ≤ (1 - P : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := -6717*P/500 - 2539*yv/500 + 653/50
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_891_898_b_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_891_898_b_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(6530, 0), (0, 2539)], [(0, 6717)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(0, 6030), (2539, 0)], [(6717, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_891_898_b_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(7085488938000, 0), (0, 54947716174320), (92692148371416, 0), (0, 55938342600000), (10687686912000, 0)], [(0, 29241101151750), (218274053874018, 0), (0, 278761968367281), (110171858139000, 0), (0, 9766334592000)], [(46441717402000, 0), (0, 326744469615743), (288357898053000, 0), (0, 62118661374000), (2159419500000, 0)], [(0, 35303072495000), (232172850190000, 0), (0, 119937207552000), (10751454000000, 0)], [(12777204804000, 0), (0, 79548507699000), (17311673250000, 0)], [(0, 1755655875000), (10533935250000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(0, 6030), (2539, 0)], [(6717, 0)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(6530, 0), (0, 2539)], [(0, 6717)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (13125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_891_898_b_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-1203699 / 1512500 : ℝ) (283 / 25 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (756250 : ℝ) * ((6 * (-1203699 / 1512500 : ℝ) + (283 / 25 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 8904847), (62504082, 0), (0, 63525000), (27225000, 0)], [(18392000, 0), (0, 119427000), (54450000, 0)], [(0, 4537500), (27225000, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(34132566289, 0), (0, 235194427384), (235804800000, 0), (0, 101059200000)], [(0, 81978898000), (556221188000, 0), (0, 329168400000), (54450000000, 0)], [(53627200000, 0), (0, 339913200000), (108900000000, 0)], [(0, 9075000000), (54450000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 3025 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 8 (PS1D_PolyReflect.mul2 [[(0, 8904847), (62504082, 0), (0, 63525000), (27225000, 0)], [(18392000, 0), (0, 119427000), (54450000, 0)], [(0, 4537500), (27225000, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (3781250000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(34132566289, 0), (0, 235194427384), (235804800000, 0), (0, 101059200000)], [(0, 81978898000), (556221188000, 0), (0, 329168400000), (54450000000, 0)], [(53627200000, 0), (0, 339913200000), (108900000000, 0)], [(0, 9075000000), (54450000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(99729631645210, 0), (0, 726444425678758), (977340974529663, 0), (0, 605095943925000), (128294654400000, 0)], [(0, 360127264916944), (2598990176004689, 0), (0, 2719950999441000), (1027231557000000, 0), (0, 69124275000000)], [(431139099433000, 0), (0, 2967083775798000), (2113376053800000, 0), (0, 321118875000000)], [(0, 199577363700000), (1269941669700000, 0), (0, 434864925000000)], [(30478387500000, 0), (0, 182870325000000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 3025 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(0, 6030), (2539, 0)], [(6717, 0)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(6530, 0), (0, 2539)], [(0, 6717)]] [[(34132566289, 0), (0, 235194427384), (235804800000, 0), (0, 101059200000)], [(0, 81978898000), (556221188000, 0), (0, 329168400000), (54450000000, 0)], [(53627200000, 0), (0, 339913200000), (108900000000, 0)], [(0, 9075000000), (54450000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (1890625000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

lemma lemma8_cell_d7_km2_lam_898_905_a {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (449 / 500 : ℝ) ≤ P) (hAhi : P ≤ (181 / 200 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ yv) (hBhi : yv ≤ (3/4 - 3*P/4 : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := -2197*P/500 - 3279*yv/500 + 49/10
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_898_905_a_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_898_905_a_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(2450, 0), (0, 3279)], [(0, 2197)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(0, 1950), (3279, 0)], [(2197, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_898_905_a_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(2655588138000, 0), (0, 23225490610800), (54000116105976, 0), (0, 46851595560000), (13802648832000, 0)], [(0, 10698693471750), (87609318772818, 0), (0, 156763365387741), (91813208319000, 0), (0, 12612765312000)], [(16482655882000, 0), (0, 124240677522663), (156975025293000, 0), (0, 50176711494000), (2788789500000, 0)], [(0, 12130154935000), (83589457590000, 0), (0, 64944951192000), (8375724000000, 0)], [(4269238564000, 0), (0, 27199137759000), (9502238250000, 0)], [(0, 574240875000), (3445445250000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(0, 1950), (3279, 0)], [(2197, 0)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(2450, 0), (0, 3279)], [(0, 2197)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (13125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_898_905_a_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-20034153 / 22100000 : ℝ) (1201 / 100 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (11050000 : ℝ) * ((6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 137452459), (957314754, 0), (0, 928200000), (397800000, 0)], [(276360500, 0), (0, 1790763000), (795600000, 0)], [(0, 66300000), (397800000, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(65746437701, 0), (0, 450000820856), (430684800000, 0), (0, 184579200000)], [(0, 155102486750), (1048142720500, 0), (0, 601208400000), (99450000000, 0)], [(99853325000, 0), (0, 632269950000), (198900000000, 0)], [(0, 16575000000), (99450000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 5525 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 137452459), (957314754, 0), (0, 928200000), (397800000, 0)], [(276360500, 0), (0, 1790763000), (795600000, 0)], [(0, 66300000), (397800000, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (6906250000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(65746437701, 0), (0, 450000820856), (430684800000, 0), (0, 184579200000)], [(0, 155102486750), (1048142720500, 0), (0, 601208400000), (99450000000, 0)], [(99853325000, 0), (0, 632269950000), (198900000000, 0)], [(0, 16575000000), (99450000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(73621081876850, 0), (0, 600237463912502), (1152075015747087, 0), (0, 875096003925000), (302617598400000, 0)], [(0, 249041510230886), (1959612794397466, 0), (0, 3000913604034750), (1527665373000000, 0), (0, 163048275000000)], [(281244317319875, 0), (0, 2036107081056750), (2031998185425000, 0), (0, 435342375000000)], [(0, 123924040012500), (807134227575000, 0), (0, 381539925000000)], [(18207637500000, 0), (0, 109245825000000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 5525 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(0, 1950), (3279, 0)], [(2197, 0)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(2450, 0), (0, 3279)], [(0, 2197)]] [[(65746437701, 0), (0, 450000820856), (430684800000, 0), (0, 184579200000)], [(0, 155102486750), (1048142720500, 0), (0, 601208400000), (99450000000, 0)], [(99853325000, 0), (0, 632269950000), (198900000000, 0)], [(0, 16575000000), (99450000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (3453125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

lemma lemma8_cell_d7_km2_lam_898_905_b {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (449 / 500 : ℝ) ≤ P) (hAhi : P ≤ (181 / 200 : ℝ))
    (hBlo : (3/4 - 3*P/4 : ℝ) ≤ yv) (hBhi : yv ≤ (1 - P : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := -66*P/25 - 493*yv/100 + 333/100
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_898_905_b_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_898_905_b_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (100 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(333, 0), (0, 493)], [(0, 264)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (100 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(0, 233), (493, 0)], [(264, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_898_905_b_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(360653307600, 0), (0, 3216735166152), (7786293815592, 0), (0, 6930161784000), (2075238144000, 0)], [(0, 1424624998350), (11842910490123, 0), (0, 22089695012847), (13420830717000, 0), (0, 1896338304000)], [(2138786799000, 0), (0, 16324388643056), (21730251342000, 0), (0, 7265965518000), (419296500000, 0)], [(0, 1528981266000), (10650295996000, 0), (0, 8902458294000), (1202890500000, 0)], [(524039943000, 0), (0, 3360415533000), (1297055250000, 0)], [(0, 69003000000), (414018000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(0, 233), (493, 0)], [(264, 0)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(333, 0), (0, 493)], [(0, 264)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (2625000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_898_905_b_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-20034153 / 22100000 : ℝ) (1201 / 100 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (11050000 : ℝ) * ((6 * (-20034153 / 22100000 : ℝ) + (1201 / 100 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 137452459), (957314754, 0), (0, 928200000), (397800000, 0)], [(276360500, 0), (0, 1790763000), (795600000, 0)], [(0, 66300000), (397800000, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(65746437701, 0), (0, 450000820856), (430684800000, 0), (0, 184579200000)], [(0, 155102486750), (1048142720500, 0), (0, 601208400000), (99450000000, 0)], [(99853325000, 0), (0, 632269950000), (198900000000, 0)], [(0, 16575000000), (99450000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 5525 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(0, 137452459), (957314754, 0), (0, 928200000), (397800000, 0)], [(276360500, 0), (0, 1790763000), (795600000, 0)], [(0, 66300000), (397800000, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (6906250000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(65746437701, 0), (0, 450000820856), (430684800000, 0), (0, 184579200000)], [(0, 155102486750), (1048142720500, 0), (0, 601208400000), (99450000000, 0)], [(99853325000, 0), (0, 632269950000), (198900000000, 0)], [(0, 16575000000), (99450000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(10120133208754, 0), (0, 83746163024833), (166649380322229, 0), (0, 128308019775000), (45498772800000, 0)], [(0, 32922799352707), (263113110693917, 0), (0, 423443882003250), (221806650000000, 0), (0, 24514425000000)], [(35726144363500, 0), (0, 261559142893500), (277662626475000, 0), (0, 62156250000000)], [(0, 15211076400000), (99727995900000, 0), (0, 50769225000000)], [(2187900000000, 0), (0, 13127400000000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 5525 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(0, 233), (493, 0)], [(264, 0)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(333, 0), (0, 493)], [(0, 264)]] [[(65746437701, 0), (0, 450000820856), (430684800000, 0), (0, 184579200000)], [(0, 155102486750), (1048142720500, 0), (0, 601208400000), (99450000000, 0)], [(99853325000, 0), (0, 632269950000), (198900000000, 0)], [(0, 16575000000), (99450000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (690625000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

lemma lemma8_cell_d7_km2_lam_905_930_a {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (181 / 200 : ℝ) ≤ P) (hAhi : P ≤ (93 / 100 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ yv) (hBhi : yv ≤ (3/4 - 3*P/4 : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := -3*P/4 + 569*yv/250 + 593/500
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_905_930_a_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_905_930_a_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(593, 0), (1138, 0)], [(0, 375)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(0, 93), (0, 1138)], [(375, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_905_930_a_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(639331818000, 0), (0, 3625717477992), (0, 1507728587472), (9239728176000, 0), (0, 4790306304000)], [(0, 2514612159750), (14126630441247, 0), (9333731380302, 0), (0, 20661047442000), (4377348864000, 0)], [(3633097915000, 0), (0, 20364014375125), (0, 11365306167000), (11620352016000, 0), (0, 967869000000)], [(0, 2439587291000), (13764813290000, 0), (5781763986000, 0), (0, 1939423500000)], [(784193625000, 0), (0, 4531748250000), (0, 1040481000000)], [(0, 98015625000), (588093750000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(0, 93), (0, 1138)], [(375, 0)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(593, 0), (1138, 0)], [(0, 375)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (13125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_905_930_a_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-128 / 125 : ℝ) (637 / 50 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (250 : ℝ) * ((6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 3286), (22716, 0), (0, 21000), (9000, 0)], [(6435, 0), (0, 41610), (18000, 0)], [(0, 1500), (9000, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(12553921, 0), (0, 85372792), (77952000, 0), (0, 33408000)], [(0, 29102720), (195888320, 0), (0, 108816000), (18000000, 0)], [(18438000, 0), (0, 116628000), (36000000, 0)], [(0, 3000000), (18000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 8 (PS1D_PolyReflect.mul2 [[(0, 3286), (22716, 0), (0, 21000), (9000, 0)], [(6435, 0), (0, 41610), (18000, 0)], [(0, 1500), (9000, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (1250000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(12553921, 0), (0, 85372792), (77952000, 0), (0, 33408000)], [(0, 29102720), (195888320, 0), (0, 108816000), (18000000, 0)], [(18438000, 0), (0, 116628000), (36000000, 0)], [(0, 3000000), (18000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(3662518138, 0), (0, 18493424089), (0, 20774998002), (30861102000, 0), (0, 19009152000)], [(0, 10695512480), (56362950075, 0), (63508885080, 0), (0, 63971304000), (10242000000, 0)], [(10689627000, 0), (0, 60733040000), (0, 27370332000), (17109000000, 0)], [(0, 4159125000), (24372750000, 0), (3492000000, 0)], [(562500000, 0), (0, 3375000000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(0, 93), (0, 1138)], [(375, 0)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(593, 0), (1138, 0)], [(0, 375)]] [[(12553921, 0), (0, 85372792), (77952000, 0), (0, 33408000)], [(0, 29102720), (195888320, 0), (0, 108816000), (18000000, 0)], [(18438000, 0), (0, 116628000), (36000000, 0)], [(0, 3000000), (18000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (625000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

lemma lemma8_cell_d7_km2_lam_905_930_b {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (181 / 200 : ℝ) ≤ P) (hAhi : P ≤ (93 / 100 : ℝ))
    (hBlo : (3/4 - 3*P/4 : ℝ) ≤ yv) (hBhi : yv ≤ (1 - P : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := -2219*P/500 - 492*yv/125 + 1217/250
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_905_930_b_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_905_930_b_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(2434, 0), (0, 1968)], [(0, 2219)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(0, 1934), (1968, 0)], [(2219, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_905_930_b_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(2638215978000, 0), (0, 21674507533296), (43373979412992, 0), (0, 32456011392000), (8284114944000, 0)], [(0, 10669110495750), (83022727802322, 0), (0, 125448130063872), (62857514160000, 0), (0, 7569967104000)], [(16497926234000, 0), (0, 119608551320001), (125900628759000, 0), (0, 34454789208000), (1673784000000, 0)], [(0, 12183907553000), (81794124648000, 0), (0, 51794325054000), (5792755500000, 0)], [(4301276528000, 0), (0, 27055979418000), (7489921500000, 0)], [(0, 579991125000), (3479946750000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(0, 1934), (1968, 0)], [(2219, 0)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(2434, 0), (0, 1968)], [(0, 2219)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (13125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_905_930_b_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-128 / 125 : ℝ) (637 / 50 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (250 : ℝ) * ((6 * (-128 / 125 : ℝ) + (637 / 50 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 3286), (22716, 0), (0, 21000), (9000, 0)], [(6435, 0), (0, 41610), (18000, 0)], [(0, 1500), (9000, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(12553921, 0), (0, 85372792), (77952000, 0), (0, 33408000)], [(0, 29102720), (195888320, 0), (0, 108816000), (18000000, 0)], [(18438000, 0), (0, 116628000), (36000000, 0)], [(0, 3000000), (18000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 8 (PS1D_PolyReflect.mul2 [[(0, 3286), (22716, 0), (0, 21000), (9000, 0)], [(6435, 0), (0, 41610), (18000, 0)], [(0, 1500), (9000, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (1250000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(12553921, 0), (0, 85372792), (77952000, 0), (0, 33408000)], [(0, 29102720), (195888320, 0), (0, 108816000), (18000000, 0)], [(18438000, 0), (0, 116628000), (36000000, 0)], [(0, 3000000), (18000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(14036214394, 0), (0, 106520243974), (164159883072, 0), (0, 111157200000), (32873472000, 0)], [(0, 46954666944), (349120678271, 0), (0, 425914415880), (189663120000, 0), (0, 17712000000)], [(52652013840, 0), (0, 368412359040), (300029304000, 0), (0, 55395000000)], [(0, 22998461000), (147599766000, 0), (0, 57654000000)], [(3328500000, 0), (0, 19971000000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(0, 1934), (1968, 0)], [(2219, 0)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(2434, 0), (0, 1968)], [(0, 2219)]] [[(12553921, 0), (0, 85372792), (77952000, 0), (0, 33408000)], [(0, 29102720), (195888320, 0), (0, 108816000), (18000000, 0)], [(18438000, 0), (0, 116628000), (36000000, 0)], [(0, 3000000), (18000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (625000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

lemma lemma8_cell_d7_km2_lam_930_966 {lam P yv : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hAlo : (93 / 100 : ℝ) ≤ P) (hAhi : P ≤ (483 / 500 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ yv) (hBhi : yv ≤ (1 - P : ℝ))
    (hf1_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) -
          (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)) < 0)
    (hf2_lt : (1 - lam) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5)) - (2 * P - 1)) +
        lam * ((1 / (1 - 6 * yv)) * ((1 - 2 * (161 / 1000 : ℝ) - 2 * yv) *
          (1 + 2 * (P - 161 / 1000) / (1 - 2 * (161 / 1000) - 2 * (P - 161 / 1000) / 5))) -
          (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))) < 0) :
    False := by
  have hDF_pos : 0 < kmDF P := by dsimp only [kmDF]; linarith only [hAlo, hAhi]
  have hDF_ne : kmDF P ≠ 0 := ne_of_gt hDF_pos
  have hDp0_pos : (0 : ℝ) < 24 - 9 * P := by linarith only [hAlo, hAhi]
  have hDp0_ne : (24 - 9 * P) ≠ 0 := ne_of_gt hDp0_pos
  have hDbt_pos : (0 : ℝ) < 1 - 6 * yv := by linarith only [hAlo, hAhi, hBlo, hBhi]
  have hDbt_ne : (1 - 6 * yv) ≠ 0 := ne_of_gt hDbt_pos
  let f1_0 : ℝ := kmL0 P yv - (4 - 2 * (1 - P) - (6 * P ^ 2 / (24 - 9 * P) + (3 / 2 : ℝ) * (yv ^ 2 + (1 - P - yv) ^ 2)))
  let f1_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (4 - 2 * (1 - P) - 2 * (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2) - (2 / 21 : ℝ) * (8 * P - 6) ^ 2)
  let f2_0 : ℝ := kmL0 P yv - (2 * P - 1)
  let f2_1 : ℝ := (1 / (1 - 6 * yv)) * kmL0 P yv - (6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * P - (1 - P) - (6 * yv ^ 2 / (1 - 6 * yv) + 6 * (1 - P - yv) ^ 2))
  let lam0 : ℝ := -363*P/100 - 2251*yv/500 + 1023/250
  have hf11 : 0 < f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_930_966_f11 hAlo hAhi hBlo hBhi
    have hid := km_f11_eq P yv hDF_ne hDbt_ne
    have hpos : 0 < f1_1 * (kmDF P * (1 - 6 * yv)) := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt (mul_pos hDF_pos hDbt_pos))
  have hf20 : 0 < f2_0 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_930_966_f20 hAlo hAhi hBlo hBhi
    have hid := km_f20_eq P yv hDF_ne
    have hpos : 0 < f2_0 * kmDF P := pos_of_mul_pos_right (hid.symm ▸ hc) (by positivity)
    exact pos_of_mul_pos_left hpos (le_of_lt hDF_pos)
  have hLnum : (500 : ℝ) * lam0 = PS1D_PolyReflect.eval2 [[(2046, 0), (0, 2251)], [(0, 1815)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hLom : (500 : ℝ) * (1 - lam0) = PS1D_PolyReflect.eval2 [[(0, 1546), (2251, 0)], [(1815, 0)]] P yv := by
    dsimp only [lam0]; simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  have hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_930_966_f1l hAlo hAhi hBlo hBhi
    have h10 := km_f10_eq P yv hDF_ne hDp0_ne
    have h11 := km_f11_eq P yv hDF_ne hDbt_ne
    have hDp0e : 24 - 9 * P = PS1D_PolyReflect.eval2 [[(24, 0)], [(0, 9)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 6 [[(2216941098000, 0), (0, 18888648463824), (41389505296344, 0), (0, 33915736008000), (9475377408000, 0)], [(0, 8933823327750), (71513359056294, 0), (0, 119189299470129), (65921708475000, 0), (0, 8658534528000)], [(13735242270000, 0), (0, 101740009823885), (119065279863000, 0), (0, 35979952302000), (1914475500000, 0)], [(0, 10074294477000), (68632541614000, 0), (0, 49046685252000), (6010767000000, 0)], [(3534732780000, 0), (0, 22397063055000), (7131998250000, 0)], [(0, 474395625000), (2846373750000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 21 (PS1D_PolyReflect.mul2 [[(0, 1546), (2251, 0)], [(1815, 0)]] [[(0, 2585064), (0, 76529616), (619056000, 0), (0, 400896000)], [(0, 71846601), (472410606, 0), (0, 309042000), (366336000, 0)], [(126282000, 0), (0, 796248000), (244836000, 0), (0, 81000000)], [(0, 56028000), (349668000, 0), (0, 81000000)], [(6750000, 0), (0, 40500000)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(2046, 0), (0, 2251)], [(0, 1815)]] [[(269178069, 0), (0, 2059959000), (3273984000, 0), (0, 1403136000)], [(0, 797388000), (5590896000, 0), (0, 4570272000), (756000000, 0)], [(721640000, 0), (0, 4581840000), (1512000000, 0)], [(0, 190000000), (1140000000, 0)]]) [[(24, 0)], [(0, 9)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h10, ← h11, ← hDp0e] at halg
    exact combine_lam_f1 (f1_0 := f1_0) (f1_1 := f1_1) (Ktot := (13125000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos (mul_pos hDF_pos hDp0_pos) hDbt_pos)
  have hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
    have hc := PS1D_Wave3B_Certs.cert_d7_km2_lam_930_966_f2l hAlo hAhi hBlo hBhi
    have h20 := km_f20_eq P yv hDF_ne
    have h21_raw := km_f21_eq P yv (-297 / 250 : ℝ) (69 / 5 : ℝ) hDF_ne hDbt_ne
    have hQ21 : (125 : ℝ) * ((6 * (-297 / 250 : ℝ) + (69 / 5 : ℝ) * P - (1 - P) - 6 * (1 - P - yv) ^ 2) * (1 - 6 * yv) - 6 * yv ^ 2) =
        PS1D_PolyReflect.eval2 [[(0, 1766), (12096, 0), (0, 10500), (4500, 0)], [(3350, 0), (0, 21600), (9000, 0)], [(0, 750), (4500, 0)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg21 : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 1 [[(13467073, 0), (0, 90851704), (77952000, 0), (0, 33408000)], [(0, 30578400), (204742400, 0), (0, 108816000), (18000000, 0)], [(18968000, 0), (0, 119808000), (36000000, 0)], [(0, 3000000), (18000000, 0)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.sub2
          (PS1D_PolyReflect.scale2 1 [[(356289, 0), (0, 1051000)], [(1356000, 0), (0, 4000000)]])
          (PS1D_PolyReflect.scale2 16 (PS1D_PolyReflect.mul2 [[(0, 1766), (12096, 0), (0, 10500), (4500, 0)], [(3350, 0), (0, 21600), (9000, 0)], [(0, 750), (4500, 0)]] [[(464, 0)], [(0, 250)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_sub, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg21
    have h21 : (1250000 : ℝ) * (f2_1 * (kmDF P * (1 - 6 * yv))) = PS1D_PolyReflect.eval2 [[(13467073, 0), (0, 90851704), (77952000, 0), (0, 33408000)], [(0, 30578400), (204742400, 0), (0, 108816000), (18000000, 0)], [(18968000, 0), (0, 119808000), (36000000, 0)], [(0, 3000000), (18000000, 0)]] P yv :=
      combine_h21 (F := f2_1) h21_raw hQ21 halg21 (by norm_num) (by norm_num) (by norm_num)
    have hDbte : 1 - 6 * yv = PS1D_PolyReflect.eval2 [[(1, 0), (0, 6)]] P yv := by
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
    have halg : PS1D_PolyReflect.eval2 (PS1D_PolyReflect.scale2 2 [[(12784060282, 0), (0, 99884061202), (167268246735, 0), (0, 114813957000), (37600704000, 0)], [(0, 41564579680), (315697149675, 0), (0, 423076084200), (198216168000, 0), (0, 20259000000)], [(45473662000, 0), (0, 322137296000), (285449424000, 0), (0, 56853000000)], [(0, 19374960000), (125071260000, 0), (0, 52929000000)], [(2722500000, 0), (0, 16335000000)]]) P yv =
        PS1D_PolyReflect.eval2 (PS1D_PolyReflect.add2
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 (PS1D_PolyReflect.mul2 [[(0, 1546), (2251, 0)], [(1815, 0)]] [[(1284289, 0), (0, 1051000)], [(0, 1000000), (0, 4000000)], [(1000000, 0)]]) [[(1, 0), (0, 6)]]))
          (PS1D_PolyReflect.scale2 1 (PS1D_PolyReflect.mul2 [[(2046, 0), (0, 2251)], [(0, 1815)]] [[(13467073, 0), (0, 90851704), (77952000, 0), (0, 33408000)], [(0, 30578400), (204742400, 0), (0, 108816000), (18000000, 0)], [(18968000, 0), (0, 119808000), (36000000, 0)], [(0, 3000000), (18000000, 0)]]))) P yv :=
      PS1D_PolyReflect.eval2_eq rfl P yv
    simp only [PS1D_PolyReflect.eval2_scale, PS1D_PolyReflect.eval2_add, PS1D_PolyReflect.eval2_mul, Nat.cast_ofNat, Nat.cast_one] at halg
    rw [← hLom, ← hLnum, ← h20, ← h21, ← hDbte] at halg
    exact combine_lam_f2 (f2_0 := f2_0) (f2_1 := f2_1) (Ktot := (625000000 : ℝ)) (by ring) halg (by norm_num) (by norm_num) (by positivity) (by positivity) hc (mul_pos hDF_pos hDbt_pos)
  rcases lemma8_lam_split hlam0 hlam1 hf11 hf1l hf20 hf2l with h1 | h2
  · dsimp only [f1_0, f1_1, kmL0, kmDF] at h1; linarith only [h1, hf1_lt]
  · dsimp only [f2_0, f2_1, kmL0, kmDF] at h2; linarith only [h2, hf2_lt]

end MathStudio.PS1D_Wave3B_Dispatch
