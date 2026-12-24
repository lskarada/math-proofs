import MathStudio.Solutions.PS1D_Certs_01
import Mathlib.Tactic.NormNum

namespace MathStudio.PS1D_Wave3B_Certs

lemma cert_d8_km4_1_hi_f11 {P y : ℝ}
    (hAlo : (46 / 125 : ℝ) ≤ P) (hAhi : P ≤ (5 / 9 : ℝ))
    (hBlo : (1/4 - P/4 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (2*P^3*y^2 - 2*P^3*y + 4*P^2*y^3 - 3013*P^2*y^2/250 + 2013*P^2*y/250 + 2*P*y^4 + 11862*P*y^3/125 - 46601*P*y^2/750 + 19007*P*y/2250 - 114*P/125 - 763*y^4/250 - 3191*y^3/500 - 7152647*y^2/750000 + 13288001*y/2250000 - 8493/31250 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 611496), (13288001, 0), (0, 21457941), (0, 14359500), (0, 6867000)], [(0, 2052000), (19007000, 0), (0, 139803000), (213516000, 0), (4500000, 0)], [(0, 0), (18117000, 0), (0, 27117000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]] P y := by
    by_cases hdeg : P = (46 / 125 : ℝ)
    · subst hdeg
      have hy_eq : y = (79 / 500 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (46 / 125 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 611496), (13288001, 0), (0, 21457941), (0, 14359500), (0, 6867000)], [(0, 2052000), (19007000, 0), (0, 139803000), (213516000, 0), (4500000, 0)], [(0, 0), (18117000, 0), (0, 27117000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]]
        (0, 414) (1125, 0) (625, 0) (0, 1125) (0, 125) (125, 0) (500, 0) (79, 0) (0, 0) (0, 500)
        (0, 46) (125, 0) 4 171499292041038187500 1 1000 2250000
        [[220094633337943041, 880378533351772164, 1320567800027658246, 880378533351772164, 220094633337943041], [1015636571028782127, 4124118135765179646, 6278534981122846176, 4247261839065281922, 1077208422678833265], [1852753829700780000, 7730231463689473836, 12032593122336428610, 8285507172407555712, 2130391684059820938], [1647579448071339750, 7208925065971017750, 11599736167162885194, 8165641747367248092, 2127251198104040898], [697015593757125000, 3320004798765679500, 5613598136816928000, 4062307128687017388, 1071687868054236837], [106663093875000000, 597611743882125000, 1088514677436214750, 815289248013815250, 217714564669126653]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 611496), (13288001, 0), (0, 21457941), (0, 14359500), (0, 6867000)], [(0, 2052000), (19007000, 0), (0, 139803000), (213516000, 0), (4500000, 0)], [(0, 0), (18117000, 0), (0, 27117000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]] P y = (2250000 : ℝ) * (2*P^3*y^2 - 2*P^3*y + 4*P^2*y^3 - 3013*P^2*y^2/250 + 2013*P^2*y/250 + 2*P*y^4 + 11862*P*y^3/125 - 46601*P*y^2/750 + 19007*P*y/2250 - 114*P/125 - 763*y^4/250 - 3191*y^3/500 - 7152647*y^2/750000 + 13288001*y/2250000 - 8493/31250 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km4_1_hi_comb {P y : ℝ}
    (hAlo : (46 / 125 : ℝ) ≤ P) (hAhi : P ≤ (5 / 9 : ℝ))
    (hBlo : (1/4 - P/4 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (98*P^3*y^2/25 - 98*P^3*y/25 + 73*P^2*y^3/10 - 149887*P^2*y^2/6250 + 52131*P^2*y/3125 + 5*P*y^4 + 765801*P*y^3/5000 - 75539*P*y^2/750 + 526171*P*y/45000 - 912*P/625 - 763*y^4/100 - 22409*y^3/5000 - 339473*y^2/18750 + 10477003*y/1125000 - 33972/78125 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 2445984), (52385015, 0), (0, 101841900), (0, 25210125), (0, 42918750)], [(0, 8208000), (65771375, 0), (0, 566542500), (861526125, 0), (28125000, 0)], [(0, 0), (93835800, 0), (0, 134898300), (41062500, 0)], [(0, 0), (0, 22050000), (22050000, 0)]] P y := by
    by_cases hdeg : P = (46 / 125 : ℝ)
    · subst hdeg
      have hy_eq : y = (79 / 500 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (46 / 125 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 2445984), (52385015, 0), (0, 101841900), (0, 25210125), (0, 42918750)], [(0, 8208000), (65771375, 0), (0, 566542500), (861526125, 0), (28125000, 0)], [(0, 0), (93835800, 0), (0, 134898300), (41062500, 0)], [(0, 0), (0, 22050000), (22050000, 0)]]
        (0, 414) (1125, 0) (625, 0) (0, 1125) (0, 125) (125, 0) (500, 0) (79, 0) (0, 0) (0, 500)
        (0, 46) (125, 0) 4 3429985840820763750000 1 1000 5625000
        [[11810566660561582887, 47242266642246331548, 70863399963369497322, 47242266642246331548, 11810566660561582887], [54746868743596164339, 221474095509285209610, 335941074066278642796, 226447336579086314118, 57233489278496716593], [100891918806622281000, 419373567802513895238, 649317814004183682186, 444082599827314802658, 113246434819022734710], [90620682277545000000, 397747253813393556000, 637683741227814445584, 444842479248248054898, 114285309556282165314], [38335223931525000000, 186913871422101000000, 316918355284461645000, 227053437363611604810, 58712438466675078435], [5671769388750000000, 34312381562775000000, 63477377078933000000, 47088488005838370000, 12250641111480514125]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 2445984), (52385015, 0), (0, 101841900), (0, 25210125), (0, 42918750)], [(0, 8208000), (65771375, 0), (0, 566542500), (861526125, 0), (28125000, 0)], [(0, 0), (93835800, 0), (0, 134898300), (41062500, 0)], [(0, 0), (0, 22050000), (22050000, 0)]] P y = (5625000 : ℝ) * (98*P^3*y^2/25 - 98*P^3*y/25 + 73*P^2*y^3/10 - 149887*P^2*y^2/6250 + 52131*P^2*y/3125 + 5*P*y^4 + 765801*P*y^3/5000 - 75539*P*y^2/750 + 526171*P*y/45000 - 912*P/625 - 763*y^4/100 - 22409*y^3/5000 - 339473*y^2/18750 + 10477003*y/1125000 - 33972/78125 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km4_2_lo_f11 {P y : ℝ}
    (hAlo : (5 / 9 : ℝ) ≤ P) (hAhi : P ≤ (79 / 100 : ℝ))
    (hBlo : (1/4 - P/4 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (12*P^3*y - 2*P^3 + 24*P^2*y^2 - 6539*P^2*y/125 + 2013*P^2/250 + 12*P*y^3 - 8578*P*y^2/125 + 15471*P*y/250 - 1013*P/125 - 2289*y^3/125 + 6104*y^2/125 - 5183*y/250 + 648687/250000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(648687, 0), (0, 5183000), (12208000, 0), (0, 4578000)], [(0, 2026000), (15471000, 0), (0, 17156000), (3000000, 0)], [(2013000, 0), (0, 13078000), (6000000, 0)], [(0, 500000), (3000000, 0)]] P y := by
    by_cases hdeg : P = (5 / 9 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (5 / 9 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(648687, 0), (0, 5183000), (12208000, 0), (0, 4578000)], [(0, 2026000), (15471000, 0), (0, 17156000), (3000000, 0)], [(2013000, 0), (0, 13078000), (6000000, 0)], [(0, 500000), (3000000, 0)]]
        (0, 500) (900, 0) (711, 0) (0, 900) (0, 9) (9, 0) (36, 0) (4, 0) (0, 0) (0, 36)
        (0, 5) (9, 0) 3 138716646958944 1 1000 250000
        [[6867991008000, 20603973024000, 20603973024000, 6867991008000], [24818225472000, 77689154496000, 80923632576000, 28052703552000], [34031920532400, 111528650624400, 121817001762400, 44320271670400], [21957610624893, 74461197111048, 84348703603632, 31804093820800], [5786729181648, 19779873625728, 22692791837952, 8668534694400]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(648687, 0), (0, 5183000), (12208000, 0), (0, 4578000)], [(0, 2026000), (15471000, 0), (0, 17156000), (3000000, 0)], [(2013000, 0), (0, 13078000), (6000000, 0)], [(0, 500000), (3000000, 0)]] P y = (250000 : ℝ) * (12*P^3*y - 2*P^3 + 24*P^2*y^2 - 6539*P^2*y/125 + 2013*P^2/250 + 12*P*y^3 - 8578*P*y^2/125 + 15471*P*y/250 - 1013*P/125 - 2289*y^3/125 + 6104*y^2/125 - 5183*y/250 + 648687/250000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_t2_lo_R1_comb {P y : ℝ}
    (hAlo : (1 / 7 : ℝ) ≤ P) (hAhi : P ≤ (6 / 7 : ℝ))
    (hBlo : (0 : ℝ) ≤ y) (hBhi : y ≤ (1/7 : ℝ)) :
    0 < (-196*P*y^2/33 - 4102*P*y/825 - 14*y^2/11 - 293*y/275 + 1292/1155 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(6460, 0), (0, 6153), (0, 7350)], [(0, 0), (0, 28714), (0, 34300)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(6460, 0), (0, 6153), (0, 7350)], [(0, 0), (0, 28714), (0, 34300)]]
      (0, 1) (7, 0) (6, 0) (0, 7) (0, 0) (0, 0) (7, 0) (1, 0) (0, 0) (0, 7)
      (1, 0) (0, 0) 2 1 5 1000 5775
      [[258169, 457738, 189569], [258169, 340538, 52369]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(6460, 0), (0, 6153), (0, 7350)], [(0, 0), (0, 28714), (0, 34300)]] P y = (5775 : ℝ) * (-196*P*y^2/33 - 4102*P*y/825 - 14*y^2/11 - 293*y/275 + 1292/1155 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_t2_lo_R2_comb {P y : ℝ}
    (hAlo : (6 / 7 : ℝ) ≤ P) (hAhi : P ≤ (1 : ℝ))
    (hBlo : (0 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (-196*P*y^2/33 - 4102*P*y/825 - 14*y^2/11 - 293*y/275 + 1292/1155 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(6460, 0), (0, 6153), (0, 7350)], [(0, 0), (0, 28714), (0, 34300)]] P y := by
    by_cases hdeg : P = (1 : ℝ)
    · subst hdeg
      have hy_eq : y = (0 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (1 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(6460, 0), (0, 6153), (0, 7350)], [(0, 0), (0, 28714), (0, 34300)]]
        (0, 6) (7, 0) (7, 0) (0, 7) (0, 0) (0, 0) (1, 0) (1, 0) (0, 1) (0, 1)
        (1, 0) (0, 1) 2 1 25 1000 5775
        [[258169, 340538, 52369], [774507, 1173974, 365467], [774507, 1349774, 575267], [258169, 516338, 258169]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(6460, 0), (0, 6153), (0, 7350)], [(0, 0), (0, 28714), (0, 34300)]] P y = (5775 : ℝ) * (-196*P*y^2/33 - 4102*P*y/825 - 14*y^2/11 - 293*y/275 + 1292/1155 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_t3_lo_R1_comb {P y : ℝ}
    (hAlo : (151 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (849 / 1000 : ℝ))
    (hBlo : (1/11 - P/11 : ℝ) ≤ y) (hBhi : y ≤ (151/1000 : ℝ)) :
    0 < (-39*P^3/1100 + 88909*P^2/100000 - 1458*P*y^3/25 + 34773*P*y^2/6250 - 14481*P*y/6250 - 19*P/50 - 172611*y^3/12500 + 52585557*y^2/6250000 - 3428779*y/6250000 + 14130661/25000000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(155437271, 0), (0, 150866276), (2313764508, 0), (0, 3797442000)], [(0, 104500000), (0, 637164000), (1530012000, 0), (0, 16038000000)], [(244499750, 0)], [(0, 9750000)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(155437271, 0), (0, 150866276), (2313764508, 0), (0, 3797442000)], [(0, 104500000), (0, 637164000), (1530012000, 0), (0, 16038000000)], [(244499750, 0)], [(0, 9750000)]]
      (0, 151) (1000, 0) (849, 0) (0, 1000) (0, 1000) (1000, 0) (11000, 0) (1661, 0) (0, 0) (0, 11000)
      (661, 0) (1000, 0) 3 3590187031442000 1 1000 275000000
      [[2089581113564525, 6307376910470405, 6437063699273515, 2181430741429555], [7493572861012050, 21976062440361469, 21964121407981412, 7164601153560169], [12240303979643029, 34512029534561733, 33429687193810941, 10174381155824677], [10239279841397692, 27931135892630531, 26564816578723456, 7530532356004317], [3446227879382704, 9087791887959862, 8662187093620412, 2339321612310254]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(155437271, 0), (0, 150866276), (2313764508, 0), (0, 3797442000)], [(0, 104500000), (0, 637164000), (1530012000, 0), (0, 16038000000)], [(244499750, 0)], [(0, 9750000)]] P y = (275000000 : ℝ) * (-39*P^3/1100 + 88909*P^2/100000 - 1458*P*y^3/25 + 34773*P*y^2/6250 - 14481*P*y/6250 - 19*P/50 - 172611*y^3/12500 + 52585557*y^2/6250000 - 3428779*y/6250000 + 14130661/25000000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_t3_lo_R2_comb {P y : ℝ}
    (hAlo : (849 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (1 : ℝ))
    (hBlo : (1/11 - P/11 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (-39*P^3/1100 + 88909*P^2/100000 - 1458*P*y^3/25 + 34773*P*y^2/6250 - 14481*P*y/6250 - 19*P/50 - 172611*y^3/12500 + 52585557*y^2/6250000 - 3428779*y/6250000 + 14130661/25000000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(155437271, 0), (0, 150866276), (2313764508, 0), (0, 3797442000)], [(0, 104500000), (0, 637164000), (1530012000, 0), (0, 16038000000)], [(244499750, 0)], [(0, 9750000)]] P y := by
    by_cases hdeg : P = (1 : ℝ)
    · subst hdeg
      have hy_eq : y = (0 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (1 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(155437271, 0), (0, 150866276), (2313764508, 0), (0, 3797442000)], [(0, 104500000), (0, 637164000), (1530012000, 0), (0, 16038000000)], [(244499750, 0)], [(0, 9750000)]]
        (0, 849) (1000, 0) (1000, 0) (0, 1000) (0, 1) (1, 0) (11, 0) (11, 0) (0, 11) (0, 11)
        (10, 0) (0, 10) 3 31453078860500 1 1000 275000000
        [[13784911517530816, 36351167551839448, 34648748374481648, 9357286449241016], [58207785801333016, 158194695802401258, 149335580451205368, 46244467956076126], [92325694140437329, 259018766276381067, 245442547539395547, 78749475403451809], [65169868130532000, 188965012949416000, 182420421507236000, 58625276688352000], [17267427270500000, 51802281811500000, 51802281811500000, 17267427270500000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(155437271, 0), (0, 150866276), (2313764508, 0), (0, 3797442000)], [(0, 104500000), (0, 637164000), (1530012000, 0), (0, 16038000000)], [(244499750, 0)], [(0, 9750000)]] P y = (275000000 : ℝ) * (-39*P^3/1100 + 88909*P^2/100000 - 1458*P*y^3/25 + 34773*P*y^2/6250 - 14481*P*y/6250 - 19*P/50 - 172611*y^3/12500 + 52585557*y^2/6250000 - 3428779*y/6250000 + 14130661/25000000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km4_2_lo_comb {P y : ℝ}
    (hAlo : (5 / 9 : ℝ) ≤ P) (hAhi : P ≤ (79 / 100 : ℝ))
    (hBlo : (1/4 - P/4 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (588*P^3*y/25 - 98*P^3/25 + 219*P^2*y^2/5 - 671197*P^2*y/6250 + 52131*P^2/3125 + 30*P*y^3 - 232097*P*y^2/2500 + 534141*P*y/5000 - 73949*P/5000 - 2289*y^3/50 + 123467*y^2/1250 - 22084799*y/625000 + 2509527/625000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(2509527, 0), (0, 22084799), (61733500, 0), (0, 28612500)], [(0, 9243625), (66767625, 0), (0, 58024250), (18750000, 0)], [(10426200, 0), (0, 67119700), (27375000, 0)], [(0, 2450000), (14700000, 0)]] P y := by
    by_cases hdeg : P = (5 / 9 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (5 / 9 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(2509527, 0), (0, 22084799), (61733500, 0), (0, 28612500)], [(0, 9243625), (66767625, 0), (0, 58024250), (18750000, 0)], [(10426200, 0), (0, 67119700), (27375000, 0)], [(0, 2450000), (14700000, 0)]]
        (0, 500) (900, 0) (711, 0) (0, 900) (0, 9) (9, 0) (36, 0) (4, 0) (0, 0) (0, 36)
        (0, 5) (9, 0) 3 2774332939178880 1 1000 625000
        [[365070890880000, 1095212672640000, 1095212672640000, 365070890880000], [1217152916323200, 4026503557766400, 4401548366563200, 1592197725120000], [1757047931947800, 6096625357717800, 7075402205565200, 2735824779795200], [1453988758602951, 4755817184732262, 5447566602156336, 2140610263942400], [539478946989936, 1566637815265632, 1662960274096896, 631912318387200]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(2509527, 0), (0, 22084799), (61733500, 0), (0, 28612500)], [(0, 9243625), (66767625, 0), (0, 58024250), (18750000, 0)], [(10426200, 0), (0, 67119700), (27375000, 0)], [(0, 2450000), (14700000, 0)]] P y = (625000 : ℝ) * (588*P^3*y/25 - 98*P^3/25 + 219*P^2*y^2/5 - 671197*P^2*y/6250 + 52131*P^2/3125 + 30*P*y^3 - 232097*P*y^2/2500 + 534141*P*y/5000 - 73949*P/5000 - 2289*y^3/50 + 123467*y^2/1250 - 22084799*y/625000 + 2509527/625000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km4_3_hi_f11 {P y : ℝ}
    (hAlo : (5 / 9 : ℝ) ≤ P) (hAhi : P ≤ (79 / 100 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (2*P^3*y^2 - 2*P^3*y + 4*P^2*y^3 - 3013*P^2*y^2/250 + 2013*P^2*y/250 + 2*P*y^4 + 11862*P*y^3/125 - 46601*P*y^2/750 + 19007*P*y/2250 - 114*P/125 - 763*y^4/250 - 3191*y^3/500 - 7152647*y^2/750000 + 13288001*y/2250000 - 8493/31250 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 611496), (13288001, 0), (0, 21457941), (0, 14359500), (0, 6867000)], [(0, 2052000), (19007000, 0), (0, 139803000), (213516000, 0), (4500000, 0)], [(0, 0), (18117000, 0), (0, 27117000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 611496), (13288001, 0), (0, 21457941), (0, 14359500), (0, 6867000)], [(0, 2052000), (19007000, 0), (0, 139803000), (213516000, 0), (4500000, 0)], [(0, 0), (18117000, 0), (0, 27117000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]]
      (0, 500) (900, 0) (711, 0) (0, 900) (0, 500) (0, 0) (4500, 0) (711, 0) (0, 0) (0, 4500)
      (211, 0) (0, 0) 4 3852098830687500 1 1000 2250000
      [[106663093875000000, 597611743882125000, 1088514677436214750, 815289248013815250, 217714564669126653], [329063336625000000, 1858145286485125000, 3387811081725096750, 2533002896597383530, 674249888121625494], [359545314475000000, 2016052515136237500, 3658598693509859325, 2725040255212956510, 722926976889558654], [134796588975000000, 745257864277800000, 1342662139354921200, 995435700663588480, 263228271831878688]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 611496), (13288001, 0), (0, 21457941), (0, 14359500), (0, 6867000)], [(0, 2052000), (19007000, 0), (0, 139803000), (213516000, 0), (4500000, 0)], [(0, 0), (18117000, 0), (0, 27117000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]] P y = (2250000 : ℝ) * (2*P^3*y^2 - 2*P^3*y + 4*P^2*y^3 - 3013*P^2*y^2/250 + 2013*P^2*y/250 + 2*P*y^4 + 11862*P*y^3/125 - 46601*P*y^2/750 + 19007*P*y/2250 - 114*P/125 - 763*y^4/250 - 3191*y^3/500 - 7152647*y^2/750000 + 13288001*y/2250000 - 8493/31250 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km4_3_hi_comb {P y : ℝ}
    (hAlo : (5 / 9 : ℝ) ≤ P) (hAhi : P ≤ (79 / 100 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (98*P^3*y^2/25 - 98*P^3*y/25 + 73*P^2*y^3/10 - 149887*P^2*y^2/6250 + 52131*P^2*y/3125 + 5*P*y^4 + 765801*P*y^3/5000 - 75539*P*y^2/750 + 526171*P*y/45000 - 912*P/625 - 763*y^4/100 - 22409*y^3/5000 - 339473*y^2/18750 + 10477003*y/1125000 - 33972/78125 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 2445984), (52385015, 0), (0, 101841900), (0, 25210125), (0, 42918750)], [(0, 8208000), (65771375, 0), (0, 566542500), (861526125, 0), (28125000, 0)], [(0, 0), (93835800, 0), (0, 134898300), (41062500, 0)], [(0, 0), (0, 22050000), (22050000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 2445984), (52385015, 0), (0, 101841900), (0, 25210125), (0, 42918750)], [(0, 8208000), (65771375, 0), (0, 566542500), (861526125, 0), (28125000, 0)], [(0, 0), (93835800, 0), (0, 134898300), (41062500, 0)], [(0, 0), (0, 22050000), (22050000, 0)]]
      (0, 500) (900, 0) (711, 0) (0, 900) (0, 500) (0, 0) (4500, 0) (711, 0) (0, 0) (0, 4500)
      (211, 0) (0, 0) 4 6163358129100000 1 1000 5625000
      [[453741551100000000, 2744990525022000000, 5078190166314640000, 3767079040467069600, 980051288918441130], [1526117355300000000, 9101536161197500000, 16712494495929166500, 12331545031967601969, 3194230575828072609], [1878081244444000000, 10778603962127922000, 19492804558699882488, 14283552831212916729, 3691053135449195931], [787293335484000000, 4341611237229792000, 7728041454135475968, 5625862136940514320, 1452072936754944432]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 2445984), (52385015, 0), (0, 101841900), (0, 25210125), (0, 42918750)], [(0, 8208000), (65771375, 0), (0, 566542500), (861526125, 0), (28125000, 0)], [(0, 0), (93835800, 0), (0, 134898300), (41062500, 0)], [(0, 0), (0, 22050000), (22050000, 0)]] P y = (5625000 : ℝ) * (98*P^3*y^2/25 - 98*P^3*y/25 + 73*P^2*y^3/10 - 149887*P^2*y^2/6250 + 52131*P^2*y/3125 + 5*P*y^4 + 765801*P*y^3/5000 - 75539*P*y^2/750 + 526171*P*y/45000 - 912*P/625 - 763*y^4/100 - 22409*y^3/5000 - 339473*y^2/18750 + 10477003*y/1125000 - 33972/78125 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km5_1_hi_f11 {P y : ℝ}
    (hAlo : (21 / 100 : ℝ) ≤ P) (hAhi : P ≤ (4 / 9 : ℝ))
    (hBlo : (1/5 - P/5 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (2*P^3*y^2 - 2*P^3*y + 4*P^2*y^3 - 4388*P^2*y^2/375 + 2888*P^2*y/375 + 2*P*y^4 + 35974*P*y^3/375 - 4618*P*y^2/75 + 9418*P*y/1125 - 304*P/375 - 296*y^4/125 - 3143*y^3/375 - 99969*y^2/12500 + 612181*y/112500 - 2698/9375 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 32376), (612181, 0), (0, 899721), (0, 942900), (0, 266400)], [(0, 91200), (941800, 0), (0, 6927000), (10792200, 0), (225000, 0)], [(0, 0), (866400, 0), (0, 1316400), (450000, 0)], [(0, 0), (0, 225000), (225000, 0)]] P y := by
    by_cases hdeg : P = (21 / 100 : ℝ)
    · subst hdeg
      have hy_eq : y = (79 / 500 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (21 / 100 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 32376), (612181, 0), (0, 899721), (0, 942900), (0, 266400)], [(0, 91200), (941800, 0), (0, 6927000), (10792200, 0), (225000, 0)], [(0, 0), (866400, 0), (0, 1316400), (450000, 0)], [(0, 0), (0, 225000), (225000, 0)]]
        (0, 189) (900, 0) (400, 0) (0, 900) (0, 100) (100, 0) (500, 0) (79, 0) (0, 0) (0, 500)
        (0, 21) (100, 0) 4 3429985840820763750000 1 1000 112500
        [[221682271078842552, 886729084315370208, 1330093626473055312, 886729084315370208, 221682271078842552], [976806008651977632, 3977040539129075856, 6070285565475361776, 4116673548171406512, 1046622513173142960], [1719773869161366000, 7200754154292818448, 11251046991784189941, 7778926997335388538, 2008860290682651045], [1493595201056895000, 6550392594210813000, 10579486101166182852, 7483193830204604622, 1960505122192339770], [624277860667500000, 2971217020583790000, 5037840462618438000, 3663418059966743388, 972508069635085485], [95366249375000000, 531350771292500000, 969261692634395000, 729206763241491000, 195922996031096352]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 32376), (612181, 0), (0, 899721), (0, 942900), (0, 266400)], [(0, 91200), (941800, 0), (0, 6927000), (10792200, 0), (225000, 0)], [(0, 0), (866400, 0), (0, 1316400), (450000, 0)], [(0, 0), (0, 225000), (225000, 0)]] P y = (112500 : ℝ) * (2*P^3*y^2 - 2*P^3*y + 4*P^2*y^3 - 4388*P^2*y^2/375 + 2888*P^2*y/375 + 2*P*y^4 + 35974*P*y^3/375 - 4618*P*y^2/75 + 9418*P*y/1125 - 304*P/375 - 296*y^4/125 - 3143*y^3/375 - 99969*y^2/12500 + 612181*y/112500 - 2698/9375 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km5_1_hi_comb {P y : ℝ}
    (hAlo : (21 / 100 : ℝ) ≤ P) (hAhi : P ≤ (4 / 9 : ℝ))
    (hBlo : (1/5 - P/5 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (41*P^3*y^2/10 - 41*P^3*y/10 + 73*P^2*y^3/10 - 44977*P^2*y^2/1875 + 62579*P^2*y/3750 + 109*P*y^4/20 + 1155551*P*y^3/7500 - 748771*P*y^2/7500 + 10691*P*y/900 - 2432*P/1875 - 4033*y^4/625 - 14956*y^3/1875 - 38151*y^2/2500 + 945151*y/112500 - 21584/46875 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 259008), (4725755, 0), (0, 8583975), (0, 4486800), (0, 3629700)], [(0, 729600), (6681875, 0), (0, 56157825), (86666325, 0), (3065625, 0)], [(0, 0), (9386850, 0), (0, 13493100), (4106250, 0)], [(0, 0), (0, 2306250), (2306250, 0)]] P y := by
    by_cases hdeg : P = (21 / 100 : ℝ)
    · subst hdeg
      have hy_eq : y = (79 / 500 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (21 / 100 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 259008), (4725755, 0), (0, 8583975), (0, 4486800), (0, 3629700)], [(0, 729600), (6681875, 0), (0, 56157825), (86666325, 0), (3065625, 0)], [(0, 0), (9386850, 0), (0, 13493100), (4106250, 0)], [(0, 0), (0, 2306250), (2306250, 0)]]
        (0, 189) (900, 0) (400, 0) (0, 900) (0, 100) (100, 0) (500, 0) (79, 0) (0, 0) (0, 500)
        (0, 21) (100, 0) 4 27439886726566110000000 1 1000 562500
        [[9680419177547620113, 38721676710190480452, 58082515065285720678, 38721676710190480452, 9680419177547620113], [41275664902173218508, 167854641221469281094, 255909934251368532234, 173358604447022095218, 44027646514949625570], [71426027812339944000, 299216179189631273292, 466955741138063805234, 321967055956593566592, 82801466195821090650], [61689396014973000000, 273071882048773032000, 441777678359179648428, 311178506306996483838, 80783313981616867410], [25639598388900000000, 126189722175966000000, 216022871146270632000, 156344413858652076012, 40870719547830864585], [3783972695000000000, 23208101933900000000, 43377801567893000000, 32496035771417544000, 8541644424633082368]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 259008), (4725755, 0), (0, 8583975), (0, 4486800), (0, 3629700)], [(0, 729600), (6681875, 0), (0, 56157825), (86666325, 0), (3065625, 0)], [(0, 0), (9386850, 0), (0, 13493100), (4106250, 0)], [(0, 0), (0, 2306250), (2306250, 0)]] P y = (562500 : ℝ) * (41*P^3*y^2/10 - 41*P^3*y/10 + 73*P^2*y^3/10 - 44977*P^2*y^2/1875 + 62579*P^2*y/3750 + 109*P*y^4/20 + 1155551*P*y^3/7500 - 748771*P*y^2/7500 + 10691*P*y/900 - 2432*P/1875 - 4033*y^4/625 - 14956*y^3/1875 - 38151*y^2/2500 + 945151*y/112500 - 21584/46875 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km5_2_lo_f11 {P y : ℝ}
    (hAlo : (4 / 9 : ℝ) ≤ P) (hAhi : P ≤ (79 / 125 : ℝ))
    (hBlo : (1/5 - P/5 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (12*P^3*y - 2*P^3 + 24*P^2*y^2 - 6276*P^2*y/125 + 2888*P^2/375 + 12*P*y^3 - 7802*P*y^2/125 + 19484*P*y/375 - 842*P/125 - 1776*y^3/125 + 5032*y^2/125 - 5683*y/375 + 71341/37500 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(71341, 0), (0, 568300), (1509600, 0), (0, 532800)], [(0, 252600), (1948400, 0), (0, 2340600), (450000, 0)], [(288800, 0), (0, 1882800), (900000, 0)], [(0, 75000), (450000, 0)]] P y := by
    by_cases hdeg : P = (4 / 9 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (4 / 9 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(71341, 0), (0, 568300), (1509600, 0), (0, 532800)], [(0, 252600), (1948400, 0), (0, 2340600), (450000, 0)], [(288800, 0), (0, 1882800), (900000, 0)], [(0, 75000), (450000, 0)]]
        (0, 500) (1125, 0) (711, 0) (0, 1125) (0, 9) (9, 0) (45, 0) (5, 0) (0, 0) (0, 45)
        (0, 4) (9, 0) 3 112887896288203125 4 1000 37500
        [[187530302734375, 562590908203125, 562590908203125, 187530302734375], [702271026562500, 2158474451562500, 2210135823437500, 753932398437500], [999496650161250, 3153604957848750, 3319461992093750, 1165353684406250], [655321269635604, 2110566459340260, 2272178195411100, 816682901687500], [169550498148687, 550307931966405, 598675422998925, 217731312984375]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(71341, 0), (0, 568300), (1509600, 0), (0, 532800)], [(0, 252600), (1948400, 0), (0, 2340600), (450000, 0)], [(288800, 0), (0, 1882800), (900000, 0)], [(0, 75000), (450000, 0)]] P y = (37500 : ℝ) * (12*P^3*y - 2*P^3 + 24*P^2*y^2 - 6276*P^2*y/125 + 2888*P^2/375 + 12*P*y^3 - 7802*P*y^2/125 + 19484*P*y/375 - 842*P/125 - 1776*y^3/125 + 5032*y^2/125 - 5683*y/375 + 71341/37500 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km5_2_lo_comb {P y : ℝ}
    (hAlo : (4 / 9 : ℝ) ≤ P) (hAhi : P ≤ (79 / 125 : ℝ))
    (hBlo : (1/5 - P/5 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (123*P^3*y/5 - 41*P^3/10 + 219*P^2*y^2/5 - 134283*P^2*y/1250 + 62579*P^2/3750 + 327*P*y^3/10 - 212773*P*y^2/2500 + 167608*P*y/1875 - 30733*P/2500 - 24198*y^3/625 + 52307*y^2/625 - 2361157*y/93750 + 513497/187500 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(513497, 0), (0, 4722314), (15692100, 0), (0, 7259400)], [(0, 2304975), (16760800, 0), (0, 15957975), (6131250, 0)], [(3128950, 0), (0, 20142450), (8212500, 0)], [(0, 768750), (4612500, 0)]] P y := by
    by_cases hdeg : P = (4 / 9 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (4 / 9 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(513497, 0), (0, 4722314), (15692100, 0), (0, 7259400)], [(0, 2304975), (16760800, 0), (0, 15957975), (6131250, 0)], [(3128950, 0), (0, 20142450), (8212500, 0)], [(0, 768750), (4612500, 0)]]
        (0, 500) (1125, 0) (711, 0) (0, 1125) (0, 9) (9, 0) (45, 0) (5, 0) (0, 0) (0, 45)
        (0, 4) (9, 0) 3 112887896288203125 4 1000 187500
        [[930161943359375, 2790485830078125, 2790485830078125, 930161943359375], [3313605919500000, 10612015128062500, 11283212497625000, 3984803289062500], [4870962315483750, 16266725779008750, 18095073130056250, 6699309666531250], [3704837307160122, 12219480963256410, 13658836614479400, 5140785291125000], [1205989173092241, 3747565512167355, 4040236772553825, 1496116970296875]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(513497, 0), (0, 4722314), (15692100, 0), (0, 7259400)], [(0, 2304975), (16760800, 0), (0, 15957975), (6131250, 0)], [(3128950, 0), (0, 20142450), (8212500, 0)], [(0, 768750), (4612500, 0)]] P y = (187500 : ℝ) * (123*P^3*y/5 - 41*P^3/10 + 219*P^2*y^2/5 - 134283*P^2*y/1250 + 62579*P^2/3750 + 327*P*y^3/10 - 212773*P*y^2/2500 + 167608*P*y/1875 - 30733*P/2500 - 24198*y^3/625 + 52307*y^2/625 - 2361157*y/93750 + 513497/187500 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km5_3_hi_f11 {P y : ℝ}
    (hAlo : (4 / 9 : ℝ) ≤ P) (hAhi : P ≤ (79 / 125 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (2*P^3*y^2 - 2*P^3*y + 4*P^2*y^3 - 4388*P^2*y^2/375 + 2888*P^2*y/375 + 2*P*y^4 + 35974*P*y^3/375 - 4618*P*y^2/75 + 9418*P*y/1125 - 304*P/375 - 296*y^4/125 - 3143*y^3/375 - 99969*y^2/12500 + 612181*y/112500 - 2698/9375 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 32376), (612181, 0), (0, 899721), (0, 942900), (0, 266400)], [(0, 91200), (941800, 0), (0, 6927000), (10792200, 0), (225000, 0)], [(0, 0), (866400, 0), (0, 1316400), (450000, 0)], [(0, 0), (0, 225000), (225000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 32376), (612181, 0), (0, 899721), (0, 942900), (0, 266400)], [(0, 91200), (941800, 0), (0, 6927000), (10792200, 0), (225000, 0)], [(0, 0), (866400, 0), (0, 1316400), (450000, 0)], [(0, 0), (0, 225000), (225000, 0)]]
      (0, 500) (1125, 0) (711, 0) (0, 1125) (0, 500) (0, 0) (4500, 0) (711, 0) (0, 0) (0, 4500)
      (211, 0) (0, 0) 4 19260494153437500 1 1000 112500
      [[23841562343750000, 132837692823125000, 242315423158598750, 182301690810372750, 48980749007774088], [72012519031250000, 404514659923375000, 738459250477640250, 554325267855839454, 148363629127401519], [76178854135250000, 426438238168527000, 775529818566245658, 579812005314243882, 154537459865554590], [27707291655750000, 153447849211581000, 277256052064348974, 206266392305154810, 54749666900463975]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 32376), (612181, 0), (0, 899721), (0, 942900), (0, 266400)], [(0, 91200), (941800, 0), (0, 6927000), (10792200, 0), (225000, 0)], [(0, 0), (866400, 0), (0, 1316400), (450000, 0)], [(0, 0), (0, 225000), (225000, 0)]] P y = (112500 : ℝ) * (2*P^3*y^2 - 2*P^3*y + 4*P^2*y^3 - 4388*P^2*y^2/375 + 2888*P^2*y/375 + 2*P*y^4 + 35974*P*y^3/375 - 4618*P*y^2/75 + 9418*P*y/1125 - 304*P/375 - 296*y^4/125 - 3143*y^3/375 - 99969*y^2/12500 + 612181*y/112500 - 2698/9375 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km5_3_hi_comb {P y : ℝ}
    (hAlo : (4 / 9 : ℝ) ≤ P) (hAhi : P ≤ (79 / 125 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (41*P^3*y^2/10 - 41*P^3*y/10 + 73*P^2*y^3/10 - 44977*P^2*y^2/1875 + 62579*P^2*y/3750 + 109*P*y^4/20 + 1155551*P*y^3/7500 - 748771*P*y^2/7500 + 10691*P*y/900 - 2432*P/1875 - 4033*y^4/625 - 14956*y^3/1875 - 38151*y^2/2500 + 945151*y/112500 - 21584/46875 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 259008), (4725755, 0), (0, 8583975), (0, 4486800), (0, 3629700)], [(0, 729600), (6681875, 0), (0, 56157825), (86666325, 0), (3065625, 0)], [(0, 0), (9386850, 0), (0, 13493100), (4106250, 0)], [(0, 0), (0, 2306250), (2306250, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 259008), (4725755, 0), (0, 8583975), (0, 4486800), (0, 3629700)], [(0, 729600), (6681875, 0), (0, 56157825), (86666325, 0), (3065625, 0)], [(0, 0), (9386850, 0), (0, 13493100), (4106250, 0)], [(0, 0), (0, 2306250), (2306250, 0)]]
      (0, 500) (1125, 0) (711, 0) (0, 1125) (0, 500) (0, 0) (4500, 0) (711, 0) (0, 0) (0, 4500)
      (211, 0) (0, 0) 4 154083953227500000 1 1000 562500
      [[945993173750000000, 5802025483475000000, 10844450391973250000, 8124008942854386000, 2135411106158270592], [3108474769250000000, 18802493415949000000, 34853079350251950000, 25933288213673243892, 6773733833541721227], [3712662391778000000, 21645923677471464000, 39500213554170957456, 29143335512759550480, 7575935154468507918], [1525531121334000000, 8537755152748392000, 15316929582898132368, 11209249292923658412, 2904409573757076195]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 259008), (4725755, 0), (0, 8583975), (0, 4486800), (0, 3629700)], [(0, 729600), (6681875, 0), (0, 56157825), (86666325, 0), (3065625, 0)], [(0, 0), (9386850, 0), (0, 13493100), (4106250, 0)], [(0, 0), (0, 2306250), (2306250, 0)]] P y = (562500 : ℝ) * (41*P^3*y^2/10 - 41*P^3*y/10 + 73*P^2*y^3/10 - 44977*P^2*y^2/1875 + 62579*P^2*y/3750 + 109*P*y^4/20 + 1155551*P*y^3/7500 - 748771*P*y^2/7500 + 10691*P*y/900 - 2432*P/1875 - 4033*y^4/625 - 14956*y^3/1875 - 38151*y^2/2500 + 945151*y/112500 - 21584/46875 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km6_1_hi_f11 {P y : ℝ}
    (hAlo : (79 / 500 : ℝ) ≤ P) (hAhi : P ≤ (1 / 3 : ℝ))
    (hBlo : (1/6 - P/6 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (12*P^3*y^2/5 - 12*P^3*y/5 + 24*P^2*y^3/5 - 8513*P^2*y^2/625 + 5513*P^2*y/625 + 12*P*y^4/5 + 59224*P*y^3/625 - 103439*P*y^2/1875 + 32501*P*y/5625 - 76*P/125 - 1263*y^4/625 - 11647*y^3/1250 - 2992963*y^2/375000 + 6225829*y/1125000 - 4997/15625 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 359784), (6225829, 0), (0, 8978889), (0, 10482300), (0, 2273400)], [(0, 684000), (6500200, 0), (0, 62063400), (106603200, 0), (2700000, 0)], [(0, 0), (9923400, 0), (0, 15323400), (5400000, 0)], [(0, 0), (0, 2700000), (2700000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 359784), (6225829, 0), (0, 8978889), (0, 10482300), (0, 2273400)], [(0, 684000), (6500200, 0), (0, 62063400), (106603200, 0), (2700000, 0)], [(0, 0), (9923400, 0), (0, 15323400), (5400000, 0)], [(0, 0), (0, 2700000), (2700000, 0)]]
      (0, 237) (1500, 0) (500, 0) (0, 1500) (0, 250) (250, 0) (1500, 0) (237, 0) (0, 0) (0, 1500)
      (0, 13) (250, 0) 4 4586445900044235000000 1 1000 1125000
      [[809480754231805350, 3397405311215430480, 5316400685425354056, 3678618174099797088, 950141389911754176], [3544990146111211425, 15271518254663855880, 24382643523827858604, 17132177281126926960, 4476054416562491616], [6193350114227122500, 27619563666476447820, 45170361335710691712, 32263117389980288928, 8518936714213758336], [5370235863257655000, 25109404737483015000, 42284045684699540712, 30739786940515126752, 8194840480211410800], [2291210618805000000, 11458475704573140000, 20007714797961822000, 14826900253732035696, 3986381534472742176], [378846935000000000, 2094597187170000000, 3827832908801580000, 2896671596170068000, 784564741824352272]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 359784), (6225829, 0), (0, 8978889), (0, 10482300), (0, 2273400)], [(0, 684000), (6500200, 0), (0, 62063400), (106603200, 0), (2700000, 0)], [(0, 0), (9923400, 0), (0, 15323400), (5400000, 0)], [(0, 0), (0, 2700000), (2700000, 0)]] P y = (1125000 : ℝ) * (12*P^3*y^2/5 - 12*P^3*y/5 + 24*P^2*y^3/5 - 8513*P^2*y^2/625 + 5513*P^2*y/625 + 12*P*y^4/5 + 59224*P*y^3/625 - 103439*P*y^2/1875 + 32501*P*y/5625 - 76*P/125 - 1263*y^4/625 - 11647*y^3/1250 - 2992963*y^2/375000 + 6225829*y/1125000 - 4997/15625 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km6_1_hi_comb {P y : ℝ}
    (hAlo : (79 / 500 : ℝ) ≤ P) (hAhi : P ≤ (1 / 3 : ℝ))
    (hBlo : (1/6 - P/6 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (132*P^3*y^2/25 - 132*P^3*y/25 + 219*P^2*y^3/25 - 89893*P^2*y^2/3125 + 62518*P^2*y/3125 + 177*P*y^4/25 + 1874801*P*y^3/12500 - 829024*P*y^2/9375 + 876979*P*y/112500 - 608*P/625 - 74517*y^4/12500 - 58607*y^3/6250 - 284243*y^2/18750 + 4748177*y/562500 - 39976/78125 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 1439136), (23740885, 0), (0, 42636450), (0, 26373150), (0, 16766325)], [(0, 2736000), (21924475, 0), (0, 248707200), (421830225, 0), (19912500, 0)], [(0, 0), (56266200, 0), (0, 80903700), (24637500, 0)], [(0, 0), (0, 14850000), (14850000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 1439136), (23740885, 0), (0, 42636450), (0, 26373150), (0, 16766325)], [(0, 2736000), (21924475, 0), (0, 248707200), (421830225, 0), (19912500, 0)], [(0, 0), (56266200, 0), (0, 80903700), (24637500, 0)], [(0, 0), (0, 14850000), (14850000, 0)]]
      (0, 237) (1500, 0) (500, 0) (0, 1500) (0, 250) (250, 0) (1500, 0) (237, 0) (0, 0) (0, 1500)
      (0, 13) (250, 0) 4 36691567200353880000000 1 1000 2812500
      [[17146077357100188870, 72329651612569968660, 113490995072342113224, 78582690206110682352, 20275230700205823744], [71842468033178113185, 313221135184629705270, 503275056795506571156, 354322515697100628840, 92425686544981599264], [121021952309790885000, 552569797332244094220, 914115451939841705868, 654926474520507339792, 172356926957114155344], [101988781612371000000, 497521255119991650000, 853300862196948024048, 622730955897192985128, 164958457867923031920], [42495123886200000000, 228561554966748000000, 409995384810881868000, 305105752690605823824, 81172727543400876144], [6833420140000000000, 42722048722800000000, 81027905952780000000, 61561445822930232000, 16420740787816224048]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 1439136), (23740885, 0), (0, 42636450), (0, 26373150), (0, 16766325)], [(0, 2736000), (21924475, 0), (0, 248707200), (421830225, 0), (19912500, 0)], [(0, 0), (56266200, 0), (0, 80903700), (24637500, 0)], [(0, 0), (0, 14850000), (14850000, 0)]] P y = (2812500 : ℝ) * (132*P^3*y^2/25 - 132*P^3*y/25 + 219*P^2*y^3/25 - 89893*P^2*y^2/3125 + 62518*P^2*y/3125 + 177*P*y^4/25 + 1874801*P*y^3/12500 - 829024*P*y^2/9375 + 876979*P*y/112500 - 608*P/625 - 74517*y^4/12500 - 58607*y^3/6250 - 284243*y^2/18750 + 4748177*y/562500 - 39976/78125 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km6_2_lo_f11 {P y : ℝ}
    (hAlo : (1 / 3 : ℝ) ≤ P) (hAhi : P ≤ (237 / 500 : ℝ))
    (hBlo : (1/6 - P/6 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (72*P^3*y/5 - 12*P^3/5 + 144*P^2*y^2/5 - 36078*P^2*y/625 + 5513*P^2/625 + 72*P*y^3/5 - 42156*P*y^2/625 + 30997*P*y/625 - 4026*P/625 - 7578*y^3/625 + 22734*y^2/625 - 7604*y/625 + 192323/125000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(192323, 0), (0, 1520800), (4546800, 0), (0, 1515600)], [(0, 805200), (6199400, 0), (0, 8431200), (1800000, 0)], [(1102600, 0), (0, 7215600), (3600000, 0)], [(0, 300000), (1800000, 0)]] P y := by
    by_cases hdeg : P = (1 / 3 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (1 / 3 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(192323, 0), (0, 1520800), (4546800, 0), (0, 1515600)], [(0, 805200), (6199400, 0), (0, 8431200), (1800000, 0)], [(1102600, 0), (0, 7215600), (3600000, 0)], [(0, 300000), (1800000, 0)]]
        (0, 500) (1500, 0) (711, 0) (0, 1500) (0, 3) (3, 0) (18, 0) (2, 0) (0, 0) (0, 18)
        (0, 1) (3, 0) 3 1204137560407500 1 1000 125000
        [[23858285000000, 71574855000000, 71574855000000, 23858285000000], [90046837500000, 273721710000000, 277302907500000, 93628035000000], [129117793275000, 398307334050000, 409872739689000, 140683198914000], [84411948108825, 263588101911180, 274929663441708, 95746342070000], [21433154347800, 67308695694720, 70713619952832, 24832893156000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(192323, 0), (0, 1520800), (4546800, 0), (0, 1515600)], [(0, 805200), (6199400, 0), (0, 8431200), (1800000, 0)], [(1102600, 0), (0, 7215600), (3600000, 0)], [(0, 300000), (1800000, 0)]] P y = (125000 : ℝ) * (72*P^3*y/5 - 12*P^3/5 + 144*P^2*y^2/5 - 36078*P^2*y/625 + 5513*P^2/625 + 72*P*y^3/5 - 42156*P*y^2/625 + 30997*P*y/625 - 4026*P/625 - 7578*y^3/625 + 22734*y^2/625 - 7604*y/625 + 192323/125000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km6_2_lo_comb {P y : ℝ}
    (hAlo : (1 / 3 : ℝ) ≤ P) (hAhi : P ≤ (237 / 500 : ℝ))
    (hBlo : (1/6 - P/6 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (792*P^3*y/25 - 132*P^3/25 + 1314*P^2*y^2/25 - 402483*P^2*y/3125 + 62518*P^2/3125 + 1062*P*y^3/25 - 634347*P*y^2/6250 + 1080473*P*y/12500 - 146949*P/12500 - 223551*y^3/6250 + 971811*y^2/12500 - 6184171*y/312500 + 640133/312500 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(640133, 0), (0, 6184171), (24295275, 0), (0, 11177550)], [(0, 3673725), (27011825, 0), (0, 31717350), (13275000, 0)], [(6251800, 0), (0, 40248300), (16425000, 0)], [(0, 1650000), (9900000, 0)]] P y := by
    by_cases hdeg : P = (1 / 3 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (1 / 3 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(640133, 0), (0, 6184171), (24295275, 0), (0, 11177550)], [(0, 3673725), (27011825, 0), (0, 31717350), (13275000, 0)], [(6251800, 0), (0, 40248300), (16425000, 0)], [(0, 1650000), (9900000, 0)]]
        (0, 500) (1500, 0) (711, 0) (0, 1500) (0, 3) (3, 0) (18, 0) (2, 0) (0, 0) (0, 18)
        (0, 1) (3, 0) 3 9633100483260000 1 1000 312500
        [[430695790000000, 1292087370000000, 1292087370000000, 430695790000000], [1567386690240000, 4920854430480000, 5139548790240000, 1786081050000000], [2301582700057500, 7479475284892500, 8089722147051000, 2911829562216000], [1670823103427865, 5456660976206190, 5967019900450152, 2180759141080000], [503542849683960, 1600541565719760, 1721619496444608, 624314838864000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(640133, 0), (0, 6184171), (24295275, 0), (0, 11177550)], [(0, 3673725), (27011825, 0), (0, 31717350), (13275000, 0)], [(6251800, 0), (0, 40248300), (16425000, 0)], [(0, 1650000), (9900000, 0)]] P y = (312500 : ℝ) * (792*P^3*y/25 - 132*P^3/25 + 1314*P^2*y^2/25 - 402483*P^2*y/3125 + 62518*P^2/3125 + 1062*P*y^3/25 - 634347*P*y^2/6250 + 1080473*P*y/12500 - 146949*P/12500 - 223551*y^3/6250 + 971811*y^2/12500 - 6184171*y/312500 + 640133/312500 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km6_3_hi_f11 {P y : ℝ}
    (hAlo : (1 / 3 : ℝ) ≤ P) (hAhi : P ≤ (237 / 500 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (12*P^3*y^2/5 - 12*P^3*y/5 + 24*P^2*y^3/5 - 8513*P^2*y^2/625 + 5513*P^2*y/625 + 12*P*y^4/5 + 59224*P*y^3/625 - 103439*P*y^2/1875 + 32501*P*y/5625 - 76*P/125 - 1263*y^4/625 - 11647*y^3/1250 - 2992963*y^2/375000 + 6225829*y/1125000 - 4997/15625 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 359784), (6225829, 0), (0, 8978889), (0, 10482300), (0, 2273400)], [(0, 684000), (6500200, 0), (0, 62063400), (106603200, 0), (2700000, 0)], [(0, 0), (9923400, 0), (0, 15323400), (5400000, 0)], [(0, 0), (0, 2700000), (2700000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 359784), (6225829, 0), (0, 8978889), (0, 10482300), (0, 2273400)], [(0, 684000), (6500200, 0), (0, 62063400), (106603200, 0), (2700000, 0)], [(0, 0), (9923400, 0), (0, 15323400), (5400000, 0)], [(0, 0), (0, 2700000), (2700000, 0)]]
      (0, 500) (1500, 0) (711, 0) (0, 1500) (0, 500) (0, 0) (4500, 0) (711, 0) (0, 0) (0, 4500)
      (211, 0) (0, 0) 4 2140054905937500 1 1000 1125000
      [[23677933437500000, 130912324198125000, 239239556800098750, 181041974760629250, 49035296364022017], [69228695312500000, 386193038059125000, 706490720326626750, 533449431821148102, 143918935396947954], [70372394226500000, 392420437853119500, 715776683398902153, 538284487683777066, 144552147294498066], [24652541593500000, 136400924197728000, 247327429082018112, 185020885393720632, 49440744785999088]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 359784), (6225829, 0), (0, 8978889), (0, 10482300), (0, 2273400)], [(0, 684000), (6500200, 0), (0, 62063400), (106603200, 0), (2700000, 0)], [(0, 0), (9923400, 0), (0, 15323400), (5400000, 0)], [(0, 0), (0, 2700000), (2700000, 0)]] P y = (1125000 : ℝ) * (12*P^3*y^2/5 - 12*P^3*y/5 + 24*P^2*y^3/5 - 8513*P^2*y^2/625 + 5513*P^2*y/625 + 12*P*y^4/5 + 59224*P*y^3/625 - 103439*P*y^2/1875 + 32501*P*y/5625 - 76*P/125 - 1263*y^4/625 - 11647*y^3/1250 - 2992963*y^2/375000 + 6225829*y/1125000 - 4997/15625 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km6_3_hi_comb {P y : ℝ}
    (hAlo : (1 / 3 : ℝ) ≤ P) (hAhi : P ≤ (237 / 500 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (132*P^3*y^2/25 - 132*P^3*y/25 + 219*P^2*y^3/25 - 89893*P^2*y^2/3125 + 62518*P^2*y/3125 + 177*P*y^4/25 + 1874801*P*y^3/12500 - 829024*P*y^2/9375 + 876979*P*y/112500 - 608*P/625 - 74517*y^4/12500 - 58607*y^3/6250 - 284243*y^2/18750 + 4748177*y/562500 - 39976/78125 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 1439136), (23740885, 0), (0, 42636450), (0, 26373150), (0, 16766325)], [(0, 2736000), (21924475, 0), (0, 248707200), (421830225, 0), (19912500, 0)], [(0, 0), (56266200, 0), (0, 80903700), (24637500, 0)], [(0, 0), (0, 14850000), (14850000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 1439136), (23740885, 0), (0, 42636450), (0, 26373150), (0, 16766325)], [(0, 2736000), (21924475, 0), (0, 248707200), (421830225, 0), (19912500, 0)], [(0, 0), (56266200, 0), (0, 80903700), (24637500, 0)], [(0, 0), (0, 14850000), (14850000, 0)]]
      (0, 500) (1500, 0) (711, 0) (0, 1500) (0, 500) (0, 0) (4500, 0) (711, 0) (0, 0) (0, 4500)
      (211, 0) (0, 0) 4 17120439247500000 1 1000 2812500
      [[427088758750000000, 2670128045175000000, 5064244122048750000, 3847590363933139500, 1026296299238514003], [1344564166250000000, 8319738781201500000, 15656388662879059500, 11807027521017473223, 3125570461282208241], [1545623208466000000, 9226891799419758000, 17082287237260712232, 12753509588529189579, 3352272605819450874], [620707807614000000, 3544773872440032000, 6437426701654736928, 4756402041345202248, 1242976850850542832]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 1439136), (23740885, 0), (0, 42636450), (0, 26373150), (0, 16766325)], [(0, 2736000), (21924475, 0), (0, 248707200), (421830225, 0), (19912500, 0)], [(0, 0), (56266200, 0), (0, 80903700), (24637500, 0)], [(0, 0), (0, 14850000), (14850000, 0)]] P y = (2812500 : ℝ) * (132*P^3*y^2/25 - 132*P^3*y/25 + 219*P^2*y^3/25 - 89893*P^2*y^2/3125 + 62518*P^2*y/3125 + 177*P*y^4/25 + 1874801*P*y^3/12500 - 829024*P*y^2/9375 + 876979*P*y/112500 - 608*P/625 - 74517*y^4/12500 - 58607*y^3/6250 - 284243*y^2/18750 + 4748177*y/562500 - 39976/78125 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km7_1_hi_f11 {P y : ℝ}
    (hAlo : (79 / 500 : ℝ) ≤ P) (hAhi : P ≤ (2 / 9 : ℝ))
    (hBlo : (1/7 - P/7 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (4*P^3*y^2 - 4*P^3*y + 8*P^2*y^3 - 22*P^2*y^2 + 14*P^2*y + 4*P*y^4 + 88*P*y^3 - 92*P*y^2/3 - 40*P*y/9 - 2*y^4 - 1133*y^3/125 - 2061521*y^2/187500 + 3843143*y/562500 - 6498/15625 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 233928), (3843143, 0), (0, 6184563), (0, 5098500), (0, 1125000)], [(0, 0), (0, 2500000), (0, 17250000), (49500000, 0), (2250000, 0)], [(0, 0), (7875000, 0), (0, 12375000), (4500000, 0)], [(0, 0), (0, 2250000), (2250000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 233928), (3843143, 0), (0, 6184563), (0, 5098500), (0, 1125000)], [(0, 0), (0, 2500000), (0, 17250000), (49500000, 0), (2250000, 0)], [(0, 0), (7875000, 0), (0, 12375000), (4500000, 0)], [(0, 0), (0, 2250000), (2250000, 0)]]
      (0, 711) (4500, 0) (1000, 0) (0, 4500) (0, 500) (500, 0) (3500, 0) (553, 0) (0, 0) (0, 3500)
      (53, 0) (500, 0) 4 3969734161251372436125000 1 1000 562500
      [[146435741997355851336, 699950584439199180864, 1198119543262486111008, 882390638297423289888, 237782871955167437304], [674515121332224726000, 3293801185729640995080, 5706851022951134426496, 4232206426354301013192, 1144623732900632322912], [1241206530431272965000, 6206533536462997311000, 10891648961894344618737, 8133617136348315531234, 2207254367777927350113], [1140413417436861256500, 5854873453013924293500, 10413378917733226380750, 7830658836029340272430, 2131693297805965566456], [523085485561364250000, 2765603830506768909000, 4988633958878459274000, 3777346141627642920000, 1031204064104841187701], [95799291796687500000, 523413482008887750000, 958172622134630318500, 730488653889740455500, 199924273131338085750]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 233928), (3843143, 0), (0, 6184563), (0, 5098500), (0, 1125000)], [(0, 0), (0, 2500000), (0, 17250000), (49500000, 0), (2250000, 0)], [(0, 0), (7875000, 0), (0, 12375000), (4500000, 0)], [(0, 0), (0, 2250000), (2250000, 0)]] P y = (562500 : ℝ) * (4*P^3*y^2 - 4*P^3*y + 8*P^2*y^3 - 22*P^2*y^2 + 14*P^2*y + 4*P*y^4 + 88*P*y^3 - 92*P*y^2/3 - 40*P*y/9 - 2*y^4 - 1133*y^3/125 - 2061521*y^2/187500 + 3843143*y/562500 - 6498/15625 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km7_1_hi_comb {P y : ℝ}
    (hAlo : (79 / 500 : ℝ) ≤ P) (hAhi : P ≤ (2 / 9 : ℝ))
    (hBlo : (1/7 - P/7 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (10*P^3*y^2 - 10*P^3*y + 73*P^2*y^3/5 - 239*P^2*y^2/5 + 166*P^2*y/5 + 127*P*y^4/10 + 659*P*y^3/5 - 1337*P*y^2/30 - 401*P*y/45 - 127*y^4/20 - 799*y^3/100 - 191683*y^2/9375 + 2931679*y/281250 - 51984/78125 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 1871424), (29316790, 0), (0, 57504900), (0, 22471875), (0, 17859375)], [(0, 0), (0, 25062500), (0, 125343750), (370687500, 0), (35718750, 0)], [(0, 0), (93375000, 0), (0, 134437500), (41062500, 0)], [(0, 0), (0, 28125000), (28125000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 1871424), (29316790, 0), (0, 57504900), (0, 22471875), (0, 17859375)], [(0, 0), (0, 25062500), (0, 125343750), (370687500, 0), (35718750, 0)], [(0, 0), (93375000, 0), (0, 134437500), (41062500, 0)], [(0, 0), (0, 28125000), (28125000, 0)]]
      (0, 711) (4500, 0) (1000, 0) (0, 4500) (0, 500) (500, 0) (3500, 0) (553, 0) (0, 0) (0, 3500)
      (53, 0) (500, 0) 4 31757873290010979489000000 1 1000 2812500
      [[5346826099960401031005, 27164554352888594674284, 47884153683189135254166, 35688351534287203183068, 9621536782781401541973], [23870513750082357854250, 125730344771867752746606, 225527447115162486446670, 169519330960688278050138, 45849462535017468822096], [42631163693257127625000, 233885489915133674856000, 427250404559192316404904, 323819542219034798114472, 87818280667832504575800], [38092403282772932100000, 218776848251473365525000, 407260695573444724987500, 311139997778917158834402, 84557821853637024269454], [17039161837065690000000, 102996751353306060600000, 195460932250832240475000, 150457671540429156162000, 40950967929939402390027], [3054242671483500000000, 19539620294381670000000, 37807357682976592900000, 29306236554145720575000, 7983500991898815416250]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 1871424), (29316790, 0), (0, 57504900), (0, 22471875), (0, 17859375)], [(0, 0), (0, 25062500), (0, 125343750), (370687500, 0), (35718750, 0)], [(0, 0), (93375000, 0), (0, 134437500), (41062500, 0)], [(0, 0), (0, 28125000), (28125000, 0)]] P y = (2812500 : ℝ) * (10*P^3*y^2 - 10*P^3*y + 73*P^2*y^3/5 - 239*P^2*y^2/5 + 166*P^2*y/5 + 127*P*y^4/10 + 659*P*y^3/5 - 1337*P*y^2/30 - 401*P*y/45 - 127*y^4/20 - 799*y^3/100 - 191683*y^2/9375 + 2931679*y/281250 - 51984/78125 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km7_2_lo_f11 {P y : ℝ}
    (hAlo : (2 / 9 : ℝ) ≤ P) (hAhi : P ≤ (79 / 250 : ℝ))
    (hBlo : (1/7 - P/7 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (24*P^3*y - 4*P^3 + 48*P^2*y^2 - 92*P^2*y + 14*P^2 + 24*P*y^3 - 100*P*y^2 + 60*P*y - 8*P - 12*y^3 + 38*y^2 - 1421*y/125 + 91741/62500 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(91741, 0), (0, 710500), (2375000, 0), (0, 750000)], [(0, 500000), (3750000, 0), (0, 6250000), (1500000, 0)], [(875000, 0), (0, 5750000), (3000000, 0)], [(0, 250000), (1500000, 0)]] P y := by
    by_cases hdeg : P = (2 / 9 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (2 / 9 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(91741, 0), (0, 710500), (2375000, 0), (0, 750000)], [(0, 500000), (3750000, 0), (0, 6250000), (1500000, 0)], [(875000, 0), (0, 5750000), (3000000, 0)], [(0, 250000), (1500000, 0)]]
        (0, 500) (2250, 0) (711, 0) (0, 2250) (0, 9) (9, 0) (63, 0) (7, 0) (0, 0) (0, 63)
        (0, 2) (9, 0) 3 185858632448897625 4 1000 62500
        [[431155067765625, 1293465203296875, 1293465203296875, 431155067765625], [1587178128375000, 4790417027812500, 4819299670500000, 1616060771062500], [2212469089031250, 6726860018156250, 6820500525781250, 2306109596656250], [1395971329626000, 4272308842693500, 4363407089916000, 1487046092021000], [339239876004621, 1041734656920699, 1068352535927439, 365842198661625]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(91741, 0), (0, 710500), (2375000, 0), (0, 750000)], [(0, 500000), (3750000, 0), (0, 6250000), (1500000, 0)], [(875000, 0), (0, 5750000), (3000000, 0)], [(0, 250000), (1500000, 0)]] P y = (62500 : ℝ) * (24*P^3*y - 4*P^3 + 48*P^2*y^2 - 92*P^2*y + 14*P^2 + 24*P*y^3 - 100*P*y^2 + 60*P*y - 8*P - 12*y^3 + 38*y^2 - 1421*y/125 + 91741/62500 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km7_2_lo_comb {P y : ℝ}
    (hAlo : (2 / 9 : ℝ) ≤ P) (hAhi : P ≤ (79 / 250 : ℝ))
    (hBlo : (1/7 - P/7 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (60*P^3*y - 10*P^3 + 438*P^2*y^2/5 - 1069*P^2*y/5 + 166*P^2/5 + 381*P*y^3/5 - 365*P*y^2/2 + 219*P*y/2 - 73*P/5 - 381*y^3/10 + 210311*y^2/2500 - 2891257*y/156250 + 287611/156250 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(575222, 0), (0, 5782514), (26288875, 0), (0, 11906250)], [(0, 4562500), (34218750, 0), (0, 57031250), (23812500, 0)], [(10375000, 0), (0, 66812500), (27375000, 0)], [(0, 3125000), (18750000, 0)]] P y := by
    by_cases hdeg : P = (2 / 9 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (2 / 9 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(575222, 0), (0, 5782514), (26288875, 0), (0, 11906250)], [(0, 4562500), (34218750, 0), (0, 57031250), (23812500, 0)], [(10375000, 0), (0, 66812500), (27375000, 0)], [(0, 3125000), (18750000, 0)]]
        (0, 500) (2250, 0) (711, 0) (0, 2250) (0, 9) (9, 0) (63, 0) (7, 0) (0, 0) (0, 63)
        (0, 2) (9, 0) 3 185858632448897625 2 1000 312500
        [[3443549561156250, 10330648683468750, 10330648683468750, 3443549561156250], [12091740275569500, 37411488811389000, 38547756796069500, 13228008260250000], [16896405286128375, 53778054019055625, 56974279775677250, 20092631042750000], [11489518495309500, 37027068382103625, 39773454600279750, 14235159070212500], [3233365535233170, 10312455446515152, 11006570551942350, 3926986726556250]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(575222, 0), (0, 5782514), (26288875, 0), (0, 11906250)], [(0, 4562500), (34218750, 0), (0, 57031250), (23812500, 0)], [(10375000, 0), (0, 66812500), (27375000, 0)], [(0, 3125000), (18750000, 0)]] P y = (312500 : ℝ) * (60*P^3*y - 10*P^3 + 438*P^2*y^2/5 - 1069*P^2*y/5 + 166*P^2/5 + 381*P*y^3/5 - 365*P*y^2/2 + 219*P*y/2 - 73*P/5 - 381*y^3/10 + 210311*y^2/2500 - 2891257*y/156250 + 287611/156250 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km7_3_hi_f11 {P y : ℝ}
    (hAlo : (2 / 9 : ℝ) ≤ P) (hAhi : P ≤ (79 / 250 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (4*P^3*y^2 - 4*P^3*y + 8*P^2*y^3 - 22*P^2*y^2 + 14*P^2*y + 4*P*y^4 + 88*P*y^3 - 92*P*y^2/3 - 40*P*y/9 - 2*y^4 - 1133*y^3/125 - 2061521*y^2/187500 + 3843143*y/562500 - 6498/15625 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 233928), (3843143, 0), (0, 6184563), (0, 5098500), (0, 1125000)], [(0, 0), (0, 2500000), (0, 17250000), (49500000, 0), (2250000, 0)], [(0, 0), (7875000, 0), (0, 12375000), (4500000, 0)], [(0, 0), (0, 2250000), (2250000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 233928), (3843143, 0), (0, 6184563), (0, 5098500), (0, 1125000)], [(0, 0), (0, 2500000), (0, 17250000), (49500000, 0), (2250000, 0)], [(0, 0), (7875000, 0), (0, 12375000), (4500000, 0)], [(0, 0), (0, 2250000), (2250000, 0)]]
      (0, 500) (2250, 0) (711, 0) (0, 2250) (0, 500) (0, 0) (4500, 0) (711, 0) (0, 0) (0, 4500)
      (211, 0) (0, 0) 4 3852098830687500 1 1000 562500
      [[19949873343750000, 108999059143875000, 199536156212959250, 152121752163627750, 41633542926142875], [54785620031250000, 302422640431625000, 554839085295627750, 422502223345688250, 115296860203685676], [51814107031250000, 286915550808375000, 525642792603590250, 398954650281476454, 108410421435463431], [16903208895750000, 93163614056451000, 169807378725207954, 128193670108510362, 34645875946554834]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 233928), (3843143, 0), (0, 6184563), (0, 5098500), (0, 1125000)], [(0, 0), (0, 2500000), (0, 17250000), (49500000, 0), (2250000, 0)], [(0, 0), (7875000, 0), (0, 12375000), (4500000, 0)], [(0, 0), (0, 2250000), (2250000, 0)]] P y = (562500 : ℝ) * (4*P^3*y^2 - 4*P^3*y + 8*P^2*y^3 - 22*P^2*y^2 + 14*P^2*y + 4*P*y^4 + 88*P*y^3 - 92*P*y^2/3 - 40*P*y/9 - 2*y^4 - 1133*y^3/125 - 2061521*y^2/187500 + 3843143*y/562500 - 6498/15625 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km7_3_hi_comb {P y : ℝ}
    (hAlo : (2 / 9 : ℝ) ≤ P) (hAhi : P ≤ (79 / 250 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (10*P^3*y^2 - 10*P^3*y + 73*P^2*y^3/5 - 239*P^2*y^2/5 + 166*P^2*y/5 + 127*P*y^4/10 + 659*P*y^3/5 - 1337*P*y^2/30 - 401*P*y/45 - 127*y^4/20 - 799*y^3/100 - 191683*y^2/9375 + 2931679*y/281250 - 51984/78125 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 1871424), (29316790, 0), (0, 57504900), (0, 22471875), (0, 17859375)], [(0, 0), (0, 25062500), (0, 125343750), (370687500, 0), (35718750, 0)], [(0, 0), (93375000, 0), (0, 134437500), (41062500, 0)], [(0, 0), (0, 28125000), (28125000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 1871424), (29316790, 0), (0, 57504900), (0, 22471875), (0, 17859375)], [(0, 0), (0, 25062500), (0, 125343750), (370687500, 0), (35718750, 0)], [(0, 0), (93375000, 0), (0, 134437500), (41062500, 0)], [(0, 0), (0, 28125000), (28125000, 0)]]
      (0, 500) (2250, 0) (711, 0) (0, 2250) (0, 500) (0, 0) (4500, 0) (711, 0) (0, 0) (0, 4500)
      (211, 0) (0, 0) 4 30816790645500000 1 1000 2812500
      [[636035541750000000, 4069058786835000000, 7873252328816450000, 6102923064170287500, 1662536649708208125], [1806193625250000000, 11607182510255000000, 22398358237820100000, 17271139433621719500, 4673351203469391852], [1903912789250000000, 11873945436858000000, 22572967197894426000, 17223905539923727392, 4620605227154734221], [726239560950000000, 4302986167020600000, 7994612809319396400, 6017638271381736192, 1599667852256970894]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 1871424), (29316790, 0), (0, 57504900), (0, 22471875), (0, 17859375)], [(0, 0), (0, 25062500), (0, 125343750), (370687500, 0), (35718750, 0)], [(0, 0), (93375000, 0), (0, 134437500), (41062500, 0)], [(0, 0), (0, 28125000), (28125000, 0)]] P y = (2812500 : ℝ) * (10*P^3*y^2 - 10*P^3*y + 73*P^2*y^3/5 - 239*P^2*y^2/5 + 166*P^2*y/5 + 127*P*y^4/10 + 659*P*y^3/5 - 1337*P*y^2/30 - 401*P*y/45 - 127*y^4/20 - 799*y^3/100 - 191683*y^2/9375 + 2931679*y/281250 - 51984/78125 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km6_1_hi_f11 {P y : ℝ}
    (hAlo : (161 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (1 / 4 : ℝ))
    (hBlo : (1/6 - P/6 : ℝ) ≤ y) (hBhi : y ≤ (161/1000 : ℝ)) :
    0 < (24*P^3*y^2/5 - 24*P^3*y/5 + 48*P^2*y^3/5 - 128*P^2*y^2/5 + 16*P^2*y + 24*P*y^4/5 + 844*P*y^3/5 - 76*P*y^2 + 2*P*y/5 - 12*y^4/5 - 2714*y^3/125 - 802677*y^2/62500 + 5416971*y/500000 - 114921/125000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 459684), (5416971, 0), (0, 6421416), (0, 10856000), (0, 1200000)], [(0, 0), (200000, 0), (0, 38000000), (84400000, 0), (2400000, 0)], [(0, 0), (8000000, 0), (0, 12800000), (4800000, 0)], [(0, 0), (0, 2400000), (2400000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 459684), (5416971, 0), (0, 6421416), (0, 10856000), (0, 1200000)], [(0, 0), (200000, 0), (0, 38000000), (84400000, 0), (2400000, 0)], [(0, 0), (8000000, 0), (0, 12800000), (4800000, 0)], [(0, 0), (0, 2400000), (2400000, 0)]]
      (0, 161) (1000, 0) (250, 0) (0, 1000) (0, 500) (500, 0) (3000, 0) (483, 0) (0, 0) (0, 3000)
      (0, 17) (500, 0) 4 3015392102460000000 1 1000 500000
      [[46120733033892525, 209724491703830820, 349604355753816804, 254530467777048192, 68529782504136384], [202246413712263750, 952728589871427760, 1626350170973961984, 1203627610919282544, 327758951105137152], [352457303054845000, 1732814745029770000, 3037014544628783016, 2285903016916746480, 629243941197415248], [304682083366710000, 1578090035180220000, 2847600188958198000, 2180547629865808128, 606352528449000576], [130361236076250000, 720024891504480000, 1341555014674980000, 1045253502248976000, 293360125205622096], [22010914687500000, 131745838230000000, 254223756151560000, 201511746157680000, 57022369353036000]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 459684), (5416971, 0), (0, 6421416), (0, 10856000), (0, 1200000)], [(0, 0), (200000, 0), (0, 38000000), (84400000, 0), (2400000, 0)], [(0, 0), (8000000, 0), (0, 12800000), (4800000, 0)], [(0, 0), (0, 2400000), (2400000, 0)]] P y = (500000 : ℝ) * (24*P^3*y^2/5 - 24*P^3*y/5 + 48*P^2*y^3/5 - 128*P^2*y^2/5 + 16*P^2*y + 24*P*y^4/5 + 844*P*y^3/5 - 76*P*y^2 + 2*P*y/5 - 12*y^4/5 - 2714*y^3/125 - 802677*y^2/62500 + 5416971*y/500000 - 114921/125000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km6_1_hi_comb {P y : ℝ}
    (hAlo : (161 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (1 / 4 : ℝ))
    (hBlo : (1/6 - P/6 : ℝ) ≤ y) (hBhi : y ≤ (161/1000 : ℝ)) :
    0 < (-1953*P^4*y^2/100 + 567*P^4*y/25 - 63*P^4/20 - 279*P^3*y^3/25 + 21753*P^3*y^2/200 - 11013*P^3*y/100 + 501*P^3/40 - 837*P^2*y^4/25 + 4749*P^2*y^3/50 - 4379*P^2*y^2/25 + 24367*P^2*y/200 - 327*P^2/40 + 3621*P*y^4/50 + 827623*P*y^3/2500 - 413025347*P*y^2/2500000 + 12250883*P*y/625000 - 1530237*P/500000 - 696*y^4/25 - 10849*y^3/1250 - 14879241*y^2/312500 + 17947479*y/1250000 - 1324707/2500000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 1324707), (35894958, 0), (0, 119033928), (0, 21698000), (0, 69600000)], [(0, 7651185), (49003532, 0), (0, 413025347), (827623000, 0), (181050000, 0)], [(0, 20437500), (304587500, 0), (0, 437900000), (237450000, 0), (0, 83700000)], [(31312500, 0), (0, 275325000), (271912500, 0), (0, 27900000)], [(0, 7875000), (56700000, 0), (0, 48825000)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 1324707), (35894958, 0), (0, 119033928), (0, 21698000), (0, 69600000)], [(0, 7651185), (49003532, 0), (0, 413025347), (827623000, 0), (181050000, 0)], [(0, 20437500), (304587500, 0), (0, 437900000), (237450000, 0), (0, 83700000)], [(31312500, 0), (0, 275325000), (271912500, 0), (0, 27900000)], [(0, 7875000), (56700000, 0), (0, 48825000)]]
      (0, 161) (1000, 0) (250, 0) (0, 1000) (0, 500) (500, 0) (3000, 0) (483, 0) (0, 0) (0, 3000)
      (0, 17) (500, 0) 4 2146959176951520000000000 1 1000 2500000
      [[2526528854008922437620, 10311608971775980723800, 15482521444783232430729, 10140172056062613017172, 2442693770698174894404], [14194703231241303210000, 58826648904190119108560, 89110366328548211998764, 58554423684973309312764, 14075689572256019798952], [33198644879666791370000, 140536187594484217300000, 215607247942378907383536, 142530501439810769103000, 34259707162004987268468], [41304306996655039160000, 179894686053106856120000, 280740334336851952626000, 187269192919991311827408, 45117259396504226781696], [28774750286532525000000, 130076956251232690080000, 207463576302888250830000, 140073366353751744300000, 33910021156061964481776], [10616779380780000000000, 50350789551597120000000, 82478087922827489760000, 56529908863891145280000, 13784807533540148064000], [1615862815312500000000, 8147366145090000000000, 13775439986363880000000, 9609485619230640000000, 2365334413535268000000]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 1324707), (35894958, 0), (0, 119033928), (0, 21698000), (0, 69600000)], [(0, 7651185), (49003532, 0), (0, 413025347), (827623000, 0), (181050000, 0)], [(0, 20437500), (304587500, 0), (0, 437900000), (237450000, 0), (0, 83700000)], [(31312500, 0), (0, 275325000), (271912500, 0), (0, 27900000)], [(0, 7875000), (56700000, 0), (0, 48825000)]] P y = (2500000 : ℝ) * (-1953*P^4*y^2/100 + 567*P^4*y/25 - 63*P^4/20 - 279*P^3*y^3/25 + 21753*P^3*y^2/200 - 11013*P^3*y/100 + 501*P^3/40 - 837*P^2*y^4/25 + 4749*P^2*y^3/50 - 4379*P^2*y^2/25 + 24367*P^2*y/200 - 327*P^2/40 + 3621*P*y^4/50 + 827623*P*y^3/2500 - 413025347*P*y^2/2500000 + 12250883*P*y/625000 - 1530237*P/500000 - 696*y^4/25 - 10849*y^3/1250 - 14879241*y^2/312500 + 17947479*y/1250000 - 1324707/2500000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km6_2_lo_f11 {P y : ℝ}
    (hAlo : (1 / 4 : ℝ) ≤ P) (hAhi : P ≤ (161 / 500 : ℝ))
    (hBlo : (1/6 - P/6 : ℝ) ≤ y) (hBhi : y ≤ (1/8 : ℝ)) :
    0 < (1104*P^3*y/5 - 184*P^3/5 + 288*P^2*y^2/5 - 1488*P^2*y/5 + 48*P^2 + 144*P*y^3/5 - 576*P*y^2/5 + 120*P*y - 88*P/5 - 72*y^3/5 + 216*y^2/5 - 3639*y/250 + 464921/250000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(464921, 0), (0, 3639000), (10800000, 0), (0, 3600000)], [(0, 4400000), (30000000, 0), (0, 28800000), (7200000, 0)], [(12000000, 0), (0, 74400000), (14400000, 0)], [(0, 9200000), (55200000, 0)]] P y := by
    by_cases hdeg : P = (1 / 4 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 8 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (1 / 4 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(464921, 0), (0, 3639000), (10800000, 0), (0, 3600000)], [(0, 4400000), (30000000, 0), (0, 28800000), (7200000, 0)], [(12000000, 0), (0, 74400000), (14400000, 0)], [(0, 9200000), (55200000, 0)]]
        (0, 125) (500, 0) (161, 0) (0, 500) (0, 4) (4, 0) (24, 0) (3, 0) (0, 0) (0, 24)
        (0, 1) (4, 0) 3 349920000 1 1000 250000
        [[9771953125, 29315859375, 29315859375, 9771953125], [35482187500, 109231875000, 112017187500, 38267500000], [49569843750, 156491718750, 164388656250, 57466781250], [31942937500, 102735930000, 109833667500, 39040027000], [8033872765, 26059449915, 28094831151, 10068792625]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(464921, 0), (0, 3639000), (10800000, 0), (0, 3600000)], [(0, 4400000), (30000000, 0), (0, 28800000), (7200000, 0)], [(12000000, 0), (0, 74400000), (14400000, 0)], [(0, 9200000), (55200000, 0)]] P y = (250000 : ℝ) * (1104*P^3*y/5 - 184*P^3/5 + 288*P^2*y^2/5 - 1488*P^2*y/5 + 48*P^2 + 144*P*y^3/5 - 576*P*y^2/5 + 120*P*y - 88*P/5 - 72*y^3/5 + 216*y^2/5 - 3639*y/250 + 464921/250000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km6_2_lo_comb {P y : ℝ}
    (hAlo : (1 / 4 : ℝ) ≤ P) (hAhi : P ≤ (161 / 500 : ℝ))
    (hBlo : (1/6 - P/6 : ℝ) ≤ y) (hBhi : y ≤ (1/8 : ℝ)) :
    0 < (-12663*P^4*y^2/25 + 3906*P^4*y/25 - 1197*P^4/100 - 7236*P^3*y^3/25 - 15453*P^3*y^2/10 + 14703*P^3*y/25 - 10751*P^3/200 - 21708*P^2*y^4/25 - 594*P^2*y^3/25 + 97011*P^2*y^2/25 - 32643*P^2*y/25 + 11061*P^2/100 + 12582*P*y^4/25 + 534933*P*y^3/625 - 1464811137*P*y^2/625000 + 108732861*P*y/156250 - 138074503*P/2500000 - 864*y^4/25 - 44262*y^3/125 + 6725736*y^2/15625 - 35338107*y/312500 + 5347579/625000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(21390316, 0), (0, 282704856), (1076117760, 0), (0, 885240000), (0, 86400000)], [(0, 138074503), (1739725776, 0), (0, 5859244548), (2139732000, 0), (1258200000, 0)], [(276525000, 0), (0, 3264300000), (9701100000, 0), (0, 59400000), (0, 2170800000)], [(0, 134387500), (1470300000, 0), (0, 3863250000), (0, 723600000)], [(0, 29925000), (390600000, 0), (0, 1266300000)]] P y := by
    by_cases hdeg : P = (1 / 4 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 8 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (1 / 4 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(21390316, 0), (0, 282704856), (1076117760, 0), (0, 885240000), (0, 86400000)], [(0, 138074503), (1739725776, 0), (0, 5859244548), (2139732000, 0), (1258200000, 0)], [(276525000, 0), (0, 3264300000), (9701100000, 0), (0, 59400000), (0, 2170800000)], [(0, 134387500), (1470300000, 0), (0, 3863250000), (0, 723600000)], [(0, 29925000), (390600000, 0), (0, 1266300000)]]
        (0, 125) (500, 0) (161, 0) (0, 500) (0, 4) (4, 0) (24, 0) (3, 0) (0, 0) (0, 24)
        (0, 1) (4, 0) 4 340122240000000000 1 1000 2500000
        [[33229224853515625, 132916899414062500, 199375349121093750, 132916899414062500, 33229224853515625], [206097464589843750, 813859436484375000, 1204993521914062500, 792798592734375000, 195567042714843750], [533982037117734375, 2088746522325937500, 3062887073874843750, 1995462729242812500, 487340140576171875], [741787555055052500, 2882242696675730000, 4196710045240365000, 2713756066846250000, 657501163226562500], [584270223160374375, 2259267738130297500, 3271635086484251250, 2102328252376687500, 505690980481359375], [247947270871683750, 954898147157415000, 1375916270691064500, 878743923991143000, 209779169134593750], [44350076162873065, 170067662003057380, 243721562682116562, 154590702538205500, 36587029164953125]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(21390316, 0), (0, 282704856), (1076117760, 0), (0, 885240000), (0, 86400000)], [(0, 138074503), (1739725776, 0), (0, 5859244548), (2139732000, 0), (1258200000, 0)], [(276525000, 0), (0, 3264300000), (9701100000, 0), (0, 59400000), (0, 2170800000)], [(0, 134387500), (1470300000, 0), (0, 3863250000), (0, 723600000)], [(0, 29925000), (390600000, 0), (0, 1266300000)]] P y = (2500000 : ℝ) * (-12663*P^4*y^2/25 + 3906*P^4*y/25 - 1197*P^4/100 - 7236*P^3*y^3/25 - 15453*P^3*y^2/10 + 14703*P^3*y/25 - 10751*P^3/200 - 21708*P^2*y^4/25 - 594*P^2*y^3/25 + 97011*P^2*y^2/25 - 32643*P^2*y/25 + 11061*P^2/100 + 12582*P*y^4/25 + 534933*P*y^3/625 - 1464811137*P*y^2/625000 + 108732861*P*y/156250 - 138074503*P/2500000 - 864*y^4/25 - 44262*y^3/125 + 6725736*y^2/15625 - 35338107*y/312500 + 5347579/625000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km6_3_hi_f11 {P y : ℝ}
    (hAlo : (1 / 4 : ℝ) ≤ P) (hAhi : P ≤ (161 / 500 : ℝ))
    (hBlo : (1/8 : ℝ) ≤ y) (hBhi : y ≤ (161/1000 : ℝ)) :
    0 < (184*P^3*y^2/5 - 184*P^3*y/5 + 48*P^2*y^3/5 - 288*P^2*y^2/5 + 48*P^2*y + 24*P*y^4/5 + 844*P*y^3/5 - 66*P*y^2 - 48*P*y/5 - 12*y^4/5 - 2714*y^3/125 - 865177*y^2/62500 + 5916971*y/500000 - 114921/125000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 459684), (5916971, 0), (0, 6921416), (0, 10856000), (0, 1200000)], [(0, 0), (0, 4800000), (0, 33000000), (84400000, 0), (2400000, 0)], [(0, 0), (24000000, 0), (0, 28800000), (4800000, 0)], [(0, 0), (0, 18400000), (18400000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 459684), (5916971, 0), (0, 6921416), (0, 10856000), (0, 1200000)], [(0, 0), (0, 4800000), (0, 33000000), (84400000, 0), (2400000, 0)], [(0, 0), (24000000, 0), (0, 28800000), (4800000, 0)], [(0, 0), (0, 18400000), (18400000, 0)]]
      (0, 125) (500, 0) (161, 0) (0, 500) (0, 125) (0, 0) (1000, 0) (161, 0) (0, 0) (0, 1000)
      (36, 0) (0, 0) 4 9720000000 1 1000 500000
      [[8491865234375, 50827869687500, 98080152836250, 77743729227500, 21999370892375], [24757822265625, 147911515312500, 284613575883750, 224884195852500, 63423743625801], [25174048828125, 148134945562500, 282550789482750, 221815066335204, 62224664663181], [8751599796875, 50386700769500, 94964375227314, 73936446798332, 20607023057819]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 459684), (5916971, 0), (0, 6921416), (0, 10856000), (0, 1200000)], [(0, 0), (0, 4800000), (0, 33000000), (84400000, 0), (2400000, 0)], [(0, 0), (24000000, 0), (0, 28800000), (4800000, 0)], [(0, 0), (0, 18400000), (18400000, 0)]] P y = (500000 : ℝ) * (184*P^3*y^2/5 - 184*P^3*y/5 + 48*P^2*y^3/5 - 288*P^2*y^2/5 + 48*P^2*y + 24*P*y^4/5 + 844*P*y^3/5 - 66*P*y^2 - 48*P*y/5 - 12*y^4/5 - 2714*y^3/125 - 865177*y^2/62500 + 5916971*y/500000 - 114921/125000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km6_3_hi_comb {P y : ℝ}
    (hAlo : (1 / 4 : ℝ) ≤ P) (hAhi : P ≤ (161 / 500 : ℝ))
    (hBlo : (1/8 : ℝ) ≤ y) (hBhi : y ≤ (161/1000 : ℝ)) :
    0 < (-1953*P^4*y^2/100 + 567*P^4*y/25 - 63*P^4/20 - 279*P^3*y^3/25 + 38393*P^3*y^2/200 - 19333*P^3*y/100 + 501*P^3/40 - 837*P^2*y^4/25 + 4749*P^2*y^3/50 - 6459*P^2*y^2/25 + 41007*P^2*y/200 - 327*P^2/40 + 3621*P*y^4/50 + 827623*P*y^3/2500 - 348025347*P*y^2/2500000 - 3999117*P*y/625000 - 1530237*P/500000 - 696*y^4/25 - 10849*y^3/1250 - 15691741*y^2/312500 + 21197479*y/1250000 - 1324707/2500000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 1324707), (42394958, 0), (0, 125533928), (0, 21698000), (0, 69600000)], [(0, 7651185), (0, 15996468), (0, 348025347), (827623000, 0), (181050000, 0)], [(0, 20437500), (512587500, 0), (0, 645900000), (237450000, 0), (0, 83700000)], [(31312500, 0), (0, 483325000), (479912500, 0), (0, 27900000)], [(0, 7875000), (56700000, 0), (0, 48825000)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 1324707), (42394958, 0), (0, 125533928), (0, 21698000), (0, 69600000)], [(0, 7651185), (0, 15996468), (0, 348025347), (827623000, 0), (181050000, 0)], [(0, 20437500), (512587500, 0), (0, 645900000), (237450000, 0), (0, 83700000)], [(31312500, 0), (0, 483325000), (479912500, 0), (0, 27900000)], [(0, 7875000), (56700000, 0), (0, 48825000)]]
      (0, 125) (500, 0) (161, 0) (0, 500) (0, 125) (0, 0) (1000, 0) (161, 0) (0, 0) (0, 1000)
      (36, 0) (0, 0) 4 1049760000000000 1 1000 2500000
      [[233776448974609375, 1178727740898437500, 1992974535064218750, 1390261229634062500, 342206946402671875], [908447651054687500, 4693181147633125000, 8053939454585460000, 5685806435731255000, 1416486838474856500], [1378287357949218750, 7241811304852500000, 12573285820293442500, 8973017140557372000, 2263100134473378942], [960923275632812500, 5094644261233375000, 8916226675515780000, 6420190581150893128, 1637591383232140012], [257281079154671875, 1367209104348746500, 2403829179283155198, 1742693069634314524, 448770941077154143]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 1324707), (42394958, 0), (0, 125533928), (0, 21698000), (0, 69600000)], [(0, 7651185), (0, 15996468), (0, 348025347), (827623000, 0), (181050000, 0)], [(0, 20437500), (512587500, 0), (0, 645900000), (237450000, 0), (0, 83700000)], [(31312500, 0), (0, 483325000), (479912500, 0), (0, 27900000)], [(0, 7875000), (56700000, 0), (0, 48825000)]] P y = (2500000 : ℝ) * (-1953*P^4*y^2/100 + 567*P^4*y/25 - 63*P^4/20 - 279*P^3*y^3/25 + 38393*P^3*y^2/200 - 19333*P^3*y/100 + 501*P^3/40 - 837*P^2*y^4/25 + 4749*P^2*y^3/50 - 6459*P^2*y^2/25 + 41007*P^2*y/200 - 327*P^2/40 + 3621*P*y^4/50 + 827623*P*y^3/2500 - 348025347*P*y^2/2500000 - 3999117*P*y/625000 - 1530237*P/500000 - 696*y^4/25 - 10849*y^3/1250 - 15691741*y^2/312500 + 21197479*y/1250000 - 1324707/2500000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km5_1_hi_f11 {P y : ℝ}
    (hAlo : (39 / 200 : ℝ) ≤ P) (hAhi : P ≤ (3 / 8 : ℝ))
    (hBlo : (1/5 - P/5 : ℝ) ≤ y) (hBhi : y ≤ (161/1000 : ℝ)) :
    0 < (3*P^3*y^2 - 3*P^3*y + 6*P^2*y^3 - 16517*P^2*y^2/1000 + 10517*P^2*y/1000 + 3*P*y^4 + 87983*P*y^3/500 - 56899*P*y^2/500 + 17577*P*y/1000 - 339*P/250 - 2517*y^4/1000 - 21683*y^3/1000 - 994281*y^2/125000 + 8489413*y/1000000 - 175263/250000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 701052), (8489413, 0), (0, 7954248), (0, 21683000), (0, 2517000)], [(0, 1356000), (17577000, 0), (0, 113798000), (175966000, 0), (3000000, 0)], [(0, 0), (10517000, 0), (0, 16517000), (6000000, 0)], [(0, 0), (0, 3000000), (3000000, 0)]] P y := by
    by_cases hdeg : P = (39 / 200 : ℝ)
    · subst hdeg
      have hy_eq : y = (161 / 1000 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (39 / 200 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 701052), (8489413, 0), (0, 7954248), (0, 21683000), (0, 2517000)], [(0, 1356000), (17577000, 0), (0, 113798000), (175966000, 0), (3000000, 0)], [(0, 0), (10517000, 0), (0, 16517000), (6000000, 0)], [(0, 0), (0, 3000000), (3000000, 0)]]
        (0, 39) (200, 0) (75, 0) (0, 200) (0, 200) (200, 0) (1000, 0) (161, 0) (0, 0) (0, 1000)
        (0, 39) (200, 0) 4 314928000000 1 1000 1000000
        [[1397048403199, 5588193612796, 8382290419194, 5588193612796, 1397048403199], [6090237904544, 24991053204662, 38431732186722, 26251256377634, 6720339491030], [10513727760250, 44797437031066, 71142271268937, 49947142485676, 13088580487555], [8887451138500, 40113367704250, 66463439189784, 48139402098634, 12901879474600], [3601157609375, 17851268683250, 31319619103875, 23503658365796, 6434133434660], [534320312500, 3132667375000, 5949127513500, 4648335988000, 1297543359784]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 701052), (8489413, 0), (0, 7954248), (0, 21683000), (0, 2517000)], [(0, 1356000), (17577000, 0), (0, 113798000), (175966000, 0), (3000000, 0)], [(0, 0), (10517000, 0), (0, 16517000), (6000000, 0)], [(0, 0), (0, 3000000), (3000000, 0)]] P y = (1000000 : ℝ) * (3*P^3*y^2 - 3*P^3*y + 6*P^2*y^3 - 16517*P^2*y^2/1000 + 10517*P^2*y/1000 + 3*P*y^4 + 87983*P*y^3/500 - 56899*P*y^2/500 + 17577*P*y/1000 - 339*P/250 - 2517*y^4/1000 - 21683*y^3/1000 - 994281*y^2/125000 + 8489413*y/1000000 - 175263/250000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km5_1_hi_comb {P y : ℝ}
    (hAlo : (39 / 200 : ℝ) ≤ P) (hAhi : P ≤ (3 / 8 : ℝ))
    (hBlo : (1/5 - P/5 : ℝ) ≤ y) (hBhi : y ≤ (161/1000 : ℝ)) :
    0 < (-651*P^4*y^2/80 + 189*P^4*y/20 - 21*P^4/16 - 279*P^3*y^3/40 + 4704189*P^3*y^2/80000 - 1167321*P^3*y/20000 + 104619*P^3/16000 - 279*P^2*y^4/16 + 1563081*P^2*y^3/40000 - 728213*P^2*y^2/8000 + 5969573*P^2*y/80000 - 83721*P^2/16000 + 718881*P*y^4/16000 + 3257521*P*y^3/8000 - 726220333*P*y^2/2500000 + 275089221*P*y/5000000 - 10076997*P/2000000 - 254217*y^4/10000 - 1214369*y^3/80000 - 333404193*y^2/10000000 + 108938873*y/10000000 - 3034617/10000000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 3034617), (108938873, 0), (0, 333404193), (0, 151796125), (0, 254217000)], [(0, 50384985), (550178442, 0), (0, 2904881332), (4071901250, 0), (449300625, 0)], [(0, 52325625), (746196625, 0), (0, 910266250), (390770250, 0), (0, 174375000)], [(65386875, 0), (0, 583660500), (588023625, 0), (0, 69750000)], [(0, 13125000), (94500000, 0), (0, 81375000)]] P y := by
    by_cases hdeg : P = (39 / 200 : ℝ)
    · subst hdeg
      have hy_eq : y = (161 / 1000 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (39 / 200 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 3034617), (108938873, 0), (0, 333404193), (0, 151796125), (0, 254217000)], [(0, 50384985), (550178442, 0), (0, 2904881332), (4071901250, 0), (449300625, 0)], [(0, 52325625), (746196625, 0), (0, 910266250), (390770250, 0), (0, 174375000)], [(65386875, 0), (0, 583660500), (588023625, 0), (0, 69750000)], [(0, 13125000), (94500000, 0), (0, 81375000)]]
        (0, 39) (200, 0) (75, 0) (0, 200) (0, 200) (200, 0) (1000, 0) (161, 0) (0, 0) (0, 1000)
        (0, 39) (200, 0) 4 10883911680000000 1 1000 10000000
        [[14116002606578594, 56464010426314376, 84696015639471564, 56464010426314376, 14116002606578594], [83492762602264554, 331997981116760184, 495037367736693228, 328051842532164120, 81519693309966522], [205009441091800140, 821150042948218128, 1229245976116930329, 815079587756406834, 201974213495894493], [264093001407757300, 1085027705011098160, 1652271298123775955, 1105958625327557422, 274622030807122327], [185491745313656250, 801919881347514600, 1262268991314632115, 861319911522212742, 215477601408553233], [65978878525781250, 312147565047975000, 517677082527422925, 363594242754637410, 92083513468956411], [8946947421875000, 49638304250000000, 88774211767912500, 64741200909425000, 16657420075018940]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 3034617), (108938873, 0), (0, 333404193), (0, 151796125), (0, 254217000)], [(0, 50384985), (550178442, 0), (0, 2904881332), (4071901250, 0), (449300625, 0)], [(0, 52325625), (746196625, 0), (0, 910266250), (390770250, 0), (0, 174375000)], [(65386875, 0), (0, 583660500), (588023625, 0), (0, 69750000)], [(0, 13125000), (94500000, 0), (0, 81375000)]] P y = (10000000 : ℝ) * (-651*P^4*y^2/80 + 189*P^4*y/20 - 21*P^4/16 - 279*P^3*y^3/40 + 4704189*P^3*y^2/80000 - 1167321*P^3*y/20000 + 104619*P^3/16000 - 279*P^2*y^4/16 + 1563081*P^2*y^3/40000 - 728213*P^2*y^2/8000 + 5969573*P^2*y/80000 - 83721*P^2/16000 + 718881*P*y^4/16000 + 3257521*P*y^3/8000 - 726220333*P*y^2/2500000 + 275089221*P*y/5000000 - 10076997*P/2000000 - 254217*y^4/10000 - 1214369*y^3/80000 - 333404193*y^2/10000000 + 108938873*y/10000000 - 3034617/10000000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km5_2_lo_f11 {P y : ℝ}
    (hAlo : (3 / 8 : ℝ) ≤ P) (hAhi : P ≤ (483 / 1000 : ℝ))
    (hBlo : (1/5 - P/5 : ℝ) ≤ y) (hBhi : y ≤ (1/8 : ℝ)) :
    0 < (82*P^3*y - 41*P^3/3 + 36*P^2*y^2 - 85399*P^2*y/500 + 82399*P^2/3000 + 18*P*y^3 - 20301*P*y^2/250 + 52289*P*y/500 - 7623*P/500 - 7551*y^3/500 + 42789*y^2/1000 - 18653*y/1000 + 1224013/500000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(3672039, 0), (0, 27979500), (64183500, 0), (0, 22653000)], [(0, 22869000), (156867000, 0), (0, 121806000), (27000000, 0)], [(41199500, 0), (0, 256197000), (54000000, 0)], [(0, 20500000), (123000000, 0)]] P y := by
    by_cases hdeg : P = (3 / 8 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 8 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (3 / 8 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(3672039, 0), (0, 27979500), (64183500, 0), (0, 22653000)], [(0, 22869000), (156867000, 0), (0, 121806000), (27000000, 0)], [(41199500, 0), (0, 256197000), (54000000, 0)], [(0, 20500000), (123000000, 0)]]
        (0, 375) (1000, 0) (483, 0) (0, 1000) (0, 8) (8, 0) (40, 0) (5, 0) (0, 0) (0, 40)
        (0, 3) (8, 0) 3 29524500000 1 1000 1500000
        [[76750000000, 230250000000, 230250000000, 76750000000], [278695703125, 870033984375, 903980859375, 312642578125], [389760286875, 1265546761875, 1363979615625, 488193140625], [253985257351, 848417676465, 938517317850, 344057500000], [65501766529, 221266066485, 247542258900, 91756937500]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(3672039, 0), (0, 27979500), (64183500, 0), (0, 22653000)], [(0, 22869000), (156867000, 0), (0, 121806000), (27000000, 0)], [(41199500, 0), (0, 256197000), (54000000, 0)], [(0, 20500000), (123000000, 0)]] P y = (1500000 : ℝ) * (82*P^3*y - 41*P^3/3 + 36*P^2*y^2 - 85399*P^2*y/500 + 82399*P^2/3000 + 18*P*y^3 - 20301*P*y^2/250 + 52289*P*y/500 - 7623*P/500 - 7551*y^3/500 + 42789*y^2/1000 - 18653*y/1000 + 1224013/500000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km5_2_lo_comb {P y : ℝ}
    (hAlo : (3 / 8 : ℝ) ≤ P) (hAhi : P ≤ (483 / 1000 : ℝ))
    (hBlo : (1/5 - P/5 : ℝ) ≤ y) (hBhi : y ≤ (1/8 : ℝ)) :
    0 < (-4221*P^4*y^2/20 + 651*P^4*y/10 - 399*P^4/80 - 1809*P^3*y^3/10 - 5140581*P^3*y^2/20000 + 1261561*P^3*y/10000 - 3131717*P^3/240000 - 1809*P^2*y^4/4 - 4638249*P^2*y^3/10000 + 1129653*P^2*y^2/500 - 29087537*P^2*y/40000 + 457019*P^2/7500 + 1474551*P*y^4/4000 + 201501*P*y^3/250 - 19739682663*P*y^2/10000000 + 2886497953*P*y/5000000 - 454000893*P/10000000 + 22653*y^4/2500 - 8023887*y^3/20000 + 473512581*y^2/1000000 - 77648071*y/625000 + 47017073/5000000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(282102438, 0), (0, 3727107408), (14205377430, 0), (0, 12035830500), (271836000, 0)], [(0, 1362002679), (17318987718, 0), (0, 59219047989), (24180120000, 0), (11059132500, 0)], [(1828076000, 0), (0, 21815652750), (67779180000, 0), (0, 13914747000), (0, 13567500000)], [(0, 391464625), (3784683000, 0), (0, 7710871500), (0, 5427000000)], [(0, 149625000), (1953000000, 0), (0, 6331500000)]] P y := by
    by_cases hdeg : P = (3 / 8 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 8 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (3 / 8 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(282102438, 0), (0, 3727107408), (14205377430, 0), (0, 12035830500), (271836000, 0)], [(0, 1362002679), (17318987718, 0), (0, 59219047989), (24180120000, 0), (11059132500, 0)], [(1828076000, 0), (0, 21815652750), (67779180000, 0), (0, 13914747000), (0, 13567500000)], [(0, 391464625), (3784683000, 0), (0, 7710871500), (0, 5427000000)], [(0, 149625000), (1953000000, 0), (0, 6331500000)]]
        (0, 375) (1000, 0) (483, 0) (0, 1000) (0, 8) (8, 0) (40, 0) (5, 0) (0, 0) (0, 40)
        (0, 3) (8, 0) 4 2066242608000000000000 1 1000 30000000
        [[3977431884765625000, 15909727539062500000, 23864591308593750000, 15909727539062500000, 3977431884765625000], [25329901635058593750, 100270364223046875000, 148831682858789062500, 98171879588671875000, 24280659317871093750], [66808521135019218750, 263673012866893125000, 389729932233513750000, 255674910406425000000, 62809469904785156250], [94032410977685397500, 372197149533523670000, 550236869440112881875, 359960027550764843750, 87887896666490234375], [75109006215394397700, 298999242636087894000, 442763663355420913125, 288823915978116731250, 69951200772134765625], [32557934069647228878, 130176033261328559256, 192746605794577650765, 125064941983533656250, 29937885883177734375], [6024809004603611062, 24060607090638850024, 35456447899348279935, 22788295199366143750, 5368339305853515625]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(282102438, 0), (0, 3727107408), (14205377430, 0), (0, 12035830500), (271836000, 0)], [(0, 1362002679), (17318987718, 0), (0, 59219047989), (24180120000, 0), (11059132500, 0)], [(1828076000, 0), (0, 21815652750), (67779180000, 0), (0, 13914747000), (0, 13567500000)], [(0, 391464625), (3784683000, 0), (0, 7710871500), (0, 5427000000)], [(0, 149625000), (1953000000, 0), (0, 6331500000)]] P y = (30000000 : ℝ) * (-4221*P^4*y^2/20 + 651*P^4*y/10 - 399*P^4/80 - 1809*P^3*y^3/10 - 5140581*P^3*y^2/20000 + 1261561*P^3*y/10000 - 3131717*P^3/240000 - 1809*P^2*y^4/4 - 4638249*P^2*y^3/10000 + 1129653*P^2*y^2/500 - 29087537*P^2*y/40000 + 457019*P^2/7500 + 1474551*P*y^4/4000 + 201501*P*y^3/250 - 19739682663*P*y^2/10000000 + 2886497953*P*y/5000000 - 454000893*P/10000000 + 22653*y^4/2500 - 8023887*y^3/20000 + 473512581*y^2/1000000 - 77648071*y/625000 + 47017073/5000000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km5_3_hi_f11 {P y : ℝ}
    (hAlo : (3 / 8 : ℝ) ≤ P) (hAhi : P ≤ (483 / 1000 : ℝ))
    (hBlo : (1/8 : ℝ) ≤ y) (hBhi : y ≤ (161/1000 : ℝ)) :
    0 < (41*P^3*y^2/3 - 41*P^3*y/3 + 6*P^2*y^3 - 100399*P^2*y^2/3000 + 82399*P^2*y/3000 + 3*P*y^4 + 87983*P*y^3/500 - 52793*P*y^2/500 + 1873*P*y/200 - 339*P/250 - 2517*y^4/1000 - 21683*y^3/1000 - 2303187*y^2/250000 + 9747913*y/1000000 - 175263/250000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 2103156), (29243739, 0), (0, 27638244), (0, 65049000), (0, 7551000)], [(0, 4068000), (28095000, 0), (0, 316758000), (527898000, 0), (9000000, 0)], [(0, 0), (82399000, 0), (0, 100399000), (18000000, 0)], [(0, 0), (0, 41000000), (41000000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 2103156), (29243739, 0), (0, 27638244), (0, 65049000), (0, 7551000)], [(0, 4068000), (28095000, 0), (0, 316758000), (527898000, 0), (9000000, 0)], [(0, 0), (82399000, 0), (0, 100399000), (18000000, 0)], [(0, 0), (0, 41000000), (41000000, 0)]]
      (0, 375) (1000, 0) (483, 0) (0, 1000) (0, 125) (0, 0) (1000, 0) (161, 0) (0, 0) (0, 1000)
      (36, 0) (0, 0) 4 2187000000 1 1000 3000000
      [[534320312500, 3132667375000, 5949127513500, 4648335988000, 1297543359784], [1642458984375, 9585394781250, 18131045380875, 14112923379204, 3924780097908], [1757314875000, 10091386215750, 18917110273644, 14631294945558, 4048225149720], [639368875000, 3597008488000, 6669201618951, 5120447631718, 1408876282903]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 2103156), (29243739, 0), (0, 27638244), (0, 65049000), (0, 7551000)], [(0, 4068000), (28095000, 0), (0, 316758000), (527898000, 0), (9000000, 0)], [(0, 0), (82399000, 0), (0, 100399000), (18000000, 0)], [(0, 0), (0, 41000000), (41000000, 0)]] P y = (3000000 : ℝ) * (41*P^3*y^2/3 - 41*P^3*y/3 + 6*P^2*y^3 - 100399*P^2*y^2/3000 + 82399*P^2*y/3000 + 3*P*y^4 + 87983*P*y^3/500 - 52793*P*y^2/500 + 1873*P*y/200 - 339*P/250 - 2517*y^4/1000 - 21683*y^3/1000 - 2303187*y^2/250000 + 9747913*y/1000000 - 175263/250000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km5_3_hi_comb {P y : ℝ}
    (hAlo : (3 / 8 : ℝ) ≤ P) (hAhi : P ≤ (483 / 1000 : ℝ))
    (hBlo : (1/8 : ℝ) ≤ y) (hBhi : y ≤ (161/1000 : ℝ)) :
    0 < (-651*P^4*y^2/80 + 189*P^4*y/20 - 21*P^4/16 - 279*P^3*y^3/40 + 20768567*P^3*y^2/240000 - 5165963*P^3*y/60000 + 104619*P^3/16000 - 279*P^2*y^4/16 + 1563081*P^2*y^3/40000 - 16211387*P^2*y^2/120000 + 28485103*P^2*y/240000 - 83721*P^2/16000 + 718881*P*y^4/16000 + 3257521*P*y^3/8000 - 672842333*P*y^2/2500000 + 168333221*P*y/5000000 - 10076997*P/2000000 - 254217*y^4/10000 - 1214369*y^3/80000 - 366125193*y^2/10000000 + 141659873*y/10000000 - 3034617/10000000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 9103851), (424979619, 0), (0, 1098375579), (0, 455388375), (0, 762651000)], [(0, 151154955), (1009999326, 0), (0, 8074107996), (12215703750, 0), (1347901875, 0)], [(0, 156976875), (3560637875, 0), (0, 4052846750), (1172310750, 0), (0, 523125000)], [(196160625, 0), (0, 2582981500), (2596070875, 0), (0, 209250000)], [(0, 39375000), (283500000, 0), (0, 244125000)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 9103851), (424979619, 0), (0, 1098375579), (0, 455388375), (0, 762651000)], [(0, 151154955), (1009999326, 0), (0, 8074107996), (12215703750, 0), (1347901875, 0)], [(0, 156976875), (3560637875, 0), (0, 4052846750), (1172310750, 0), (0, 523125000)], [(196160625, 0), (0, 2582981500), (2596070875, 0), (0, 209250000)], [(0, 39375000), (283500000, 0), (0, 244125000)]]
      (0, 375) (1000, 0) (483, 0) (0, 1000) (0, 125) (0, 0) (1000, 0) (161, 0) (0, 0) (0, 1000)
      (36, 0) (0, 0) 4 5668704000000000 1 1000 30000000
      [[223673685546875000, 1240957606250000000, 2219355294197812500, 1618530022735625000, 416435501875473500], [917994550707031250, 5178566993567750000, 9352071685878781125, 6875241722330950250, 1783657112219252435], [1471730027707031250, 8339593871601468750, 15129615444320638125, 11183863017851121072, 2921993773313325807], [1079017607202359375, 6083660699054666000, 11040535120922059377, 8186671985698104614, 2150708180224212902], [301564501127796875, 1681545840601945250, 3043506813442925133, 2259477506159635304, 595935680170142786]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 9103851), (424979619, 0), (0, 1098375579), (0, 455388375), (0, 762651000)], [(0, 151154955), (1009999326, 0), (0, 8074107996), (12215703750, 0), (1347901875, 0)], [(0, 156976875), (3560637875, 0), (0, 4052846750), (1172310750, 0), (0, 523125000)], [(196160625, 0), (0, 2582981500), (2596070875, 0), (0, 209250000)], [(0, 39375000), (283500000, 0), (0, 244125000)]] P y = (30000000 : ℝ) * (-651*P^4*y^2/80 + 189*P^4*y/20 - 21*P^4/16 - 279*P^3*y^3/40 + 20768567*P^3*y^2/240000 - 5165963*P^3*y/60000 + 104619*P^3/16000 - 279*P^2*y^4/16 + 1563081*P^2*y^3/40000 - 16211387*P^2*y^2/120000 + 28485103*P^2*y/240000 - 83721*P^2/16000 + 718881*P*y^4/16000 + 3257521*P*y^3/8000 - 672842333*P*y^2/2500000 + 168333221*P*y/5000000 - 10076997*P/2000000 - 254217*y^4/10000 - 1214369*y^3/80000 - 366125193*y^2/10000000 + 141659873*y/10000000 - 3034617/10000000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km4_1_hi_f11 {P y : ℝ}
    (hAlo : (89 / 250 : ℝ) ≤ P) (hAhi : P ≤ (1 / 2 : ℝ))
    (hBlo : (1/4 - P/4 : ℝ) ≤ y) (hBhi : y ≤ (161/1000 : ℝ)) :
    0 < (8*P^3*y^2/3 - 8*P^3*y/3 + 16*P^2*y^3/3 - 5678*P^2*y^2/375 + 1226*P^2*y/125 + 8*P*y^4/3 + 22048*P*y^3/125 - 15407*P*y^2/125 + 16399*P*y/750 - 226*P/125 - 1178*y^4/375 - 7469*y^3/375 - 101009*y^2/12500 + 2487971*y/300000 - 15707/25000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 188484), (2487971, 0), (0, 2424216), (0, 5975200), (0, 942400)], [(0, 542400), (6559600, 0), (0, 36976800), (52915200, 0), (800000, 0)], [(0, 0), (2942400, 0), (0, 4542400), (1600000, 0)], [(0, 0), (0, 800000), (800000, 0)]] P y := by
    by_cases hdeg : P = (89 / 250 : ℝ)
    · subst hdeg
      have hy_eq : y = (161 / 1000 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (89 / 250 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 188484), (2487971, 0), (0, 2424216), (0, 5975200), (0, 942400)], [(0, 542400), (6559600, 0), (0, 36976800), (52915200, 0), (800000, 0)], [(0, 0), (2942400, 0), (0, 4542400), (1600000, 0)], [(0, 0), (0, 800000), (800000, 0)]]
        (0, 89) (250, 0) (125, 0) (0, 250) (0, 250) (250, 0) (1000, 0) (161, 0) (0, 0) (0, 1000)
        (0, 89) (250, 0) 4 4199040000000 1 1000 300000
        [[5897463901449, 23589855605796, 35384783408694, 23589855605796, 5897463901449], [26994573901301, 110408191031636, 169257129687102, 115267981884500, 29424469327733], [48568766596250, 205678307590568, 324729591675132, 226699326963560, 59079276282746], [42419780966250, 189839917521000, 312022776316572, 224245883673000, 59643243911178], [17597310078125, 86304204432500, 149968085832750, 111520484958644, 30259216777805], [2649306640625, 15324581562500, 28802769903750, 22295801970500, 6168243723089]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 188484), (2487971, 0), (0, 2424216), (0, 5975200), (0, 942400)], [(0, 542400), (6559600, 0), (0, 36976800), (52915200, 0), (800000, 0)], [(0, 0), (2942400, 0), (0, 4542400), (1600000, 0)], [(0, 0), (0, 800000), (800000, 0)]] P y = (300000 : ℝ) * (8*P^3*y^2/3 - 8*P^3*y/3 + 16*P^2*y^3/3 - 5678*P^2*y^2/375 + 1226*P^2*y/125 + 8*P*y^4/3 + 22048*P*y^3/125 - 15407*P*y^2/125 + 16399*P*y/750 - 226*P/125 - 1178*y^4/375 - 7469*y^3/375 - 101009*y^2/12500 + 2487971*y/300000 - 15707/25000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km4_1_hi_comb {P y : ℝ}
    (hAlo : (89 / 250 : ℝ) ≤ P) (hAhi : P ≤ (1 / 2 : ℝ))
    (hBlo : (1/4 - P/4 : ℝ) ≤ y) (hBhi : y ≤ (161/1000 : ℝ)) :
    0 < (-217*P^4*y^2/40 + 63*P^4*y/10 - 7*P^4/8 - 31*P^3*y^3/5 + 2767439*P^3*y^2/60000 - 336223*P^3*y/7500 + 19623*P^3/4000 - 62*P^2*y^4/5 + 187277*P^2*y^3/7500 - 27637*P^2*y^2/375 + 1316743*P^2*y/20000 - 3767*P^2/800 + 140777*P*y^4/3750 + 263931*P*y^3/625 - 158313949*P*y^2/500000 + 22249333*P*y/375000 - 531859*P/100000 - 50654*y^4/1875 - 37639*y^3/3750 - 564243*y^2/15625 + 9351229*y/750000 - 168869/500000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 506607), (18702458, 0), (0, 54167328), (0, 15055600), (0, 40523200)], [(0, 7977885), (88997332, 0), (0, 474941847), (633434400, 0), (56310800, 0)], [(0, 7063125), (98755725, 0), (0, 110548000), (37455400, 0), (0, 18600000)], [(7358625, 0), (0, 67244600), (69185975, 0), (0, 9300000)], [(0, 1312500), (9450000, 0), (0, 8137500)]] P y := by
    by_cases hdeg : P = (89 / 250 : ℝ)
    · subst hdeg
      have hy_eq : y = (161 / 1000 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (89 / 250 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 506607), (18702458, 0), (0, 54167328), (0, 15055600), (0, 40523200)], [(0, 7977885), (88997332, 0), (0, 474941847), (633434400, 0), (56310800, 0)], [(0, 7063125), (98755725, 0), (0, 110548000), (37455400, 0), (0, 18600000)], [(7358625, 0), (0, 67244600), (69185975, 0), (0, 9300000)], [(0, 1312500), (9450000, 0), (0, 8137500)]]
        (0, 89) (250, 0) (125, 0) (0, 250) (0, 250) (250, 0) (1000, 0) (161, 0) (0, 0) (0, 1000)
        (0, 89) (250, 0) 4 226748160000000000 1 1000 1500000
        [[56166330322338127, 224665321289352508, 336997981934028762, 224665321289352508, 56166330322338127], [339947381007001998, 1363186541011355496, 2049875336992054500, 1369980574978050504, 343344397990349502], [839242326876673125, 3419307680976456996, 5204368088532631782, 3507782441642585076, 883479707209737165], [1073607891103992500, 4522425141364718000, 7046321976647106456, 4820772430901848496, 1223267704515467540], [742177466778515625, 3313862151561922500, 5357657810396319750, 3745850927199338916, 959873806576939833], [257771558261718750, 1269747036800625000, 2166421621793242500, 1558592368646565000, 404139320428706958], [33740301513671875, 197522755585937500, 363594582207656250, 271046684395187500, 71231578825508875]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 506607), (18702458, 0), (0, 54167328), (0, 15055600), (0, 40523200)], [(0, 7977885), (88997332, 0), (0, 474941847), (633434400, 0), (56310800, 0)], [(0, 7063125), (98755725, 0), (0, 110548000), (37455400, 0), (0, 18600000)], [(7358625, 0), (0, 67244600), (69185975, 0), (0, 9300000)], [(0, 1312500), (9450000, 0), (0, 8137500)]] P y = (1500000 : ℝ) * (-217*P^4*y^2/40 + 63*P^4*y/10 - 7*P^4/8 - 31*P^3*y^3/5 + 2767439*P^3*y^2/60000 - 336223*P^3*y/7500 + 19623*P^3/4000 - 62*P^2*y^4/5 + 187277*P^2*y^3/7500 - 27637*P^2*y^2/375 + 1316743*P^2*y/20000 - 3767*P^2/800 + 140777*P*y^4/3750 + 263931*P*y^3/625 - 158313949*P*y^2/500000 + 22249333*P*y/375000 - 531859*P/100000 - 50654*y^4/1875 - 37639*y^3/3750 - 564243*y^2/15625 + 9351229*y/750000 - 168869/500000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km4_2_lo_f11 {P y : ℝ}
    (hAlo : (1 / 2 : ℝ) ≤ P) (hAhi : P ≤ (161 / 250 : ℝ))
    (hBlo : (1/4 - P/4 : ℝ) ≤ y) (hBhi : y ≤ (1/8 : ℝ)) :
    0 < (48*P^3*y - 8*P^3 + 32*P^2*y^2 - 50204*P^2*y/375 + 2678*P^2/125 + 16*P*y^3 - 30136*P*y^2/375 + 41162*P*y/375 - 5962*P/375 - 2356*y^3/125 + 18848*y^2/375 - 19543*y/750 + 518321/150000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(518321, 0), (0, 3908600), (7539200, 0), (0, 2827200)], [(0, 2384800), (16464800, 0), (0, 12054400), (2400000, 0)], [(3213600, 0), (0, 20081600), (4800000, 0)], [(0, 1200000), (7200000, 0)]] P y := by
    by_cases hdeg : P = (1 / 2 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 8 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (1 / 2 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(518321, 0), (0, 3908600), (7539200, 0), (0, 2827200)], [(0, 2384800), (16464800, 0), (0, 12054400), (2400000, 0)], [(3213600, 0), (0, 20081600), (4800000, 0)], [(0, 1200000), (7200000, 0)]]
        (0, 125) (250, 0) (161, 0) (0, 250) (0, 2) (2, 0) (8, 0) (1, 0) (0, 0) (0, 8)
        (0, 1) (2, 0) 3 116640000 1 1000 150000
        [[3041171875, 9123515625, 9123515625, 3041171875], [10582250000, 33759562500, 35772375000, 12595062500], [14132220750, 48086331750, 53965163250, 20011052250], [8962040248, 31956961764, 37339590144, 14339396500], [2324988119, 8408139417, 9969538557, 3882234875]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(518321, 0), (0, 3908600), (7539200, 0), (0, 2827200)], [(0, 2384800), (16464800, 0), (0, 12054400), (2400000, 0)], [(3213600, 0), (0, 20081600), (4800000, 0)], [(0, 1200000), (7200000, 0)]] P y = (150000 : ℝ) * (48*P^3*y - 8*P^3 + 32*P^2*y^2 - 50204*P^2*y/375 + 2678*P^2/125 + 16*P*y^3 - 30136*P*y^2/375 + 41162*P*y/375 - 5962*P/375 - 2356*y^3/125 + 18848*y^2/375 - 19543*y/750 + 518321/150000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km4_2_lo_comb {P y : ℝ}
    (hAlo : (1 / 2 : ℝ) ≤ P) (hAhi : P ≤ (161 / 250 : ℝ))
    (hBlo : (1/4 - P/4 : ℝ) ≤ y) (hBhi : y ≤ (1/8 : ℝ)) :
    0 < (-1407*P^4*y^2/10 + 217*P^4*y/5 - 133*P^4/40 - 804*P^3*y^3/5 + 164723*P^3*y^2/5000 + 53437*P^3*y/2500 - 74663*P^3/20000 - 1608*P^2*y^4/5 - 373111*P^2*y^3/625 + 1081552*P^2*y^2/625 - 8110939*P^2*y/15000 + 90129*P^2/2000 + 200778*P*y^4/625 + 552736*P*y^3/625 - 740717837*P*y^2/375000 + 107359097*P*y/187500 - 67356803*P/1500000 + 42408*y^4/625 - 325366*y^3/625 + 5483941*y^2/9375 - 28650107*y/187500 + 4340929/375000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(17363716, 0), (0, 229200856), (877430560, 0), (0, 780878400), (101779200, 0)], [(0, 67356803), (858872776, 0), (0, 2962871348), (1326566400, 0), (481867200, 0)], [(67596750, 0), (0, 811093900), (2595724800, 0), (0, 895466400), (0, 482400000)], [(0, 5599725), (32062200, 0), (49416900, 0), (0, 241200000)], [(0, 4987500), (65100000, 0), (0, 211050000)]] P y := by
    by_cases hdeg : P = (1 / 2 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 8 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (1 / 2 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(17363716, 0), (0, 229200856), (877430560, 0), (0, 780878400), (101779200, 0)], [(0, 67356803), (858872776, 0), (0, 2962871348), (1326566400, 0), (481867200, 0)], [(67596750, 0), (0, 811093900), (2595724800, 0), (0, 895466400), (0, 482400000)], [(0, 5599725), (32062200, 0), (49416900, 0), (0, 241200000)], [(0, 4987500), (65100000, 0), (0, 211050000)]]
        (0, 125) (250, 0) (161, 0) (0, 250) (0, 2) (2, 0) (8, 0) (1, 0) (0, 0) (0, 8)
        (0, 1) (2, 0) 4 56687040000000000 1 1000 1500000
        [[4803302001953125, 19213208007812500, 28819812011718750, 19213208007812500, 4803302001953125], [30478540253906250, 121288547109375000, 180994399804687500, 120037319296875000, 29852926347656250], [78132221565234375, 315814215627187500, 475928433783281250, 316943106945937500, 78696667224609375], [105057888885657500, 439285465454690000, 675913940275845000, 453886464919250000, 112200101212437500], [80204090550019875, 349693444830307500, 550608140067437250, 372007450938199500, 90898380364921875], [34176614323563642, 153553354706693784, 245073474312518124, 165215613121923000, 39538306264406250], [6570804146422801, 29401248406456852, 46622365797866622, 30975631446098500, 7192984233015625]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(17363716, 0), (0, 229200856), (877430560, 0), (0, 780878400), (101779200, 0)], [(0, 67356803), (858872776, 0), (0, 2962871348), (1326566400, 0), (481867200, 0)], [(67596750, 0), (0, 811093900), (2595724800, 0), (0, 895466400), (0, 482400000)], [(0, 5599725), (32062200, 0), (49416900, 0), (0, 241200000)], [(0, 4987500), (65100000, 0), (0, 211050000)]] P y = (1500000 : ℝ) * (-1407*P^4*y^2/10 + 217*P^4*y/5 - 133*P^4/40 - 804*P^3*y^3/5 + 164723*P^3*y^2/5000 + 53437*P^3*y/2500 - 74663*P^3/20000 - 1608*P^2*y^4/5 - 373111*P^2*y^3/625 + 1081552*P^2*y^2/625 - 8110939*P^2*y/15000 + 90129*P^2/2000 + 200778*P*y^4/625 + 552736*P*y^3/625 - 740717837*P*y^2/375000 + 107359097*P*y/187500 - 67356803*P/1500000 + 42408*y^4/625 - 325366*y^3/625 + 5483941*y^2/9375 - 28650107*y/187500 + 4340929/375000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km4_3_hi_f11 {P y : ℝ}
    (hAlo : (1 / 2 : ℝ) ≤ P) (hAhi : P ≤ (161 / 250 : ℝ))
    (hBlo : (1/8 : ℝ) ≤ y) (hBhi : y ≤ (161/1000 : ℝ)) :
    0 < (8*P^3*y^2 - 8*P^3*y + 16*P^2*y^3/3 - 10034*P^2*y^2/375 + 2678*P^2*y/125 + 8*P*y^4/3 + 22048*P*y^3/125 - 2891*P*y^2/25 + 10687*P*y/750 - 226*P/125 - 1178*y^4/375 - 7469*y^3/375 - 361927*y^2/37500 + 2959171*y/300000 - 15707/25000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 188484), (2959171, 0), (0, 2895416), (0, 5975200), (0, 942400)], [(0, 542400), (4274800, 0), (0, 34692000), (52915200, 0), (800000, 0)], [(0, 0), (6427200, 0), (0, 8027200), (1600000, 0)], [(0, 0), (0, 2400000), (2400000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 188484), (2959171, 0), (0, 2895416), (0, 5975200), (0, 942400)], [(0, 542400), (4274800, 0), (0, 34692000), (52915200, 0), (800000, 0)], [(0, 0), (6427200, 0), (0, 8027200), (1600000, 0)], [(0, 0), (0, 2400000), (2400000, 0)]]
      (0, 125) (250, 0) (161, 0) (0, 250) (0, 125) (0, 0) (1000, 0) (161, 0) (0, 0) (0, 1000)
      (36, 0) (0, 0) 4 3240000000 1 1000 300000
      [[2649306640625, 15324581562500, 28802769903750, 22295801970500, 6168243723089], [8324498046875, 47924243187500, 89735939501250, 69223103727212, 19086733006907], [9114860171875, 51622951223500, 95818351425522, 73478980698892, 20168557402243], [3385236765625, 18792124670500, 34518924016566, 26294930103268, 7182844162969]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 188484), (2959171, 0), (0, 2895416), (0, 5975200), (0, 942400)], [(0, 542400), (4274800, 0), (0, 34692000), (52915200, 0), (800000, 0)], [(0, 0), (6427200, 0), (0, 8027200), (1600000, 0)], [(0, 0), (0, 2400000), (2400000, 0)]] P y = (300000 : ℝ) * (8*P^3*y^2 - 8*P^3*y + 16*P^2*y^3/3 - 10034*P^2*y^2/375 + 2678*P^2*y/125 + 8*P*y^4/3 + 22048*P*y^3/125 - 2891*P*y^2/25 + 10687*P*y/750 - 226*P/125 - 1178*y^4/375 - 7469*y^3/375 - 361927*y^2/37500 + 2959171*y/300000 - 15707/25000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km4_3_hi_comb {P y : ℝ}
    (hAlo : (1 / 2 : ℝ) ≤ P) (hAhi : P ≤ (161 / 250 : ℝ))
    (hBlo : (1/8 : ℝ) ≤ y) (hBhi : y ≤ (161/1000 : ℝ)) :
    0 < (-217*P^4*y^2/40 + 63*P^4*y/10 - 7*P^4/8 - 31*P^3*y^3/5 + 1199813*P^3*y^2/20000 - 146741*P^3*y/2500 + 19623*P^3/4000 - 62*P^2*y^4/5 + 187277*P^2*y^3/7500 - 194813*P^2*y^2/1875 + 76831*P^2*y/800 - 3767*P^2/800 + 140777*P*y^4/3750 + 263931*P*y^3/625 - 148413149*P*y^2/500000 + 14823733*P*y/375000 - 531859*P/100000 - 50654*y^4/1875 - 37639*y^3/3750 - 1884154*y^2/46875 + 12414029*y/750000 - 168869/500000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 506607), (24828058, 0), (0, 60292928), (0, 15055600), (0, 40523200)], [(0, 7977885), (59294932, 0), (0, 445239447), (633434400, 0), (56310800, 0)], [(0, 7063125), (144058125, 0), (0, 155850400), (37455400, 0), (0, 18600000)], [(7358625, 0), (0, 88044600), (89985975, 0), (0, 9300000)], [(0, 1312500), (9450000, 0), (0, 8137500)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 506607), (24828058, 0), (0, 60292928), (0, 15055600), (0, 40523200)], [(0, 7977885), (59294932, 0), (0, 445239447), (633434400, 0), (56310800, 0)], [(0, 7063125), (144058125, 0), (0, 155850400), (37455400, 0), (0, 18600000)], [(7358625, 0), (0, 88044600), (89985975, 0), (0, 9300000)], [(0, 1312500), (9450000, 0), (0, 8137500)]]
      (0, 125) (250, 0) (161, 0) (0, 250) (0, 125) (0, 0) (1000, 0) (161, 0) (0, 0) (0, 1000)
      (36, 0) (0, 0) 4 174960000000000 1 1000 1500000
      [[33740301513671875, 197522755585937500, 363594582207656250, 271046684395187500, 71231578825508875], [142193006406250000, 840101416716250000, 1555475089053570000, 1165754106212158000, 308176467826381792], [234508168746093750, 1378117584164625000, 2551408822142446500, 1916719972140724584, 508905483615666294], [176535114588625000, 1021995521227402000, 1883900214134588544, 1415248863557325424, 376799861648694424], [50468077131109375, 286422260963393500, 524337856411200882, 393224945652949516, 104839178254438135]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 506607), (24828058, 0), (0, 60292928), (0, 15055600), (0, 40523200)], [(0, 7977885), (59294932, 0), (0, 445239447), (633434400, 0), (56310800, 0)], [(0, 7063125), (144058125, 0), (0, 155850400), (37455400, 0), (0, 18600000)], [(7358625, 0), (0, 88044600), (89985975, 0), (0, 9300000)], [(0, 1312500), (9450000, 0), (0, 8137500)]] P y = (1500000 : ℝ) * (-217*P^4*y^2/40 + 63*P^4*y/10 - 7*P^4/8 - 31*P^3*y^3/5 + 1199813*P^3*y^2/20000 - 146741*P^3*y/2500 + 19623*P^3/4000 - 62*P^2*y^4/5 + 187277*P^2*y^3/7500 - 194813*P^2*y^2/1875 + 76831*P^2*y/800 - 3767*P^2/800 + 140777*P*y^4/3750 + 263931*P*y^3/625 - 148413149*P*y^2/500000 + 14823733*P*y/375000 - 531859*P/100000 - 50654*y^4/1875 - 37639*y^3/3750 - 1884154*y^2/46875 + 12414029*y/750000 - 168869/500000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km3_1_hi_f11 {P y : ℝ}
    (hAlo : (517 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (5 / 8 : ℝ))
    (hBlo : (1/3 - P/3 : ℝ) ≤ y) (hBhi : y ≤ (161/1000 : ℝ)) :
    0 < (3*P^3*y^2 - 3*P^3*y + 6*P^2*y^3 - 17551*P^2*y^2/1000 + 11551*P^2*y/1000 + 3*P*y^4 + 86449*P*y^3/500 - 24419*P*y^2/200 + 42629*P*y/2000 - 1017*P/500 - 4551*y^4/1000 - 7871*y^3/500 - 1429557*y^2/125000 + 18585297*y/2000000 - 295947/500000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 1183788), (18585297, 0), (0, 22872912), (0, 31484000), (0, 9102000)], [(0, 4068000), (42629000, 0), (0, 244190000), (345796000, 0), (6000000, 0)], [(0, 0), (23102000, 0), (0, 35102000), (12000000, 0)], [(0, 0), (0, 6000000), (6000000, 0)]] P y := by
    by_cases hdeg : P = (517 / 1000 : ℝ)
    · subst hdeg
      have hy_eq : y = (161 / 1000 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (517 / 1000 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 1183788), (18585297, 0), (0, 22872912), (0, 31484000), (0, 9102000)], [(0, 4068000), (42629000, 0), (0, 244190000), (345796000, 0), (6000000, 0)], [(0, 0), (23102000, 0), (0, 35102000), (12000000, 0)], [(0, 0), (0, 6000000), (6000000, 0)]]
        (0, 517) (1000, 0) (625, 0) (0, 1000) (0, 1000) (1000, 0) (3000, 0) (483, 0) (0, 0) (0, 3000)
        (0, 517) (1000, 0) 4 153055008000000 1 1000 2000000
        [[6763446352750, 27053785411000, 40580678116500, 27053785411000, 6763446352750], [31513308400757, 128604333544028, 196733150227542, 133706533426028, 34064408341757], [57417463777000, 242230113928132, 381025719501396, 265030952326396, 68817882976132], [50548690531750, 225107468282500, 368188627239276, 263320876854052, 69691027365526], [21060654781250, 102653464188500, 177331922094000, 131108025068684, 35368807405934], [3179611328125, 18225697750000, 34016644281750, 26165352526000, 7194701027533]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 1183788), (18585297, 0), (0, 22872912), (0, 31484000), (0, 9102000)], [(0, 4068000), (42629000, 0), (0, 244190000), (345796000, 0), (6000000, 0)], [(0, 0), (23102000, 0), (0, 35102000), (12000000, 0)], [(0, 0), (0, 6000000), (6000000, 0)]] P y = (2000000 : ℝ) * (3*P^3*y^2 - 3*P^3*y + 6*P^2*y^3 - 17551*P^2*y^2/1000 + 11551*P^2*y/1000 + 3*P*y^4 + 86449*P*y^3/500 - 24419*P*y^2/200 + 42629*P*y/2000 - 1017*P/500 - 4551*y^4/1000 - 7871*y^3/500 - 1429557*y^2/125000 + 18585297*y/2000000 - 295947/500000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km3_1_hi_comb {P y : ℝ}
    (hAlo : (517 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (5 / 8 : ℝ))
    (hBlo : (1/3 - P/3 : ℝ) ≤ y) (hBhi : y ≤ (161/1000 : ℝ)) :
    0 < (-1953*P^4*y^2/400 + 567*P^4*y/100 - 63*P^4/80 - 279*P^3*y^3/40 + 18352701*P^3*y^2/400000 - 4351389*P^3*y/100000 + 368571*P^3/80000 - 837*P^2*y^4/80 + 1056243*P^2*y^3/40000 - 3416339*P^2*y^2/40000 + 5984293*P^2*y/80000 - 427101*P^2/80000 + 2973729*P*y^4/80000 + 16422511*P*y^3/40000 - 3004110929*P*y^2/10000000 + 237206737*P*y/5000000 - 2373771*P/500000 - 323121*y^4/10000 + 499139*y^3/80000 - 516137121*y^2/10000000 + 183726081*y/10000000 - 2803287/5000000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 5606574), (183726081, 0), (0, 516137121), (62392375, 0), (0, 323121000)], [(0, 47475420), (474413474, 0), (0, 3004110929), (4105627750, 0), (371716125, 0)], [(0, 53387625), (748036625, 0), (0, 854084750), (264060750, 0), (0, 104625000)], [(46071375, 0), (0, 435138900), (458817525, 0), (0, 69750000)], [(0, 7875000), (56700000, 0), (0, 48825000)]] P y := by
    by_cases hdeg : P = (517 / 1000 : ℝ)
    · subst hdeg
      have hy_eq : y = (161 / 1000 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (517 / 1000 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 5606574), (183726081, 0), (0, 516137121), (62392375, 0), (0, 323121000)], [(0, 47475420), (474413474, 0), (0, 3004110929), (4105627750, 0), (371716125, 0)], [(0, 53387625), (748036625, 0), (0, 854084750), (264060750, 0), (0, 104625000)], [(46071375, 0), (0, 435138900), (458817525, 0), (0, 69750000)], [(0, 7875000), (56700000, 0), (0, 48825000)]]
        (0, 517) (1000, 0) (625, 0) (0, 1000) (0, 1000) (1000, 0) (3000, 0) (483, 0) (0, 0) (0, 3000)
        (0, 517) (1000, 0) 4 991796451840000000000 1 1000 10000000
        [[3042157018818154750, 12168628075272619000, 18252942112908928500, 12168628075272619000, 3042157018818154750], [18109185953441808147, 72984387172432314588, 110298045796646094882, 74079673889762478588, 18656829312106890147], [43841170194044051625, 180323858252833198044, 276970731218533051632, 188334568454742715632, 47846525294998810419], [54892561208799638750, 234393165119727011000, 369697317897021558357, 255847892835549608714, 65651178849455422607], [37080220499700000000, 168551281338774090000, 276470051649624466875, 195809479232647412670, 50810321605916415795], [12554655593349609375, 63308588022282187500, 109758452620252123125, 80026827341606441250, 21022003395836283210], [1592850943603515625, 9642364448710937500, 18060085952357578125, 13641718304255781250, 3631007637665215000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 5606574), (183726081, 0), (0, 516137121), (62392375, 0), (0, 323121000)], [(0, 47475420), (474413474, 0), (0, 3004110929), (4105627750, 0), (371716125, 0)], [(0, 53387625), (748036625, 0), (0, 854084750), (264060750, 0), (0, 104625000)], [(46071375, 0), (0, 435138900), (458817525, 0), (0, 69750000)], [(0, 7875000), (56700000, 0), (0, 48825000)]] P y = (10000000 : ℝ) * (-1953*P^4*y^2/400 + 567*P^4*y/100 - 63*P^4/80 - 279*P^3*y^3/40 + 18352701*P^3*y^2/400000 - 4351389*P^3*y/100000 + 368571*P^3/80000 - 837*P^2*y^4/80 + 1056243*P^2*y^3/40000 - 3416339*P^2*y^2/40000 + 5984293*P^2*y/80000 - 427101*P^2/80000 + 2973729*P*y^4/80000 + 16422511*P*y^3/40000 - 3004110929*P*y^2/10000000 + 237206737*P*y/5000000 - 2373771*P/500000 - 323121*y^4/10000 + 499139*y^3/80000 - 516137121*y^2/10000000 + 183726081*y/10000000 - 2803287/5000000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km3_2_lo_f11 {P y : ℝ}
    (hAlo : (5 / 8 : ℝ) ≤ P) (hAhi : P ≤ (161 / 200 : ℝ))
    (hBlo : (1/3 - P/3 : ℝ) ≤ y) (hBhi : y ≤ (1/8 : ℝ)) :
    0 < (186*P^3*y/5 - 31*P^3/5 + 36*P^2*y^2 - 321081*P^2*y/2500 + 102027*P^2/5000 + 18*P*y^3 - 24903*P*y^2/250 + 32931*P*y/250 - 473*P/25 - 13653*y^3/500 + 13653*y^2/200 - 79113*y/2000 + 5226197/1000000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(5226197, 0), (0, 39556500), (68265000, 0), (0, 27306000)], [(0, 18920000), (131724000, 0), (0, 99612000), (18000000, 0)], [(20405400, 0), (0, 128432400), (36000000, 0)], [(0, 6200000), (37200000, 0)]] P y := by
    by_cases hdeg : P = (5 / 8 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 8 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (5 / 8 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(5226197, 0), (0, 39556500), (68265000, 0), (0, 27306000)], [(0, 18920000), (131724000, 0), (0, 99612000), (18000000, 0)], [(20405400, 0), (0, 128432400), (36000000, 0)], [(0, 6200000), (37200000, 0)]]
        (0, 125) (200, 0) (161, 0) (0, 200) (0, 8) (8, 0) (24, 0) (3, 0) (0, 0) (0, 24)
        (0, 5) (8, 0) 3 699840 1 1000 1000000
        [[145889375, 437668125, 437668125, 145889375], [461091875, 1532000625, 1680725625, 609816875], [547259475, 2054662425, 2488619925, 981216975], [319799369, 1320258723, 1714678719, 712774325], [83776634, 350830878, 463692534, 195484850]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(5226197, 0), (0, 39556500), (68265000, 0), (0, 27306000)], [(0, 18920000), (131724000, 0), (0, 99612000), (18000000, 0)], [(20405400, 0), (0, 128432400), (36000000, 0)], [(0, 6200000), (37200000, 0)]] P y = (1000000 : ℝ) * (186*P^3*y/5 - 31*P^3/5 + 36*P^2*y^2 - 321081*P^2*y/2500 + 102027*P^2/5000 + 18*P*y^3 - 24903*P*y^2/250 + 32931*P*y/250 - 473*P/25 - 13653*y^3/500 + 13653*y^2/200 - 79113*y/2000 + 5226197/1000000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d7_km3_2_lo_comb {P y : ℝ}
    (hAlo : (5 / 8 : ℝ) ≤ P) (hAhi : P ≤ (161 / 200 : ℝ))
    (hBlo : (1/3 - P/3 : ℝ) ≤ y) (hBhi : y ≤ (1/8 : ℝ)) :
    0 < (-12663*P^4*y^2/100 + 1953*P^4*y/50 - 1197*P^4/400 - 1809*P^3*y^3/10 + 16527771*P^3*y^2/100000 - 1116951*P^3*y/50000 - 12151*P^3/400000 - 5427*P^2*y^4/20 - 6381747*P^2*y^3/10000 + 9568899*P^2*y^2/6250 - 94807971*P^2*y/200000 + 3964209*P^2/100000 + 5856759*P*y^4/20000 + 5508477*P*y^3/5000 - 22093668711*P*y^2/10000000 + 3177482091*P*y/5000000 - 249355823*P/5000000 + 450549*y^4/2500 - 15494067*y^3/20000 + 798912657*y^2/1000000 - 257168499*y/1250000 + 77723231/5000000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(155446462, 0), (0, 2057347992), (7989126570, 0), (0, 7747033500), (1802196000, 0)], [(0, 498711646), (6354964182, 0), (0, 22093668711), (11016954000, 0), (2928379500, 0)], [(396420900, 0), (0, 4740398550), (15310238400, 0), (0, 6381747000), (0, 2713500000)], [(0, 303775), (0, 223390200), (1652777100, 0), (0, 1809000000)], [(0, 29925000), (390600000, 0), (0, 1266300000)]] P y := by
    by_cases hdeg : P = (5 / 8 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 8 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (5 / 8 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(155446462, 0), (0, 2057347992), (7989126570, 0), (0, 7747033500), (1802196000, 0)], [(0, 498711646), (6354964182, 0), (0, 22093668711), (11016954000, 0), (2928379500, 0)], [(396420900, 0), (0, 4740398550), (15310238400, 0), (0, 6381747000), (0, 2713500000)], [(0, 303775), (0, 223390200), (1652777100, 0), (0, 1809000000)], [(0, 29925000), (390600000, 0), (0, 1266300000)]]
        (0, 125) (200, 0) (161, 0) (0, 200) (0, 8) (8, 0) (24, 0) (3, 0) (0, 0) (0, 24)
        (0, 5) (8, 0) 4 108839116800000 1 1000 10000000
        [[72601757421875, 290407029687500, 435610544531250, 290407029687500, 72601757421875], [447835000828125, 1799946841687500, 2712830520093750, 1817160518437500, 456441839203125], [1017996984255000, 4420283799090000, 7006910853493125, 4824958246736250, 1220334208078125], [1090950648789850, 5632367850422200, 9785565516331725, 7010725085031250, 1766576770331875], [616596594010275, 4136405222657100, 7961069448439875, 5892664449917550, 1453070592142500], [230071881893241, 1798144644766332, 3639596662848321, 2709393092171850, 641149054117500], [61479890303426, 382998674400152, 734162576813706, 529248969299300, 118161106010000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(155446462, 0), (0, 2057347992), (7989126570, 0), (0, 7747033500), (1802196000, 0)], [(0, 498711646), (6354964182, 0), (0, 22093668711), (11016954000, 0), (2928379500, 0)], [(396420900, 0), (0, 4740398550), (15310238400, 0), (0, 6381747000), (0, 2713500000)], [(0, 303775), (0, 223390200), (1652777100, 0), (0, 1809000000)], [(0, 29925000), (390600000, 0), (0, 1266300000)]] P y = (10000000 : ℝ) * (-12663*P^4*y^2/100 + 1953*P^4*y/50 - 1197*P^4/400 - 1809*P^3*y^3/10 + 16527771*P^3*y^2/100000 - 1116951*P^3*y/50000 - 12151*P^3/400000 - 5427*P^2*y^4/20 - 6381747*P^2*y^3/10000 + 9568899*P^2*y^2/6250 - 94807971*P^2*y/200000 + 3964209*P^2/100000 + 5856759*P*y^4/20000 + 5508477*P*y^3/5000 - 22093668711*P*y^2/10000000 + 3177482091*P*y/5000000 - 249355823*P/5000000 + 450549*y^4/2500 - 15494067*y^3/20000 + 798912657*y^2/1000000 - 257168499*y/1250000 + 77723231/5000000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

end MathStudio.PS1D_Wave3B_Certs
