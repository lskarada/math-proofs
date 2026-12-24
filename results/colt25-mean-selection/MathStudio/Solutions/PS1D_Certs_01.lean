import MathStudio.Solutions.PS1D_PolyReflect
import Mathlib.Tactic.NormNum

namespace MathStudio.PS1D_Wave3B_Certs

lemma cert_t2_R1_f11 {P y : ℝ}
    (hAlo : (1 / 7 : ℝ) ≤ P) (hAhi : P ≤ (6 / 7 : ℝ))
    (hBlo : (0 : ℝ) ≤ y) (hBhi : y ≤ (1/7 : ℝ)) :
    0 < (-28*P*y^2 + 22*P*y/5 - 6*y^2 + 33*y/35 + 4/7 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(20, 0), (33, 0), (0, 210)], [(0, 0), (154, 0), (0, 980)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(20, 0), (33, 0), (0, 210)], [(0, 0), (154, 0), (0, 980)]]
      (0, 1) (7, 0) (6, 0) (0, 7) (0, 0) (0, 0) (7, 0) (1, 0) (0, 0) (0, 7)
      (1, 0) (0, 0) 2 7 1 1000 35
      [[27951, 66902, 28951], [27951, 88902, 30951]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(20, 0), (33, 0), (0, 210)], [(0, 0), (154, 0), (0, 980)]] P y = (35 : ℝ) * (-28*P*y^2 + 22*P*y/5 - 6*y^2 + 33*y/35 + 4/7 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_t2_R1_comb {P y : ℝ}
    (hAlo : (1 / 7 : ℝ) ≤ P) (hAhi : P ≤ (6 / 7 : ℝ))
    (hBlo : (0 : ℝ) ≤ y) (hBhi : y ≤ (1/7 : ℝ)) :
    0 < (-44*P*y^2/3 - 974*P*y/525 - 22*y^2/7 - 487*y/1225 + 76/105 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(2660, 0), (0, 1461), (0, 11550)], [(0, 0), (0, 6818), (0, 53900)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(2660, 0), (0, 1461), (0, 11550)], [(0, 0), (0, 6818), (0, 53900)]]
      (0, 1) (7, 0) (6, 0) (0, 7) (0, 0) (0, 0) (7, 0) (1, 0) (0, 0) (0, 7)
      (1, 0) (0, 0) 2 7 5 1000 3675
      [[743771, 1390142, 536371], [743771, 1195342, 121571]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(2660, 0), (0, 1461), (0, 11550)], [(0, 0), (0, 6818), (0, 53900)]] P y = (3675 : ℝ) * (-44*P*y^2/3 - 974*P*y/525 - 22*y^2/7 - 487*y/1225 + 76/105 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_t2_R2_f11 {P y : ℝ}
    (hAlo : (6 / 7 : ℝ) ≤ P) (hAhi : P ≤ (1 : ℝ))
    (hBlo : (0 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (-28*P*y^2 + 22*P*y/5 - 6*y^2 + 33*y/35 + 4/7 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(20, 0), (33, 0), (0, 210)], [(0, 0), (154, 0), (0, 980)]] P y := by
    by_cases hdeg : P = (1 : ℝ)
    · subst hdeg
      have hy_eq : y = (0 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (1 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(20, 0), (33, 0), (0, 210)], [(0, 0), (154, 0), (0, 980)]]
        (0, 6) (7, 0) (7, 0) (0, 7) (0, 0) (0, 0) (1, 0) (1, 0) (0, 1) (0, 1)
        (1, 0) (0, 1) 2 7 5 1000 35
        [[27951, 88902, 30951], [83853, 238106, 120253], [83853, 205106, 121253], [27951, 55902, 27951]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(20, 0), (33, 0), (0, 210)], [(0, 0), (154, 0), (0, 980)]] P y = (35 : ℝ) * (-28*P*y^2 + 22*P*y/5 - 6*y^2 + 33*y/35 + 4/7 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_t2_R2_comb {P y : ℝ}
    (hAlo : (6 / 7 : ℝ) ≤ P) (hAhi : P ≤ (1 : ℝ))
    (hBlo : (0 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (-44*P*y^2/3 - 974*P*y/525 - 22*y^2/7 - 487*y/1225 + 76/105 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(2660, 0), (0, 1461), (0, 11550)], [(0, 0), (0, 6818), (0, 53900)]] P y := by
    by_cases hdeg : P = (1 : ℝ)
    · subst hdeg
      have hy_eq : y = (0 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (1 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(2660, 0), (0, 1461), (0, 11550)], [(0, 0), (0, 6818), (0, 53900)]]
        (0, 6) (7, 0) (7, 0) (0, 7) (0, 0) (0, 0) (1, 0) (1, 0) (0, 1) (0, 1)
        (1, 0) (0, 1) 2 7 25 1000 3675
        [[743771, 1195342, 121571], [2231313, 3839266, 1233953], [2231313, 4131466, 1900153], [743771, 1487542, 743771]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(2660, 0), (0, 1461), (0, 11550)], [(0, 0), (0, 6818), (0, 53900)]] P y = (3675 : ℝ) * (-44*P*y^2/3 - 974*P*y/525 - 22*y^2/7 - 487*y/1225 + 76/105 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_t3_R1_f11 {P y : ℝ}
    (hAlo : (151 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (849 / 1000 : ℝ))
    (hBlo : (1/11 - P/11 : ℝ) ≤ y) (hBhi : y ≤ (151/1000 : ℝ)) :
    0 < (2*P^2/5 - 486*P*y^3/5 + 24807*P*y^2/2500 + 4923*P*y/1250 - 4*P/25 - 57537*y^3/2500 + 29140413*y^2/2500000 + 1165657*y/1250000 + 379619/2500000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(379619, 0), (2331314, 0), (29140413, 0), (0, 57537000)], [(0, 400000), (9846000, 0), (24807000, 0), (0, 243000000)], [(1000000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(379619, 0), (2331314, 0), (29140413, 0), (0, 57537000)], [(0, 400000), (9846000, 0), (24807000, 0), (0, 243000000)], [(1000000, 0)]]
      (0, 151) (1000, 0) (849, 0) (0, 1000) (0, 1000) (1000, 0) (11000, 0) (1661, 0) (0, 0) (0, 11000)
      (661, 0) (1000, 0) 3 78984114691724000 1 1000 2500000
      [[261802657411925, 962519742838885, 1159699498635755, 446370026229435], [1057077501842600, 4157432350680323, 5251116026089054, 2045084285560723], [1639818934011593, 6963762239353161, 9270953296669647, 3619149830305559], [1134207496627314, 5225561040233677, 7427356509615152, 2888526908846689], [304083497106568, 1456711408721954, 2247819740398804, 868091337872418]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(379619, 0), (2331314, 0), (29140413, 0), (0, 57537000)], [(0, 400000), (9846000, 0), (24807000, 0), (0, 243000000)], [(1000000, 0)]] P y = (2500000 : ℝ) * (2*P^2/5 - 486*P*y^3/5 + 24807*P*y^2/2500 + 4923*P*y/1250 - 4*P/25 - 57537*y^3/2500 + 29140413*y^2/2500000 + 1165657*y/1250000 + 379619/2500000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_t3_R1_comb {P y : ℝ}
    (hAlo : (151 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (849 / 1000 : ℝ))
    (hBlo : (1/11 - P/11 : ℝ) ≤ y) (hBhi : y ≤ (151/1000 : ℝ)) :
    0 < (-3*P^3/100 + 86923*P^2/100000 - 1944*P*y^3/25 + 95103*P*y^2/12500 - 2529*P*y/3125 - 38*P/125 - 57537*y^3/3125 + 131580777*y^2/12500000 - 598811*y/3125000 + 7212761/25000000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(7212761, 0), (0, 4790488), (263161554, 0), (0, 460296000)], [(0, 7600000), (0, 20232000), (190206000, 0), (0, 1944000000)], [(21730750, 0)], [(0, 750000)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(7212761, 0), (0, 4790488), (263161554, 0), (0, 460296000)], [(0, 7600000), (0, 20232000), (190206000, 0), (0, 1944000000)], [(21730750, 0)], [(0, 750000)]]
      (0, 151) (1000, 0) (849, 0) (0, 1000) (0, 1000) (1000, 0) (11000, 0) (1661, 0) (0, 0) (0, 11000)
      (661, 0) (1000, 0) 3 19746028672931000 1 1000 25000000
      [[608906566924475, 1972492504965895, 2171452891003385, 782642179003245], [2170330683890075, 7018168185842396, 7812346588787983, 2753155303454446], [3858184878742061, 12133942977034197, 13362053143986294, 4430574723649118], [3575041077549753, 10878280636860604, 11909226847063304, 3711035173428253], [1307120495893636, 3790013340702908, 4188067400861608, 1250973574230336]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(7212761, 0), (0, 4790488), (263161554, 0), (0, 460296000)], [(0, 7600000), (0, 20232000), (190206000, 0), (0, 1944000000)], [(21730750, 0)], [(0, 750000)]] P y = (25000000 : ℝ) * (-3*P^3/100 + 86923*P^2/100000 - 1944*P*y^3/25 + 95103*P*y^2/12500 - 2529*P*y/3125 - 38*P/125 - 57537*y^3/3125 + 131580777*y^2/12500000 - 598811*y/3125000 + 7212761/25000000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_t3_R2_f11 {P y : ℝ}
    (hAlo : (849 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (1 : ℝ))
    (hBlo : (1/11 - P/11 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (2*P^2/5 - 486*P*y^3/5 + 24807*P*y^2/2500 + 4923*P*y/1250 - 4*P/25 - 57537*y^3/2500 + 29140413*y^2/2500000 + 1165657*y/1250000 + 379619/2500000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(379619, 0), (2331314, 0), (29140413, 0), (0, 57537000)], [(0, 400000), (9846000, 0), (24807000, 0), (0, 243000000)], [(1000000, 0)]] P y := by
    by_cases hdeg : P = (1 : ℝ)
    · subst hdeg
      have hy_eq : y = (0 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (1 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(379619, 0), (2331314, 0), (29140413, 0), (0, 57537000)], [(0, 400000), (9846000, 0), (24807000, 0), (0, 243000000)], [(1000000, 0)]]
        (0, 849) (1000, 0) (1000, 0) (0, 1000) (0, 1) (1, 0) (11, 0) (11, 0) (0, 11) (0, 11)
        (10, 0) (0, 10) 3 691967734931000 1 1000 2500000
        [[1216333988426272, 5826845634887816, 8991278961595216, 3472365351489672], [4936402430849172, 21432063808384086, 30356670781200456, 12826275238978542], [7522753045717943, 29241978990352689, 37268759303745849, 15549533359111103], [5103103660094000, 17534228021222000, 19759145062162000, 7328020701034000], [1300545389000000, 3901636167000000, 3901636167000000, 1300545389000000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(379619, 0), (2331314, 0), (29140413, 0), (0, 57537000)], [(0, 400000), (9846000, 0), (24807000, 0), (0, 243000000)], [(1000000, 0)]] P y = (2500000 : ℝ) * (2*P^2/5 - 486*P*y^3/5 + 24807*P*y^2/2500 + 4923*P*y/1250 - 4*P/25 - 57537*y^3/2500 + 29140413*y^2/2500000 + 1165657*y/1250000 + 379619/2500000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_t3_R2_comb {P y : ℝ}
    (hAlo : (849 / 1000 : ℝ) ≤ P) (hAhi : P ≤ (1 : ℝ))
    (hBlo : (1/11 - P/11 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (-3*P^3/100 + 86923*P^2/100000 - 1944*P*y^3/25 + 95103*P*y^2/12500 - 2529*P*y/3125 - 38*P/125 - 57537*y^3/3125 + 131580777*y^2/12500000 - 598811*y/3125000 + 7212761/25000000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(7212761, 0), (0, 4790488), (263161554, 0), (0, 460296000)], [(0, 7600000), (0, 20232000), (190206000, 0), (0, 1944000000)], [(21730750, 0)], [(0, 750000)]] P y := by
    by_cases hdeg : P = (1 : ℝ)
    · subst hdeg
      have hy_eq : y = (0 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (1 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(7212761, 0), (0, 4790488), (263161554, 0), (0, 460296000)], [(0, 7600000), (0, 20232000), (190206000, 0), (0, 1944000000)], [(21730750, 0)], [(0, 750000)]]
        (0, 849) (1000, 0) (1000, 0) (0, 1000) (0, 1) (1, 0) (11, 0) (11, 0) (0, 11) (0, 11)
        (10, 0) (0, 10) 3 86495966866375 1 1000 25000000
        [[2614240991787272, 7580026681405816, 8376134801723216, 2501947148460672], [11172349574053797, 32461644802609836, 33848515256847456, 11524485863604417], [17922935622374068, 52408406859747939, 52469376472202349, 17983905234828478], [12786786725531500, 37788877828784500, 37217395480974500, 12215304377721500], [3422086017625000, 10266258052875000, 10266258052875000, 3422086017625000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(7212761, 0), (0, 4790488), (263161554, 0), (0, 460296000)], [(0, 7600000), (0, 20232000), (190206000, 0), (0, 1944000000)], [(21730750, 0)], [(0, 750000)]] P y = (25000000 : ℝ) * (-3*P^3/100 + 86923*P^2/100000 - 1944*P*y^3/25 + 95103*P*y^2/12500 - 2529*P*y/3125 - 38*P/125 - 57537*y^3/3125 + 131580777*y^2/12500000 - 598811*y/3125000 + 7212761/25000000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d9_km1_lo_f11 {y : ℝ} (hlo : (0 : ℝ) ≤ y) (hhi : y ≤ (1 / 10 : ℝ)) :
    0 < 31*y^2/4 + 39*y/20 + 14851/50000 := by
  set u : ℝ := y - 0
  set v : ℝ := (1 / 10) - y
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hnn : 0 ≤ (31*y^2/4 + 39*y/20 + 14851/50000 - (1 / 1000)) * (1 / 100 : ℝ) := by
    have hid : (31*y^2/4 + 39*y/20 + 14851/50000 - (1 / 1000)) * (1 / 100 : ℝ) =
        (14801 / 50000 : ℝ) * v ^ 2 + (4919 / 6250 : ℝ) * v * u + (14213 / 25000 : ℝ) * u ^ 2 := by dsimp only [u, v]; ring
    rw [hid]; positivity
  have hsub : 0 ≤ 31*y^2/4 + 39*y/20 + 14851/50000 - (1 / 1000) := nonneg_of_mul_nonneg_left hnn (by norm_num)
  linarith

lemma cert_d9_km1_lo_comb {y : ℝ} (hlo : (0 : ℝ) ≤ y) (hhi : y ≤ (1 / 10 : ℝ)) :
    0 < -7*y^4/2 - 14623*y^3/375 + 448717*y^2/7500 - 396986*y/46875 + 17077/20000 := by
  set u : ℝ := y - 0
  set v : ℝ := (1 / 10) - y
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hnn : 0 ≤ (-7*y^4/2 - 14623*y^3/375 + 448717*y^2/7500 - 396986*y/46875 + 17077/20000 - (1 / 1000)) * (1 / 10000 : ℝ) := by
    have hid : (-7*y^4/2 - 14623*y^3/375 + 448717*y^2/7500 - 396986*y/46875 + 17077/20000 - (1 / 1000)) * (1 / 10000 : ℝ) =
        (17057 / 20000 : ℝ) * v ^ 4 + (4808431 / 1875000 : ℝ) * v ^ 3 * u + (5952523 / 1875000 : ℝ) * v ^ 2 * u ^ 2 + (1267671 / 625000 : ℝ) * v * u ^ 3 + (353057 / 625000 : ℝ) * u ^ 4 := by dsimp only [u, v]; ring
    rw [hid]; positivity
  have hsub : 0 ≤ -7*y^4/2 - 14623*y^3/375 + 448717*y^2/7500 - 396986*y/46875 + 17077/20000 - (1 / 1000) := nonneg_of_mul_nonneg_left hnn (by norm_num)
  linarith

lemma cert_d9_km1_hi_f11 {y : ℝ} (hlo : (1 / 10 : ℝ) ≤ y) (hhi : y ≤ (39 / 250 : ℝ)) :
    0 < -75*y^4 + 123*y^3 - 142307*y^2/2000 + 1468937*y/100000 - 18619/25000 := by
  set u : ℝ := y - (1 / 10)
  set v : ℝ := (39 / 250) - y
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hnn : 0 ≤ (-75*y^4 + 123*y^3 - 142307*y^2/2000 + 1468937*y/100000 - 18619/25000 - (1 / 1000)) * (2401 / 244140625 : ℝ) := by
    have hid : (-75*y^4 + 123*y^3 - 142307*y^2/2000 + 1468937*y/100000 - 18619/25000 - (1 / 1000)) * (2401 / 244140625 : ℝ) =
        (63571 / 500000 : ℝ) * v ^ 4 + (9051169 / 12500000 : ℝ) * v ^ 3 * u + (80493599 / 62500000 : ℝ) * v ^ 2 * u ^ 2 + (58025931 / 62500000 : ℝ) * v * u ^ 3 + (36989257 / 156250000 : ℝ) * u ^ 4 := by dsimp only [u, v]; ring
    rw [hid]; positivity
  have hsub : 0 ≤ -75*y^4 + 123*y^3 - 142307*y^2/2000 + 1468937*y/100000 - 18619/25000 - (1 / 1000) := nonneg_of_mul_nonneg_left hnn (by norm_num)
  linarith

lemma cert_d9_km1_hi_comb {y : ℝ} (hlo : (1 / 10 : ℝ) ≤ y) (hhi : y ≤ (39 / 250 : ℝ)) :
    0 < -7*y^5/12 - 88513*y^4/1000 + 373369*y^3/2500 - 129370867*y^2/1500000 + 3337087*y/200000 - 204809/250000 := by
  set u : ℝ := y - (1 / 10)
  set v : ℝ := (39 / 250) - y
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hnn : 0 ≤ (-7*y^5/12 - 88513*y^4/1000 + 373369*y^3/2500 - 129370867*y^2/1500000 + 3337087*y/200000 - 204809/250000 - (1 / 1000)) * (16807 / 30517578125 : ℝ) := by
    have hid : (-7*y^5/12 - 88513*y^4/1000 + 373369*y^3/2500 - 129370867*y^2/1500000 + 3337087*y/200000 - 204809/250000 - (1 / 1000)) * (16807 / 30517578125 : ℝ) =
        (1579069 / 12500000 : ℝ) * v ^ 5 + (259719857 / 312500000 : ℝ) * v ^ 4 * u + (14957194789 / 7812500000 : ℝ) * v ^ 3 * u ^ 2 + (239085540097 / 117187500000 : ℝ) * v ^ 2 * u ^ 3 + (502316230049 / 488281250000 : ℝ) * v * u ^ 4 + (48410551671 / 244140625000 : ℝ) * u ^ 5 := by dsimp only [u, v]; ring
    rw [hid]; positivity
  have hsub : 0 ≤ -7*y^5/12 - 88513*y^4/1000 + 373369*y^3/2500 - 129370867*y^2/1500000 + 3337087*y/200000 - 204809/250000 - (1 / 1000) := nonneg_of_mul_nonneg_left hnn (by norm_num)
  linarith

lemma cert_d9_R1_lo_f11 {P y : ℝ}
    (hAlo : (39 / 250 : ℝ) ≤ P) (hAhi : P ≤ (211 / 250 : ℝ))
    (hBlo : (1/9 - P/9 : ℝ) ≤ y) (hBhi : y ≤ (1/10 : ℝ)) :
    0 < (18*P^3*y/7 - 3*P^3/7 + 36*P^2*y^2/7 - 14019*P^2*y/875 + 4423*P^2/1750 + 18*P*y^3/7 - 19413*P*y^2/875 + 20403*P*y/875 - 2423*P/875 - 5769*y^3/875 + 5769*y^2/250 - 1301*y/175 + 111773/109375 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(223546, 0), (0, 1626250), (5047875, 0), (0, 1442250)], [(0, 605750), (5100750, 0), (0, 4853250), (562500, 0)], [(552875, 0), (0, 3504750), (1125000, 0)], [(0, 93750), (562500, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(223546, 0), (0, 1626250), (5047875, 0), (0, 1442250)], [(0, 605750), (5100750, 0), (0, 4853250), (562500, 0)], [(552875, 0), (0, 3504750), (1125000, 0)], [(0, 93750), (562500, 0)]]
      (0, 39) (250, 0) (211, 0) (0, 250) (0, 10) (10, 0) (90, 0) (9, 0) (0, 0) (0, 90)
      (0, 1) (10, 0) 3 4430766096000 1 1000 218750
      [[471335204557, 1409610344247, 1405986742503, 467709950925], [1592489636084, 4756684651164, 4757423146236, 1593161111700], [1723916483406, 5728291202826, 6448435316874, 2443138843950], [957895806708, 3647466563868, 4609878857532, 1915809513300], [299120119245, 1140218987895, 1441987686855, 598121830125]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(223546, 0), (0, 1626250), (5047875, 0), (0, 1442250)], [(0, 605750), (5100750, 0), (0, 4853250), (562500, 0)], [(552875, 0), (0, 3504750), (1125000, 0)], [(0, 93750), (562500, 0)]] P y = (218750 : ℝ) * (18*P^3*y/7 - 3*P^3/7 + 36*P^2*y^2/7 - 14019*P^2*y/875 + 4423*P^2/1750 + 18*P*y^3/7 - 19413*P*y^2/875 + 20403*P*y/875 - 2423*P/875 - 5769*y^3/875 + 5769*y^2/250 - 1301*y/175 + 111773/109375 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d9_R1_lo_comb {P y : ℝ}
    (hAlo : (39 / 250 : ℝ) ≤ P) (hAhi : P ≤ (211 / 250 : ℝ))
    (hBlo : (1/9 - P/9 : ℝ) ≤ y) (hBhi : y ≤ (1/10 : ℝ)) :
    0 < (261*P^3*y/70 - 87*P^3/140 + 459*P^2*y^2/70 - 112794*P^2*y/4375 + 144017*P^2/35000 + 963*P*y^3/140 + 17937*P*y^2/35000 + 886959*P*y/35000 - 64849*P/17500 - 617283*y^3/35000 + 2919*y^2/80 - 5604091*y/546875 + 423049/350000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(10576225, 0), (0, 89665456), (319265625, 0), (0, 154320750)], [(0, 32424500), (221739750, 0), (4484250, 0), (60187500, 0)], [(36004250, 0), (0, 225588000), (57375000, 0)], [(0, 5437500), (32625000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(10576225, 0), (0, 89665456), (319265625, 0), (0, 154320750)], [(0, 32424500), (221739750, 0), (4484250, 0), (60187500, 0)], [(36004250, 0), (0, 225588000), (57375000, 0)], [(0, 5437500), (32625000, 0)]]
      (0, 39) (250, 0) (211, 0) (0, 250) (0, 10) (10, 0) (90, 0) (9, 0) (0, 0) (0, 90)
      (0, 1) (10, 0) 3 1107691524000 1 1000 8750000
      [[4307534843864, 12891177903891, 12873500058006, 4289812809975], [11586789577918, 34775040583842, 35185488903522, 11995445127150], [8903097364062, 32613563280828, 41771348143398, 18036225320400], [8716835565666, 28061066752254, 35813477563614, 16348909172850], [6242504648490, 15476352079185, 15326180531460, 6018316169625]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(10576225, 0), (0, 89665456), (319265625, 0), (0, 154320750)], [(0, 32424500), (221739750, 0), (4484250, 0), (60187500, 0)], [(36004250, 0), (0, 225588000), (57375000, 0)], [(0, 5437500), (32625000, 0)]] P y = (8750000 : ℝ) * (261*P^3*y/70 - 87*P^3/140 + 459*P^2*y^2/70 - 112794*P^2*y/4375 + 144017*P^2/35000 + 963*P*y^3/140 + 17937*P*y^2/35000 + 886959*P*y/35000 - 64849*P/17500 - 617283*y^3/35000 + 2919*y^2/80 - 5604091*y/546875 + 423049/350000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d9_R1_hi_f11 {P y : ℝ}
    (hAlo : (39 / 250 : ℝ) ≤ P) (hAhi : P ≤ (211 / 250 : ℝ))
    (hBlo : (1/10 : ℝ) ≤ y) (hBhi : y ≤ (39/250 : ℝ)) :
    0 < (3*P^3*y^2/7 - 3*P^3*y/7 + 6*P^2*y^3/7 - 5923*P^2*y^2/1750 + 4423*P^2*y/1750 + 3*P*y^4/7 + 62077*P*y^3/875 - 89319*P*y^2/1750 + 7712*P*y/875 - 516*P/875 - 1923*y^4/1750 - 6071*y^3/875 - 10317*y^2/2500 + 334788*y/109375 - 15824/109375 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 63296), (1339152, 0), (0, 1805475), (0, 3035500), (0, 480750)], [(0, 258000), (3856000, 0), (0, 22329750), (31038500, 0), (187500, 0)], [(0, 0), (1105750, 0), (0, 1480750), (375000, 0)], [(0, 0), (0, 187500), (187500, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 63296), (1339152, 0), (0, 1805475), (0, 3035500), (0, 480750)], [(0, 258000), (3856000, 0), (0, 22329750), (31038500, 0), (187500, 0)], [(0, 0), (1105750, 0), (0, 1480750), (375000, 0)], [(0, 0), (0, 187500), (187500, 0)]]
      (0, 39) (250, 0) (211, 0) (0, 250) (0, 25) (0, 0) (250, 0) (39, 0) (0, 0) (0, 250)
      (14, 0) (0, 0) 4 19876750000 1 1000 437500
      [[161074825625, 853140085700, 1534089962076, 1154180601504, 312138554679], [386808264375, 2259105311600, 4166717258388, 3121456331956, 826989041985], [453557056875, 2689175689700, 4935905638196, 3651478691640, 951149563125], [206356728125, 1186657163000, 2143167781340, 1567774182500, 404894446875]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 63296), (1339152, 0), (0, 1805475), (0, 3035500), (0, 480750)], [(0, 258000), (3856000, 0), (0, 22329750), (31038500, 0), (187500, 0)], [(0, 0), (1105750, 0), (0, 1480750), (375000, 0)], [(0, 0), (0, 187500), (187500, 0)]] P y = (437500 : ℝ) * (3*P^3*y^2/7 - 3*P^3*y/7 + 6*P^2*y^3/7 - 5923*P^2*y^2/1750 + 4423*P^2*y/1750 + 3*P*y^4/7 + 62077*P*y^3/875 - 89319*P*y^2/1750 + 7712*P*y/875 - 516*P/875 - 1923*y^4/1750 - 6071*y^3/875 - 10317*y^2/2500 + 334788*y/109375 - 15824/109375 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d9_R1_hi_comb {P y : ℝ}
    (hAlo : (39 / 250 : ℝ) ≤ P) (hAhi : P ≤ (211 / 250 : ℝ))
    (hBlo : (1/10 : ℝ) ≤ y) (hBhi : y ≤ (39/250 : ℝ)) :
    0 < (87*P^3*y^2/140 - 87*P^3*y/140 + 153*P^2*y^3/140 - 182267*P^2*y^2/35000 + 144017*P^2*y/35000 + 321*P*y^4/280 + 714263*P*y^3/8750 - 2091221*P*y^2/35000 + 158121*P*y/17500 - 2838*P/4375 - 205761*y^4/70000 - 60749*y^3/14000 - 7732843*y^2/1250000 + 6040309*y/1750000 - 87032/546875 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 1392512), (30201545, 0), (0, 54129901), (0, 37968125), (0, 25720125)], [(0, 5676000), (79060500, 0), (0, 522805250), (714263000, 0), (10031250, 0)], [(0, 0), (36004250, 0), (0, 45566750), (9562500, 0)], [(0, 0), (0, 5437500), (5437500, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 1392512), (30201545, 0), (0, 54129901), (0, 37968125), (0, 25720125)], [(0, 5676000), (79060500, 0), (0, 522805250), (714263000, 0), (10031250, 0)], [(0, 0), (36004250, 0), (0, 45566750), (9562500, 0)], [(0, 0), (0, 5437500), (5437500, 0)]]
      (0, 39) (250, 0) (211, 0) (0, 250) (0, 25) (0, 0) (250, 0) (39, 0) (0, 0) (0, 250)
      (14, 0) (0, 0) 4 79507000000 1 1000 8750000
      [[11810189663125, 63121526538700, 112813648876166, 83679168292636, 22173144499709], [21086663120625, 134474822433100, 249018639701758, 180848183769276, 45207628515081], [28378220581875, 176540121207700, 319717411969386, 226590126806468, 55025601110091], [16611587884375, 93986642420500, 164939596120690, 115915373002020, 28348180137215]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 1392512), (30201545, 0), (0, 54129901), (0, 37968125), (0, 25720125)], [(0, 5676000), (79060500, 0), (0, 522805250), (714263000, 0), (10031250, 0)], [(0, 0), (36004250, 0), (0, 45566750), (9562500, 0)], [(0, 0), (0, 5437500), (5437500, 0)]] P y = (8750000 : ℝ) * (87*P^3*y^2/140 - 87*P^3*y/140 + 153*P^2*y^3/140 - 182267*P^2*y^2/35000 + 144017*P^2*y/35000 + 321*P*y^4/280 + 714263*P*y^3/8750 - 2091221*P*y^2/35000 + 158121*P*y/17500 - 2838*P/4375 - 205761*y^4/70000 - 60749*y^3/14000 - 7732843*y^2/1250000 + 6040309*y/1750000 - 87032/546875 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d9_R2_lo_f11 {P y : ℝ}
    (hAlo : (211 / 250 : ℝ) ≤ P) (hAhi : P ≤ (9 / 10 : ℝ))
    (hBlo : (1/9 - P/9 : ℝ) ≤ y) (hBhi : y ≤ (1/10 : ℝ)) :
    0 < (18*P^3*y/7 - 3*P^3/7 + 36*P^2*y^2/7 - 14019*P^2*y/875 + 4423*P^2/1750 + 18*P*y^3/7 - 19413*P*y^2/875 + 20403*P*y/875 - 2423*P/875 - 5769*y^3/875 + 5769*y^2/250 - 1301*y/175 + 111773/109375 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(223546, 0), (0, 1626250), (5047875, 0), (0, 1442250)], [(0, 605750), (5100750, 0), (0, 4853250), (562500, 0)], [(552875, 0), (0, 3504750), (1125000, 0)], [(0, 93750), (562500, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(223546, 0), (0, 1626250), (5047875, 0), (0, 1442250)], [(0, 605750), (5100750, 0), (0, 4853250), (562500, 0)], [(552875, 0), (0, 3504750), (1125000, 0)], [(0, 93750), (562500, 0)]]
      (0, 211) (250, 0) (225, 0) (0, 250) (0, 10) (10, 0) (90, 0) (9, 0) (0, 0) (0, 90)
      (0, 1) (10, 0) 3 194481000 1 1000 218750
      [[299120119245, 1140218987895, 1441987686855, 598121830125], [1215900159444, 4635223227324, 5862212412876, 2431286676900], [1857252685950, 7075136320650, 8943129927450, 3707013531150], [1263381432500, 4805650597500, 6067615297500, 2512621012500], [322906328125, 1225512984375, 1544706984375, 638772328125]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(223546, 0), (0, 1626250), (5047875, 0), (0, 1442250)], [(0, 605750), (5100750, 0), (0, 4853250), (562500, 0)], [(552875, 0), (0, 3504750), (1125000, 0)], [(0, 93750), (562500, 0)]] P y = (218750 : ℝ) * (18*P^3*y/7 - 3*P^3/7 + 36*P^2*y^2/7 - 14019*P^2*y/875 + 4423*P^2/1750 + 18*P*y^3/7 - 19413*P*y^2/875 + 20403*P*y/875 - 2423*P/875 - 5769*y^3/875 + 5769*y^2/250 - 1301*y/175 + 111773/109375 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d9_R2_lo_comb {P y : ℝ}
    (hAlo : (211 / 250 : ℝ) ≤ P) (hAhi : P ≤ (9 / 10 : ℝ))
    (hBlo : (1/9 - P/9 : ℝ) ≤ y) (hBhi : y ≤ (1/10 : ℝ)) :
    0 < (261*P^3*y/70 - 87*P^3/140 + 459*P^2*y^2/70 - 112794*P^2*y/4375 + 144017*P^2/35000 + 963*P*y^3/140 + 17937*P*y^2/35000 + 886959*P*y/35000 - 64849*P/17500 - 617283*y^3/35000 + 2919*y^2/80 - 5604091*y/546875 + 423049/350000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(10576225, 0), (0, 89665456), (319265625, 0), (0, 154320750)], [(0, 32424500), (221739750, 0), (4484250, 0), (60187500, 0)], [(36004250, 0), (0, 225588000), (57375000, 0)], [(0, 5437500), (32625000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(10576225, 0), (0, 89665456), (319265625, 0), (0, 154320750)], [(0, 32424500), (221739750, 0), (4484250, 0), (60187500, 0)], [(36004250, 0), (0, 225588000), (57375000, 0)], [(0, 5437500), (32625000, 0)]]
      (0, 211) (250, 0) (225, 0) (0, 250) (0, 10) (10, 0) (90, 0) (9, 0) (0, 0) (0, 90)
      (0, 1) (10, 0) 3 48620250 1 1000 8750000
      [[6242504648490, 15476352079185, 15326180531460, 6018316169625], [26292952096263, 64660180304547, 63379590869277, 24701991289425], [41557707969150, 101395972962525, 98355852741600, 38029861375425], [29209295533375, 70721221403625, 67878852967125, 26026530136875], [7701997681250, 18508995243750, 17576365443750, 6680343881250]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(10576225, 0), (0, 89665456), (319265625, 0), (0, 154320750)], [(0, 32424500), (221739750, 0), (4484250, 0), (60187500, 0)], [(36004250, 0), (0, 225588000), (57375000, 0)], [(0, 5437500), (32625000, 0)]] P y = (8750000 : ℝ) * (261*P^3*y/70 - 87*P^3/140 + 459*P^2*y^2/70 - 112794*P^2*y/4375 + 144017*P^2/35000 + 963*P*y^3/140 + 17937*P*y^2/35000 + 886959*P*y/35000 - 64849*P/17500 - 617283*y^3/35000 + 2919*y^2/80 - 5604091*y/546875 + 423049/350000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d9_R2_hi_f11 {P y : ℝ}
    (hAlo : (211 / 250 : ℝ) ≤ P) (hAhi : P ≤ (9 / 10 : ℝ))
    (hBlo : (1/10 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (3*P^3*y^2/7 - 3*P^3*y/7 + 6*P^2*y^3/7 - 5923*P^2*y^2/1750 + 4423*P^2*y/1750 + 3*P*y^4/7 + 62077*P*y^3/875 - 89319*P*y^2/1750 + 7712*P*y/875 - 516*P/875 - 1923*y^4/1750 - 6071*y^3/875 - 10317*y^2/2500 + 334788*y/109375 - 15824/109375 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 63296), (1339152, 0), (0, 1805475), (0, 3035500), (0, 480750)], [(0, 258000), (3856000, 0), (0, 22329750), (31038500, 0), (187500, 0)], [(0, 0), (1105750, 0), (0, 1480750), (375000, 0)], [(0, 0), (0, 187500), (187500, 0)]] P y := by
    by_cases hdeg : P = (9 / 10 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 10 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (9 / 10 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 63296), (1339152, 0), (0, 1805475), (0, 3035500), (0, 480750)], [(0, 258000), (3856000, 0), (0, 22329750), (31038500, 0), (187500, 0)], [(0, 0), (1105750, 0), (0, 1480750), (375000, 0)], [(0, 0), (0, 187500), (187500, 0)]]
        (0, 211) (250, 0) (225, 0) (0, 250) (0, 1) (0, 0) (10, 0) (10, 0) (0, 10) (0, 10)
        (9, 0) (0, 10) 4 2100875000 1 1000 437500
        [[206356728125, 1186657163000, 2143167781340, 1567774182500, 404894446875], [1045255639375, 5642934292350, 10111046739308, 7507499125250, 1994119053125], [2118109610000, 10691094701850, 18808137534600, 14032632980250, 3797480537500], [2146350698750, 10081895353750, 17178652323750, 12697021381250, 3453913712500], [1087611484375, 4728963718750, 7661222250000, 5485999281250, 1466129265625], [220471484375, 881885937500, 1322828906250, 881885937500, 220471484375]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 63296), (1339152, 0), (0, 1805475), (0, 3035500), (0, 480750)], [(0, 258000), (3856000, 0), (0, 22329750), (31038500, 0), (187500, 0)], [(0, 0), (1105750, 0), (0, 1480750), (375000, 0)], [(0, 0), (0, 187500), (187500, 0)]] P y = (437500 : ℝ) * (3*P^3*y^2/7 - 3*P^3*y/7 + 6*P^2*y^3/7 - 5923*P^2*y^2/1750 + 4423*P^2*y/1750 + 3*P*y^4/7 + 62077*P*y^3/875 - 89319*P*y^2/1750 + 7712*P*y/875 - 516*P/875 - 1923*y^4/1750 - 6071*y^3/875 - 10317*y^2/2500 + 334788*y/109375 - 15824/109375 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d9_R2_hi_comb {P y : ℝ}
    (hAlo : (211 / 250 : ℝ) ≤ P) (hAhi : P ≤ (9 / 10 : ℝ))
    (hBlo : (1/10 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (87*P^3*y^2/140 - 87*P^3*y/140 + 153*P^2*y^3/140 - 182267*P^2*y^2/35000 + 144017*P^2*y/35000 + 321*P*y^4/280 + 714263*P*y^3/8750 - 2091221*P*y^2/35000 + 158121*P*y/17500 - 2838*P/4375 - 205761*y^4/70000 - 60749*y^3/14000 - 7732843*y^2/1250000 + 6040309*y/1750000 - 87032/546875 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 1392512), (30201545, 0), (0, 54129901), (0, 37968125), (0, 25720125)], [(0, 5676000), (79060500, 0), (0, 522805250), (714263000, 0), (10031250, 0)], [(0, 0), (36004250, 0), (0, 45566750), (9562500, 0)], [(0, 0), (0, 5437500), (5437500, 0)]] P y := by
    by_cases hdeg : P = (9 / 10 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 10 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (9 / 10 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 1392512), (30201545, 0), (0, 54129901), (0, 37968125), (0, 25720125)], [(0, 5676000), (79060500, 0), (0, 522805250), (714263000, 0), (10031250, 0)], [(0, 0), (36004250, 0), (0, 45566750), (9562500, 0)], [(0, 0), (0, 5437500), (5437500, 0)]]
        (0, 211) (250, 0) (225, 0) (0, 250) (0, 1) (0, 0) (10, 0) (10, 0) (0, 10) (0, 10)
        (9, 0) (0, 10) 4 8403500000 1 1000 8750000
        [[16611587884375, 93986642420500, 164939596120690, 115915373002020, 28348180137215], [84804402230000, 450973603107600, 791031153236928, 571571472494224, 146706955175408], [173195575978750, 862852894029600, 1495306706770300, 1096499727592400, 290850338872950], [176874850555000, 822533094980000, 1387984147826000, 1015868412932000, 273542509531000], [90322642671875, 390469376637500, 629472273881250, 448826988537500, 119501448621875], [18450553750000, 73802215000000, 110703322500000, 73802215000000, 18450553750000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 1392512), (30201545, 0), (0, 54129901), (0, 37968125), (0, 25720125)], [(0, 5676000), (79060500, 0), (0, 522805250), (714263000, 0), (10031250, 0)], [(0, 0), (36004250, 0), (0, 45566750), (9562500, 0)], [(0, 0), (0, 5437500), (5437500, 0)]] P y = (8750000 : ℝ) * (87*P^3*y^2/140 - 87*P^3*y/140 + 153*P^2*y^3/140 - 182267*P^2*y^2/35000 + 144017*P^2*y/35000 + 321*P*y^4/280 + 714263*P*y^3/8750 - 2091221*P*y^2/35000 + 158121*P*y/17500 - 2838*P/4375 - 205761*y^4/70000 - 60749*y^3/14000 - 7732843*y^2/1250000 + 6040309*y/1750000 - 87032/546875 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d9_R3_lo_f11 {P y : ℝ}
    (hAlo : (9 / 10 : ℝ) ≤ P) (hAhi : P ≤ (1 : ℝ))
    (hBlo : (1/9 - P/9 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (18*P^3*y/7 - 3*P^3/7 + 36*P^2*y^2/7 - 14019*P^2*y/875 + 4423*P^2/1750 + 18*P*y^3/7 - 19413*P*y^2/875 + 20403*P*y/875 - 2423*P/875 - 5769*y^3/875 + 5769*y^2/250 - 1301*y/175 + 111773/109375 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(223546, 0), (0, 1626250), (5047875, 0), (0, 1442250)], [(0, 605750), (5100750, 0), (0, 4853250), (562500, 0)], [(552875, 0), (0, 3504750), (1125000, 0)], [(0, 93750), (562500, 0)]] P y := by
    by_cases hdeg : P = (1 : ℝ)
    · subst hdeg
      have hy_eq : y = (0 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (1 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(223546, 0), (0, 1626250), (5047875, 0), (0, 1442250)], [(0, 605750), (5100750, 0), (0, 4853250), (562500, 0)], [(552875, 0), (0, 3504750), (1125000, 0)], [(0, 93750), (562500, 0)]]
        (0, 9) (10, 0) (10, 0) (0, 10) (0, 1) (1, 0) (9, 0) (9, 0) (0, 9) (0, 9)
        (8, 0) (0, 8) 3 81 250 1000 218750
        [[20666005, 78432831, 98861247, 40881429], [85891892, 306259452, 362191068, 141623316], [134607474, 451290582, 502136982, 185453874], [94234716, 298032948, 313361748, 109563516], [24851529, 74554587, 74554587, 24851529]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(223546, 0), (0, 1626250), (5047875, 0), (0, 1442250)], [(0, 605750), (5100750, 0), (0, 4853250), (562500, 0)], [(552875, 0), (0, 3504750), (1125000, 0)], [(0, 93750), (562500, 0)]] P y = (218750 : ℝ) * (18*P^3*y/7 - 3*P^3/7 + 36*P^2*y^2/7 - 14019*P^2*y/875 + 4423*P^2/1750 + 18*P*y^3/7 - 19413*P*y^2/875 + 20403*P*y/875 - 2423*P/875 - 5769*y^3/875 + 5769*y^2/250 - 1301*y/175 + 111773/109375 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d9_R3_lo_comb {P y : ℝ}
    (hAlo : (9 / 10 : ℝ) ≤ P) (hAhi : P ≤ (1 : ℝ))
    (hBlo : (1/9 - P/9 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (261*P^3*y/70 - 87*P^3/140 + 459*P^2*y^2/70 - 112794*P^2*y/4375 + 144017*P^2/35000 + 963*P*y^3/140 + 17937*P*y^2/35000 + 886959*P*y/35000 - 64849*P/17500 - 617283*y^3/35000 + 2919*y^2/80 - 5604091*y/546875 + 423049/350000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(10576225, 0), (0, 89665456), (319265625, 0), (0, 154320750)], [(0, 32424500), (221739750, 0), (4484250, 0), (60187500, 0)], [(36004250, 0), (0, 225588000), (57375000, 0)], [(0, 5437500), (32625000, 0)]] P y := by
    by_cases hdeg : P = (1 : ℝ)
    · subst hdeg
      have hy_eq : y = (0 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (1 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(10576225, 0), (0, 89665456), (319265625, 0), (0, 154320750)], [(0, 32424500), (221739750, 0), (4484250, 0), (60187500, 0)], [(36004250, 0), (0, 225588000), (57375000, 0)], [(0, 5437500), (32625000, 0)]]
        (0, 9) (10, 0) (10, 0) (0, 10) (0, 1) (1, 0) (9, 0) (9, 0) (0, 9) (0, 9)
        (8, 0) (0, 8) 3 81 50 1000 8750000
        [[9858557032, 23691513912, 22497747768, 8550840168], [43088388566, 108962325786, 98223499314, 32242459374], [70692629451, 188888048961, 170576607969, 52381188459], [51573038292, 145951141212, 137183167548, 42805064628], [14109754500, 42329263500, 42329263500, 14109754500]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(10576225, 0), (0, 89665456), (319265625, 0), (0, 154320750)], [(0, 32424500), (221739750, 0), (4484250, 0), (60187500, 0)], [(36004250, 0), (0, 225588000), (57375000, 0)], [(0, 5437500), (32625000, 0)]] P y = (8750000 : ℝ) * (261*P^3*y/70 - 87*P^3/140 + 459*P^2*y^2/70 - 112794*P^2*y/4375 + 144017*P^2/35000 + 963*P*y^3/140 + 17937*P*y^2/35000 + 886959*P*y/35000 - 64849*P/17500 - 617283*y^3/35000 + 2919*y^2/80 - 5604091*y/546875 + 423049/350000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km1_lo_f11 {y : ℝ} (hlo : (0 : ℝ) ≤ y) (hhi : y ≤ (1 / 9 : ℝ)) :
    0 < 64*y^2/7 + 323*y/125 + 54633/437500 := by
  set u : ℝ := y - 0
  set v : ℝ := (1 / 9) - y
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hnn : 0 ≤ (64*y^2/7 + 323*y/125 + 54633/437500 - (1 / 1000)) * (1 / 81 : ℝ) := by
    have hid : (64*y^2/7 + 323*y/125 + 54633/437500 - (1 / 1000)) * (1 / 81 : ℝ) =
        (108391 / 875000 : ℝ) * v ^ 2 + (2106019 / 3937500 : ℝ) * v * u + (37128671 / 70875000 : ℝ) * u ^ 2 := by dsimp only [u, v]; ring
    rw [hid]; positivity
  have hsub : 0 ≤ 64*y^2/7 + 323*y/125 + 54633/437500 - (1 / 1000) := nonneg_of_mul_nonneg_left hnn (by norm_num)
  linarith

lemma cert_d8_km1_lo_comb {y : ℝ} (hlo : (0 : ℝ) ≤ y) (hhi : y ≤ (1 / 9 : ℝ)) :
    0 < -729*y^4/140 - 1723977*y^3/35000 + 1443667*y^2/17500 - 35135489*y/4375000 + 44862/78125 := by
  set u : ℝ := y - 0
  set v : ℝ := (1 / 9) - y
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hnn : 0 ≤ (-729*y^4/140 - 1723977*y^3/35000 + 1443667*y^2/17500 - 35135489*y/4375000 + 44862/78125 - (1 / 1000)) * (1 / 6561 : ℝ) := by
    have hid : (-729*y^4/140 - 1723977*y^3/35000 + 1443667*y^2/17500 - 35135489*y/4375000 + 44862/78125 - (1 / 1000)) * (1 / 6561 : ℝ) =
        (358271 / 625000 : ℝ) * v ^ 4 + (55148803 / 39375000 : ℝ) * v ^ 3 * u + (631096489 / 354375000 : ℝ) * v ^ 2 * u ^ 2 + (2808949 / 1771875 : ℝ) * v * u ^ 3 + (223611631 / 354375000 : ℝ) * u ^ 4 := by dsimp only [u, v]; ring
    rw [hid]; positivity
  have hsub : 0 ≤ -729*y^4/140 - 1723977*y^3/35000 + 1443667*y^2/17500 - 35135489*y/4375000 + 44862/78125 - (1 / 1000) := nonneg_of_mul_nonneg_left hnn (by norm_num)
  linarith

lemma cert_d8_km1_hi_f11 {y : ℝ} (hlo : (1 / 9 : ℝ) ≤ y) (hhi : y ≤ (79 / 500 : ℝ)) :
    0 < -108*y^4 + 467563*y^3/2625 - 411178319*y^2/3937500 + 88959859*y/3937500 - 141474/109375 := by
  set u : ℝ := y - (1 / 9)
  set v : ℝ := (79 / 500) - y
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hnn : 0 ≤ (-108*y^4 + 467563*y^3/2625 - 411178319*y^2/3937500 + 88959859*y/3937500 - 141474/109375 - (1 / 1000)) * (1982119441 / 410062500000000 : ℝ) := by
    have hid : (-108*y^4 + 467563*y^3/2625 - 411178319*y^2/3937500 + 88959859*y/3937500 - 141474/109375 - (1 / 1000)) * (1982119441 / 410062500000000 : ℝ) =
        (295682743 / 1913625000 : ℝ) * v ^ 4 + (416625997369 / 478406250000 : ℝ) * v ^ 3 * u + (17870288236543 / 11390625000000 : ℝ) * v ^ 2 * u ^ 2 + (10246781505017 / 8859375000000 : ℝ) * v * u ^ 3 + (33202940079 / 109375000000 : ℝ) * u ^ 4 := by dsimp only [u, v]; ring
    rw [hid]; positivity
  have hsub : 0 ≤ -108*y^4 + 467563*y^3/2625 - 411178319*y^2/3937500 + 88959859*y/3937500 - 141474/109375 - (1 / 1000) := nonneg_of_mul_nonneg_left hnn (by norm_num)
  linarith

lemma cert_d8_km1_hi_comb {y : ℝ} (hlo : (1 / 9 : ℝ) ≤ y) (hhi : y ≤ (79 / 500 : ℝ)) :
    0 < -243*y^5/280 - 901431*y^4/5000 + 31842679*y^3/105000 - 279365921*y^2/1575000 + 35952526*y/984375 - 1131792/546875 := by
  set u : ℝ := y - (1 / 9)
  set v : ℝ := (79 / 500) - y
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hnn : 0 ≤ (-243*y^5/280 - 901431*y^4/5000 + 31842679*y^3/105000 - 279365921*y^2/1575000 + 35952526*y/984375 - 1131792/546875 - (1 / 1000)) * (418227202051 / 1845281250000000000 : ℝ) := by
    have hid : (-243*y^5/280 - 901431*y^4/5000 + 31842679*y^3/105000 - 279365921*y^2/1575000 + 35952526*y/984375 - 1131792/546875 - (1 / 1000)) * (418227202051 / 1845281250000000000 : ℝ) =
        (1782159923 / 9568125000 : ℝ) * v ^ 5 + (610383138473 / 478406250000 : ℝ) * v ^ 4 * u + (145615399836721 / 47840625000000 : ℝ) * v ^ 3 * u ^ 2 + (10721616759062521 / 3189375000000000 : ℝ) * v ^ 2 * u ^ 3 + (78110887398578647 / 44296875000000000 : ℝ) * v * u ^ 4 + (88958825260101 / 250000000000000 : ℝ) * u ^ 5 := by dsimp only [u, v]; ring
    rw [hid]; positivity
  have hsub : 0 ≤ -243*y^5/280 - 901431*y^4/5000 + 31842679*y^3/105000 - 279365921*y^2/1575000 + 35952526*y/984375 - 1131792/546875 - (1 / 1000) := nonneg_of_mul_nonneg_left hnn (by norm_num)
  linarith

lemma cert_d8_km2_1_hi_f11 {P y : ℝ}
    (hAlo : (171 / 250 : ℝ) ≤ P) (hAhi : P ≤ (7 / 9 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (4*P^3*y^2 - 4*P^3*y + 8*P^2*y^3 - 1913*P^2*y^2/75 + 1313*P^2*y/75 + 4*P*y^4 + 5824*P*y^3/75 - 907*P*y^2/25 - 829*P*y/225 - 76*P/75 - 221*y^4/25 + 8197*y^3/750 - 9895577*y^2/375000 + 12908191*y/1125000 - 11989/46875 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 287736), (12908191, 0), (0, 29686731), (12295500, 0), (0, 9945000)], [(0, 1140000), (0, 4145000), (0, 40815000), (87360000, 0), (4500000, 0)], [(0, 0), (19695000, 0), (0, 28695000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]] P y := by
    by_cases hdeg : P = (171 / 250 : ℝ)
    · subst hdeg
      have hy_eq : y = (79 / 500 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (171 / 250 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 287736), (12908191, 0), (0, 29686731), (12295500, 0), (0, 9945000)], [(0, 1140000), (0, 4145000), (0, 40815000), (87360000, 0), (4500000, 0)], [(0, 0), (19695000, 0), (0, 28695000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]]
        (0, 1539) (2250, 0) (1750, 0) (0, 2250) (0, 250) (250, 0) (500, 0) (79, 0) (0, 0) (0, 500)
        (0, 171) (250, 0) 4 171499292041038187500 1 1000 1125000
        [[127346277591328653, 509385110365314612, 764077665547971918, 509385110365314612, 127346277591328653], [609382444506524505, 2465604117914989770, 3740517686705822280, 2521752797692773270, 637456784395416255], [1136044424058309000, 4719910909956673500, 7312389410840615694, 5009223788044446888, 1280700863102195694], [1019031432333392250, 4449211611773024250, 7128910856005331490, 4989352878990343980, 1290622202424644490], [430236307923375000, 2053680492284284500, 3462361848479967000, 2491168840500982500, 652237565167723653], [65213969187500000, 368164128735875000, 669403727975017250, 498672062227626750, 132205719041187255]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 287736), (12908191, 0), (0, 29686731), (12295500, 0), (0, 9945000)], [(0, 1140000), (0, 4145000), (0, 40815000), (87360000, 0), (4500000, 0)], [(0, 0), (19695000, 0), (0, 28695000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]] P y = (1125000 : ℝ) * (4*P^3*y^2 - 4*P^3*y + 8*P^2*y^3 - 1913*P^2*y^2/75 + 1313*P^2*y/75 + 4*P*y^4 + 5824*P*y^3/75 - 907*P*y^2/25 - 829*P*y/225 - 76*P/75 - 221*y^4/25 + 8197*y^3/750 - 9895577*y^2/375000 + 12908191*y/1125000 - 11989/46875 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km2_1_hi_comb {P y : ℝ}
    (hAlo : (171 / 250 : ℝ) ≤ P) (hAhi : P ≤ (7 / 9 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (52*P^3*y^2/7 - 52*P^3*y/7 + 73*P^2*y^3/5 - 25139*P^2*y^2/525 + 17474*P^2*y/525 + 41*P*y^4/5 + 184001*P*y^3/1500 - 6674*P*y^2/125 - 48479*P*y/4500 - 608*P/375 - 9061*y^4/500 + 10109*y^3/375 - 916771*y^2/18750 + 10990823*y/562500 - 95912/234375 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 8056608), (384678805, 0), (0, 962609550), (530722500, 0), (0, 356776875)], [(0, 31920000), (0, 212095625), (0, 1051155000), (2415013125, 0), (161437500, 0)], [(0, 0), (655275000, 0), (0, 942712500), (287437500, 0)], [(0, 0), (0, 146250000), (146250000, 0)]] P y := by
    by_cases hdeg : P = (171 / 250 : ℝ)
    · subst hdeg
      have hy_eq : y = (79 / 500 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (171 / 250 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 8056608), (384678805, 0), (0, 962609550), (530722500, 0), (0, 356776875)], [(0, 31920000), (0, 212095625), (0, 1051155000), (2415013125, 0), (161437500, 0)], [(0, 0), (655275000, 0), (0, 942712500), (287437500, 0)], [(0, 0), (0, 146250000), (146250000, 0)]]
        (0, 1539) (2250, 0) (1750, 0) (0, 2250) (0, 250) (250, 0) (500, 0) (79, 0) (0, 0) (0, 500)
        (0, 171) (250, 0) 4 1371994336328305500000 1 1000 19687500
        [[20195682238236799665, 80782728952947198660, 121174093429420797990, 80782728952947198660, 20195682238236799665], [99474014731886518275, 399903710783177179386, 602867043958212428508, 403919014494439391958, 101481666587517624561], [189564917572651117500, 781170137268770048310, 1198804216288069746918, 812357691060433818906, 205158694468483002798], [172261312321039650000, 749213870098848907500, 1189403133636393694980, 820940843451385481238, 208490267592801043758], [72629890195695000000, 350500066274994300000, 587997279660644962500, 416583716938861028130, 106452706939039579041], [10655418072250000000, 63336236583445000000, 115706281696109650000, 84864279006417172500, 21835149465440713185]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 8056608), (384678805, 0), (0, 962609550), (530722500, 0), (0, 356776875)], [(0, 31920000), (0, 212095625), (0, 1051155000), (2415013125, 0), (161437500, 0)], [(0, 0), (655275000, 0), (0, 942712500), (287437500, 0)], [(0, 0), (0, 146250000), (146250000, 0)]] P y = (19687500 : ℝ) * (52*P^3*y^2/7 - 52*P^3*y/7 + 73*P^2*y^3/5 - 25139*P^2*y^2/525 + 17474*P^2*y/525 + 41*P*y^4/5 + 184001*P*y^3/1500 - 6674*P*y^2/125 - 48479*P*y/4500 - 608*P/375 - 9061*y^4/500 + 10109*y^3/375 - 916771*y^2/18750 + 10990823*y/562500 - 95912/234375 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km2_2_lo_f11 {P y : ℝ}
    (hAlo : (7 / 9 : ℝ) ≤ P) (hAhi : P ≤ (421 / 500 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (24*P^3*y - 4*P^3 + 48*P^2*y^2 - 2826*P^2*y/25 + 1313*P^2/75 + 24*P*y^3 - 4052*P*y^2/25 + 2389*P*y/15 - 542*P/25 - 1326*y^3/25 + 3094*y^2/25 - 25178*y/375 + 3146651/375000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(3146651, 0), (0, 25178000), (46410000, 0), (0, 19890000)], [(0, 8130000), (59725000, 0), (0, 60780000), (9000000, 0)], [(6565000, 0), (0, 42390000), (18000000, 0)], [(0, 1500000), (9000000, 0)]] P y := by
    by_cases hdeg : P = (7 / 9 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (7 / 9 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(3146651, 0), (0, 25178000), (46410000, 0), (0, 19890000)], [(0, 8130000), (59725000, 0), (0, 60780000), (9000000, 0)], [(6565000, 0), (0, 42390000), (18000000, 0)], [(0, 1500000), (9000000, 0)]]
        (0, 3500) (4500, 0) (3789, 0) (0, 4500) (0, 9) (9, 0) (18, 0) (2, 0) (0, 0) (0, 18)
        (0, 7) (9, 0) 3 2542663587244500 1 1000 375000
        [[65538602000000, 196615806000000, 196615806000000, 65538602000000], [245385616500000, 755077246000000, 773997642500000, 264306013000000], [344066551965000, 1087035268740000, 1144024052965000, 401055336190000], [214358641769205, 696117390560820, 753213081665820, 271298766242000], [50132128546764, 167515658791056, 186542962171056, 69010841052000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(3146651, 0), (0, 25178000), (46410000, 0), (0, 19890000)], [(0, 8130000), (59725000, 0), (0, 60780000), (9000000, 0)], [(6565000, 0), (0, 42390000), (18000000, 0)], [(0, 1500000), (9000000, 0)]] P y = (375000 : ℝ) * (24*P^3*y - 4*P^3 + 48*P^2*y^2 - 2826*P^2*y/25 + 1313*P^2/75 + 24*P*y^3 - 4052*P*y^2/25 + 2389*P*y/15 - 542*P/25 - 1326*y^3/25 + 3094*y^2/25 - 25178*y/375 + 3146651/375000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km2_2_lo_comb {P y : ℝ}
    (hAlo : (7 / 9 : ℝ) ≤ P) (hAhi : P ≤ (421 / 500 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (312*P^3*y/7 - 52*P^3/7 + 438*P^2*y^2/5 - 37503*P^2*y/175 + 17474*P^2/525 + 246*P*y^3/5 - 64949*P*y^2/250 + 425809*P*y/1500 - 19783*P/500 - 27183*y^3/250 + 587371*y^2/2500 - 112503827*y/937500 + 13693721/937500 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(95856047, 0), (0, 787526789), (1541848875, 0), (0, 713553750)], [(0, 259651875), (1862914375, 0), (0, 1704911250), (322875000, 0)], [(218425000, 0), (0, 1406362500), (574875000, 0)], [(0, 48750000), (292500000, 0)]] P y := by
    by_cases hdeg : P = (7 / 9 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (7 / 9 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(95856047, 0), (0, 787526789), (1541848875, 0), (0, 713553750)], [(0, 259651875), (1862914375, 0), (0, 1704911250), (322875000, 0)], [(218425000, 0), (0, 1406362500), (574875000, 0)], [(0, 48750000), (292500000, 0)]]
        (0, 3500) (4500, 0) (3789, 0) (0, 4500) (0, 9) (9, 0) (18, 0) (2, 0) (0, 0) (0, 18)
        (0, 7) (9, 0) 3 20341308697956000 1 1000 6562500
        [[10700866666000000, 32102599998000000, 32102599998000000, 10700866666000000], [38456991380304000, 120650032194608000, 125929090248304000, 43736049434000000], [52545970738696500, 171240804079153500, 186074745327857000, 67379911987400000], [32650992705701025, 109228938882108390, 122965184600770200, 46342590800920000], [7859019075289020, 26528186648190312, 30709674735478560, 11997861581520000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(95856047, 0), (0, 787526789), (1541848875, 0), (0, 713553750)], [(0, 259651875), (1862914375, 0), (0, 1704911250), (322875000, 0)], [(218425000, 0), (0, 1406362500), (574875000, 0)], [(0, 48750000), (292500000, 0)]] P y = (6562500 : ℝ) * (312*P^3*y/7 - 52*P^3/7 + 438*P^2*y^2/5 - 37503*P^2*y/175 + 17474*P^2/525 + 246*P*y^3/5 - 64949*P*y^2/250 + 425809*P*y/1500 - 19783*P/500 - 27183*y^3/250 + 587371*y^2/2500 - 112503827*y/937500 + 13693721/937500 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km2_3_hi_f11 {P y : ℝ}
    (hAlo : (7 / 9 : ℝ) ≤ P) (hAhi : P ≤ (421 / 500 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (4*P^3*y^2 - 4*P^3*y + 8*P^2*y^3 - 1913*P^2*y^2/75 + 1313*P^2*y/75 + 4*P*y^4 + 5824*P*y^3/75 - 907*P*y^2/25 - 829*P*y/225 - 76*P/75 - 221*y^4/25 + 8197*y^3/750 - 9895577*y^2/375000 + 12908191*y/1125000 - 11989/46875 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 287736), (12908191, 0), (0, 29686731), (12295500, 0), (0, 9945000)], [(0, 1140000), (0, 4145000), (0, 40815000), (87360000, 0), (4500000, 0)], [(0, 0), (19695000, 0), (0, 28695000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 287736), (12908191, 0), (0, 29686731), (12295500, 0), (0, 9945000)], [(0, 1140000), (0, 4145000), (0, 40815000), (87360000, 0), (4500000, 0)], [(0, 0), (19695000, 0), (0, 28695000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]]
      (0, 3500) (4500, 0) (3789, 0) (0, 4500) (0, 500) (0, 0) (4500, 0) (711, 0) (0, 0) (0, 4500)
      (211, 0) (0, 0) 4 9897911888062500 1 1000 1125000
      [[65213969187500000, 368164128735875000, 669403727975017250, 498672062227626750, 132205719041187255], [197793512562500000, 1119185653763875000, 2036882122064819250, 1518165286782323490, 402637554472005954], [201314026752500000, 1139789536074532500, 2075014947655698255, 1546983523461789342, 410406906513768750], [68686208239500000, 388557084899826000, 707194500582486204, 527245870828392000, 139910044978953000]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 287736), (12908191, 0), (0, 29686731), (12295500, 0), (0, 9945000)], [(0, 1140000), (0, 4145000), (0, 40815000), (87360000, 0), (4500000, 0)], [(0, 0), (19695000, 0), (0, 28695000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]] P y = (1125000 : ℝ) * (4*P^3*y^2 - 4*P^3*y + 8*P^2*y^3 - 1913*P^2*y^2/75 + 1313*P^2*y/75 + 4*P*y^4 + 5824*P*y^3/75 - 907*P*y^2/25 - 829*P*y/225 - 76*P/75 - 221*y^4/25 + 8197*y^3/750 - 9895577*y^2/375000 + 12908191*y/1125000 - 11989/46875 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km2_3_hi_comb {P y : ℝ}
    (hAlo : (7 / 9 : ℝ) ≤ P) (hAhi : P ≤ (421 / 500 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (52*P^3*y^2/7 - 52*P^3*y/7 + 73*P^2*y^3/5 - 25139*P^2*y^2/525 + 17474*P^2*y/525 + 41*P*y^4/5 + 184001*P*y^3/1500 - 6674*P*y^2/125 - 48479*P*y/4500 - 608*P/375 - 9061*y^4/500 + 10109*y^3/375 - 916771*y^2/18750 + 10990823*y/562500 - 95912/234375 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 8056608), (384678805, 0), (0, 962609550), (530722500, 0), (0, 356776875)], [(0, 31920000), (0, 212095625), (0, 1051155000), (2415013125, 0), (161437500, 0)], [(0, 0), (655275000, 0), (0, 942712500), (287437500, 0)], [(0, 0), (0, 146250000), (146250000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 8056608), (384678805, 0), (0, 962609550), (530722500, 0), (0, 356776875)], [(0, 31920000), (0, 212095625), (0, 1051155000), (2415013125, 0), (161437500, 0)], [(0, 0), (655275000, 0), (0, 942712500), (287437500, 0)], [(0, 0), (0, 146250000), (146250000, 0)]]
      (0, 3500) (4500, 0) (3789, 0) (0, 4500) (0, 500) (0, 0) (4500, 0) (711, 0) (0, 0) (0, 4500)
      (211, 0) (0, 0) 4 79183295104500000 1 1000 19687500
      [[10655418072250000000, 63336236583445000000, 115706281696109650000, 84864279006417172500, 21835149465440713185], [32898836986750000000, 195203156224527500000, 356510935863599947500, 261587730664125637695, 67370279373050557113], [34208383438150000000, 202026640628194950000, 368513316511714261800, 270424345917612688551, 69718616333623538532], [11952412987770000000, 70104880188968760000, 127619728568537351040, 93637342959442066836, 24166579638974461344]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 8056608), (384678805, 0), (0, 962609550), (530722500, 0), (0, 356776875)], [(0, 31920000), (0, 212095625), (0, 1051155000), (2415013125, 0), (161437500, 0)], [(0, 0), (655275000, 0), (0, 942712500), (287437500, 0)], [(0, 0), (0, 146250000), (146250000, 0)]] P y = (19687500 : ℝ) * (52*P^3*y^2/7 - 52*P^3*y/7 + 73*P^2*y^3/5 - 25139*P^2*y^2/525 + 17474*P^2*y/525 + 41*P*y^4/5 + 184001*P*y^3/1500 - 6674*P*y^2/125 - 48479*P*y/4500 - 608*P/375 - 9061*y^4/500 + 10109*y^3/375 - 916771*y^2/18750 + 10990823*y/562500 - 95912/234375 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km2_4_lo_f11 {P y : ℝ}
    (hAlo : (421 / 500 : ℝ) ≤ P) (hAhi : P ≤ (8 / 9 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (24*P^3*y - 4*P^3 + 48*P^2*y^2 - 2826*P^2*y/25 + 1313*P^2/75 + 24*P*y^3 - 4052*P*y^2/25 + 2389*P*y/15 - 542*P/25 - 1326*y^3/25 + 3094*y^2/25 - 25178*y/375 + 3146651/375000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(3146651, 0), (0, 25178000), (46410000, 0), (0, 19890000)], [(0, 8130000), (59725000, 0), (0, 60780000), (9000000, 0)], [(6565000, 0), (0, 42390000), (18000000, 0)], [(0, 1500000), (9000000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(3146651, 0), (0, 25178000), (46410000, 0), (0, 19890000)], [(0, 8130000), (59725000, 0), (0, 60780000), (9000000, 0)], [(6565000, 0), (0, 42390000), (18000000, 0)], [(0, 1500000), (9000000, 0)]]
      (0, 3789) (4500, 0) (4000, 0) (0, 4500) (0, 9) (9, 0) (18, 0) (2, 0) (0, 0) (0, 18)
      (0, 7) (9, 0) 3 722482536244500 1 1000 375000
      [[50132128546764, 167515658791056, 186542962171056, 69010841052000], [190431085398705, 651039959078820, 741031017683820, 279507413242000], [271451127982500, 950039286810000, 1105776963535000, 425109693190000], [172215380250000, 617295221000000, 734859642500000, 287721723000000], [41061227000000, 150772306000000, 183562806000000, 73108602000000]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(3146651, 0), (0, 25178000), (46410000, 0), (0, 19890000)], [(0, 8130000), (59725000, 0), (0, 60780000), (9000000, 0)], [(6565000, 0), (0, 42390000), (18000000, 0)], [(0, 1500000), (9000000, 0)]] P y = (375000 : ℝ) * (24*P^3*y - 4*P^3 + 48*P^2*y^2 - 2826*P^2*y/25 + 1313*P^2/75 + 24*P*y^3 - 4052*P*y^2/25 + 2389*P*y/15 - 542*P/25 - 1326*y^3/25 + 3094*y^2/25 - 25178*y/375 + 3146651/375000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km2_4_lo_comb {P y : ℝ}
    (hAlo : (421 / 500 : ℝ) ≤ P) (hAhi : P ≤ (8 / 9 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (312*P^3*y/7 - 52*P^3/7 + 438*P^2*y^2/5 - 37503*P^2*y/175 + 17474*P^2/525 + 246*P*y^3/5 - 64949*P*y^2/250 + 425809*P*y/1500 - 19783*P/500 - 27183*y^3/250 + 587371*y^2/2500 - 112503827*y/937500 + 13693721/937500 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(95856047, 0), (0, 787526789), (1541848875, 0), (0, 713553750)], [(0, 259651875), (1862914375, 0), (0, 1704911250), (322875000, 0)], [(218425000, 0), (0, 1406362500), (574875000, 0)], [(0, 48750000), (292500000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(95856047, 0), (0, 787526789), (1541848875, 0), (0, 713553750)], [(0, 259651875), (1862914375, 0), (0, 1704911250), (322875000, 0)], [(218425000, 0), (0, 1406362500), (574875000, 0)], [(0, 48750000), (292500000, 0)]]
      (0, 3789) (4500, 0) (4000, 0) (0, 4500) (0, 9) (9, 0) (18, 0) (2, 0) (0, 0) (0, 18)
      (0, 7) (9, 0) 3 5779860289956000 1 1000 6562500
      [[7859019075289020, 26528186648190312, 30709674735478560, 11997861581520000], [30549061209948525, 103837602741369390, 122746351280950200, 49195282020920000], [45424367342784000, 153795244962418500, 184747128432557000, 75779545807400000], [30683569738554000, 102290645210608000, 124157551107304000, 51959807034000000], [7948639984000000, 25802719259000000, 31445037816000000, 13377681666000000]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(95856047, 0), (0, 787526789), (1541848875, 0), (0, 713553750)], [(0, 259651875), (1862914375, 0), (0, 1704911250), (322875000, 0)], [(218425000, 0), (0, 1406362500), (574875000, 0)], [(0, 48750000), (292500000, 0)]] P y = (6562500 : ℝ) * (312*P^3*y/7 - 52*P^3/7 + 438*P^2*y^2/5 - 37503*P^2*y/175 + 17474*P^2/525 + 246*P*y^3/5 - 64949*P*y^2/250 + 425809*P*y/1500 - 19783*P/500 - 27183*y^3/250 + 587371*y^2/2500 - 112503827*y/937500 + 13693721/937500 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km2_5_hi_f11 {P y : ℝ}
    (hAlo : (421 / 500 : ℝ) ≤ P) (hAhi : P ≤ (8 / 9 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (4*P^3*y^2 - 4*P^3*y + 8*P^2*y^3 - 1913*P^2*y^2/75 + 1313*P^2*y/75 + 4*P*y^4 + 5824*P*y^3/75 - 907*P*y^2/25 - 829*P*y/225 - 76*P/75 - 221*y^4/25 + 8197*y^3/750 - 9895577*y^2/375000 + 12908191*y/1125000 - 11989/46875 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 287736), (12908191, 0), (0, 29686731), (12295500, 0), (0, 9945000)], [(0, 1140000), (0, 4145000), (0, 40815000), (87360000, 0), (4500000, 0)], [(0, 0), (19695000, 0), (0, 28695000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]] P y := by
    by_cases hdeg : P = (8 / 9 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (8 / 9 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 287736), (12908191, 0), (0, 29686731), (12295500, 0), (0, 9945000)], [(0, 1140000), (0, 4145000), (0, 40815000), (87360000, 0), (4500000, 0)], [(0, 0), (19695000, 0), (0, 28695000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]]
        (0, 3789) (4500, 0) (4000, 0) (0, 4500) (0, 1) (0, 0) (9, 0) (9, 0) (0, 9) (0, 9)
        (8, 0) (0, 9) 4 171499292041038187500 1 1000 1125000
        [[68686208239500000, 388557084899826000, 707194500582486204, 527245870828392000, 139910044978953000], [346895090231500000, 1847869513837108500, 3321254635039882755, 2494254835499730750, 673962840365379750], [701370778307000000, 3503680420128657500, 6159899974611711750, 4618233093120248250, 1260642760330194000], [709585088065000000, 3309109577677250000, 5621525867339142250, 4154063353906534500, 1132061976179642250], [359207160937500000, 1555877463235875000, 2512389424082625000, 1793975102207625000, 478255980423375000], [72783969187500000, 291135876750000000, 436703815125000000, 291135876750000000, 72783969187500000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 287736), (12908191, 0), (0, 29686731), (12295500, 0), (0, 9945000)], [(0, 1140000), (0, 4145000), (0, 40815000), (87360000, 0), (4500000, 0)], [(0, 0), (19695000, 0), (0, 28695000), (9000000, 0)], [(0, 0), (0, 4500000), (4500000, 0)]] P y = (1125000 : ℝ) * (4*P^3*y^2 - 4*P^3*y + 8*P^2*y^3 - 1913*P^2*y^2/75 + 1313*P^2*y/75 + 4*P*y^4 + 5824*P*y^3/75 - 907*P*y^2/25 - 829*P*y/225 - 76*P/75 - 221*y^4/25 + 8197*y^3/750 - 9895577*y^2/375000 + 12908191*y/1125000 - 11989/46875 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km2_5_hi_comb {P y : ℝ}
    (hAlo : (421 / 500 : ℝ) ≤ P) (hAhi : P ≤ (8 / 9 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (52*P^3*y^2/7 - 52*P^3*y/7 + 73*P^2*y^3/5 - 25139*P^2*y^2/525 + 17474*P^2*y/525 + 41*P*y^4/5 + 184001*P*y^3/1500 - 6674*P*y^2/125 - 48479*P*y/4500 - 608*P/375 - 9061*y^4/500 + 10109*y^3/375 - 916771*y^2/18750 + 10990823*y/562500 - 95912/234375 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 8056608), (384678805, 0), (0, 962609550), (530722500, 0), (0, 356776875)], [(0, 31920000), (0, 212095625), (0, 1051155000), (2415013125, 0), (161437500, 0)], [(0, 0), (655275000, 0), (0, 942712500), (287437500, 0)], [(0, 0), (0, 146250000), (146250000, 0)]] P y := by
    by_cases hdeg : P = (8 / 9 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (8 / 9 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 8056608), (384678805, 0), (0, 962609550), (530722500, 0), (0, 356776875)], [(0, 31920000), (0, 212095625), (0, 1051155000), (2415013125, 0), (161437500, 0)], [(0, 0), (655275000, 0), (0, 942712500), (287437500, 0)], [(0, 0), (0, 146250000), (146250000, 0)]]
        (0, 3789) (4500, 0) (4000, 0) (0, 4500) (0, 1) (0, 0) (9, 0) (9, 0) (0, 9) (0, 9)
        (8, 0) (0, 9) 4 1371994336328305500000 1 1000 19687500
        [[11952412987770000000, 70104880188968760000, 127619728568537351040, 93637342959442066836, 24166579638974461344], [60965900633690000000, 334280273008228710000, 603647799974637481800, 450171240304092230295, 119834430782071432680], [124520341890820000000, 635617194923437450000, 1125868033884623497500, 843916046682864645000, 229144865830858597500], [127284866903900000000, 602140220138372500000, 1031267249366180900000, 765253305932844300000, 208841409801135900000], [65110245731250000000, 284027350323195000000, 461420576582085000000, 331200085119585000000, 88696613129445000000], [13332233072250000000, 53328932289000000000, 79993398433500000000, 53328932289000000000, 13332233072250000000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 8056608), (384678805, 0), (0, 962609550), (530722500, 0), (0, 356776875)], [(0, 31920000), (0, 212095625), (0, 1051155000), (2415013125, 0), (161437500, 0)], [(0, 0), (655275000, 0), (0, 942712500), (287437500, 0)], [(0, 0), (0, 146250000), (146250000, 0)]] P y = (19687500 : ℝ) * (52*P^3*y^2/7 - 52*P^3*y/7 + 73*P^2*y^3/5 - 25139*P^2*y^2/525 + 17474*P^2*y/525 + 41*P*y^4/5 + 184001*P*y^3/1500 - 6674*P*y^2/125 - 48479*P*y/4500 - 608*P/375 - 9061*y^4/500 + 10109*y^3/375 - 916771*y^2/18750 + 10990823*y/562500 - 95912/234375 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km2_6_lo_f11 {P y : ℝ}
    (hAlo : (8 / 9 : ℝ) ≤ P) (hAhi : P ≤ (1 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (24*P^3*y - 4*P^3 + 48*P^2*y^2 - 2826*P^2*y/25 + 1313*P^2/75 + 24*P*y^3 - 4052*P*y^2/25 + 2389*P*y/15 - 542*P/25 - 1326*y^3/25 + 3094*y^2/25 - 25178*y/375 + 3146651/375000 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(3146651, 0), (0, 25178000), (46410000, 0), (0, 19890000)], [(0, 8130000), (59725000, 0), (0, 60780000), (9000000, 0)], [(6565000, 0), (0, 42390000), (18000000, 0)], [(0, 1500000), (9000000, 0)]] P y := by
    by_cases hdeg : P = (1 : ℝ)
    · subst hdeg
      have hy_eq : y = (0 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (1 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(3146651, 0), (0, 25178000), (46410000, 0), (0, 19890000)], [(0, 8130000), (59725000, 0), (0, 60780000), (9000000, 0)], [(6565000, 0), (0, 42390000), (18000000, 0)], [(0, 1500000), (9000000, 0)]]
        (0, 8) (9, 0) (9, 0) (0, 9) (0, 1) (1, 0) (2, 0) (2, 0) (0, 2) (0, 2)
        (1, 0) (0, 1) 3 729 2000 1000 375000
        [[41061227, 150772306, 183562806, 73108602], [145357533, 514248474, 601647474, 232075908], [196288362, 662944086, 741106836, 274451112], [121679658, 388468224, 411897474, 145108908], [29625102, 88875306, 88875306, 29625102]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(3146651, 0), (0, 25178000), (46410000, 0), (0, 19890000)], [(0, 8130000), (59725000, 0), (0, 60780000), (9000000, 0)], [(6565000, 0), (0, 42390000), (18000000, 0)], [(0, 1500000), (9000000, 0)]] P y = (375000 : ℝ) * (24*P^3*y - 4*P^3 + 48*P^2*y^2 - 2826*P^2*y/25 + 1313*P^2/75 + 24*P*y^3 - 4052*P*y^2/25 + 2389*P*y/15 - 542*P/25 - 1326*y^3/25 + 3094*y^2/25 - 25178*y/375 + 3146651/375000 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km2_6_lo_comb {P y : ℝ}
    (hAlo : (8 / 9 : ℝ) ≤ P) (hAhi : P ≤ (1 : ℝ))
    (hBlo : (1/2 - P/2 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (312*P^3*y/7 - 52*P^3/7 + 438*P^2*y^2/5 - 37503*P^2*y/175 + 17474*P^2/525 + 246*P*y^3/5 - 64949*P*y^2/250 + 425809*P*y/1500 - 19783*P/500 - 27183*y^3/250 + 587371*y^2/2500 - 112503827*y/937500 + 13693721/937500 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(95856047, 0), (0, 787526789), (1541848875, 0), (0, 713553750)], [(0, 259651875), (1862914375, 0), (0, 1704911250), (322875000, 0)], [(218425000, 0), (0, 1406362500), (574875000, 0)], [(0, 48750000), (292500000, 0)]] P y := by
    by_cases hdeg : P = (1 : ℝ)
    · subst hdeg
      have hy_eq : y = (0 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (1 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(95856047, 0), (0, 787526789), (1541848875, 0), (0, 713553750)], [(0, 259651875), (1862914375, 0), (0, 1704911250), (322875000, 0)], [(218425000, 0), (0, 1406362500), (574875000, 0)], [(0, 48750000), (292500000, 0)]]
        (0, 8) (9, 0) (9, 0) (0, 9) (0, 1) (1, 0) (2, 0) (2, 0) (0, 2) (0, 2)
        (1, 0) (0, 1) 3 729 250 1000 6562500
        [[7948639984, 25802719259, 31445037816, 13377681666], [34427238129, 101477922558, 107055901104, 39809877300], [61572994983, 174734395245, 168456119166, 55294718904], [52237988640, 150481029852, 144248093784, 46005052572], [17124529302, 51373587906, 51373587906, 17124529302]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(95856047, 0), (0, 787526789), (1541848875, 0), (0, 713553750)], [(0, 259651875), (1862914375, 0), (0, 1704911250), (322875000, 0)], [(218425000, 0), (0, 1406362500), (574875000, 0)], [(0, 48750000), (292500000, 0)]] P y = (6562500 : ℝ) * (312*P^3*y/7 - 52*P^3/7 + 438*P^2*y^2/5 - 37503*P^2*y/175 + 17474*P^2/525 + 246*P*y^3/5 - 64949*P*y^2/250 + 425809*P*y/1500 - 19783*P/500 - 27183*y^3/250 + 587371*y^2/2500 - 112503827*y/937500 + 13693721/937500 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km3_1_hi_f11 {P y : ℝ}
    (hAlo : (263 / 500 : ℝ) ≤ P) (hAhi : P ≤ (2 / 3 : ℝ))
    (hBlo : (1/3 - P/3 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (12*P^3*y^2/5 - 12*P^3*y/5 + 24*P^2*y^3/5 - 9302*P^2*y^2/625 + 6302*P^2*y/625 + 12*P*y^4/5 + 56896*P*y^3/625 - 107228*P*y^2/1875 + 6808*P*y/1125 - 608*P/625 - 2802*y^4/625 - 53*y^3/25 - 12677689*y^2/937500 + 20264287*y/2812500 - 20482/78125 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 737352), (20264287, 0), (0, 38033067), (0, 5962500), (0, 12609000)], [(0, 2736000), (17020000, 0), (0, 160842000), (256032000, 0), (6750000, 0)], [(0, 0), (28359000, 0), (0, 41859000), (13500000, 0)], [(0, 0), (0, 6750000), (6750000, 0)]] P y := by
    by_cases hdeg : P = (263 / 500 : ℝ)
    · subst hdeg
      have hy_eq : y = (79 / 500 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (263 / 500 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 737352), (20264287, 0), (0, 38033067), (0, 5962500), (0, 12609000)], [(0, 2736000), (17020000, 0), (0, 160842000), (256032000, 0), (6750000, 0)], [(0, 0), (28359000, 0), (0, 41859000), (13500000, 0)], [(0, 0), (0, 6750000), (6750000, 0)]]
        (0, 789) (1500, 0) (1000, 0) (0, 1500) (0, 500) (500, 0) (1500, 0) (237, 0) (0, 0) (0, 1500)
        (0, 263) (500, 0) 4 38110953786897375000 1 1000 2812500
        [[64893409591013568, 259573638364054272, 389360457546081408, 259573638364054272, 64893409591013568], [306848336304958272, 1243436026421755656, 1889218061435517336, 1275521388825600792, 322891017506880840], [568634396993055000, 2366656407793987272, 3673775567394246015, 2522119499378750214, 646365942785436471], [509602684475668500, 2226786339820297500, 3574032278461406046, 2507306678866364058, 650458055749587012], [215818319225250000, 1029084674645337000, 1736874191949696000, 1252527131751363864, 328915305215320131], [32896777937500000, 185097373287750000, 336763641037918500, 251392201802203500, 66825584335302318]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 737352), (20264287, 0), (0, 38033067), (0, 5962500), (0, 12609000)], [(0, 2736000), (17020000, 0), (0, 160842000), (256032000, 0), (6750000, 0)], [(0, 0), (28359000, 0), (0, 41859000), (13500000, 0)], [(0, 0), (0, 6750000), (6750000, 0)]] P y = (2812500 : ℝ) * (12*P^3*y^2/5 - 12*P^3*y/5 + 24*P^2*y^3/5 - 9302*P^2*y^2/625 + 6302*P^2*y/625 + 12*P*y^4/5 + 56896*P*y^3/625 - 107228*P*y^2/1875 + 6808*P*y/1125 - 608*P/625 - 2802*y^4/625 - 53*y^3/25 - 12677689*y^2/937500 + 20264287*y/2812500 - 20482/78125 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km3_1_hi_comb {P y : ℝ}
    (hAlo : (263 / 500 : ℝ) ≤ P) (hAhi : P ≤ (2 / 3 : ℝ))
    (hBlo : (1/3 - P/3 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (114*P^3*y^2/25 - 114*P^3*y/25 + 219*P^2*y^3/25 - 89869*P^2*y^2/3125 + 62494*P^2*y/3125 + 273*P*y^4/50 + 458426*P*y^3/3125 - 1717619*P*y^2/18750 + 200392*P*y/28125 - 4864*P/3125 - 127491*y^4/12500 + 40049*y^3/12500 - 1190672*y^2/46875 + 16485161*y/1406250 - 163856/390625 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 5898816), (164851610, 0), (0, 357201600), (45055125, 0), (0, 143427375)], [(0, 21888000), (100196000, 0), (0, 1288214250), (2062917000, 0), (76781250, 0)], [(0, 0), (281223000, 0), (0, 404410500), (123187500, 0)], [(0, 0), (0, 64125000), (64125000, 0)]] P y := by
    by_cases hdeg : P = (263 / 500 : ℝ)
    · subst hdeg
      have hy_eq : y = (79 / 500 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (263 / 500 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 5898816), (164851610, 0), (0, 357201600), (45055125, 0), (0, 143427375)], [(0, 21888000), (100196000, 0), (0, 1288214250), (2062917000, 0), (76781250, 0)], [(0, 0), (281223000, 0), (0, 404410500), (123187500, 0)], [(0, 0), (0, 64125000), (64125000, 0)]]
        (0, 789) (1500, 0) (1000, 0) (0, 1500) (0, 500) (500, 0) (1500, 0) (237, 0) (0, 0) (0, 1500)
        (0, 263) (500, 0) 4 304887630295179000000 1 1000 14062500
        [[2844269408682691479, 11377077634730765916, 17065616452096148874, 11377077634730765916, 2844269408682691479], [13755641161353543666, 55439248443760768770, 83783898363161044314, 56272616040453956982, 14172324959700137772], [26004004470644661000, 107529929766654020424, 165602588869604230344, 112631406321825043416, 28554742748230172496], [23620295715210900000, 103108724644531725000, 164329624914307132788, 113896858534159362318, 29055662549173054530], [10002150388170000000, 48472565038279800000, 81663749060616495000, 58108747150134940968, 14915049649042685265], [1474628333500000000, 8831988302670000000, 16218717172254900000, 11947756532077431000, 3086074297082356938]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 5898816), (164851610, 0), (0, 357201600), (45055125, 0), (0, 143427375)], [(0, 21888000), (100196000, 0), (0, 1288214250), (2062917000, 0), (76781250, 0)], [(0, 0), (281223000, 0), (0, 404410500), (123187500, 0)], [(0, 0), (0, 64125000), (64125000, 0)]] P y = (14062500 : ℝ) * (114*P^3*y^2/25 - 114*P^3*y/25 + 219*P^2*y^3/25 - 89869*P^2*y^2/3125 + 62494*P^2*y/3125 + 273*P*y^4/50 + 458426*P*y^3/3125 - 1717619*P*y^2/18750 + 200392*P*y/28125 - 4864*P/3125 - 127491*y^4/12500 + 40049*y^3/12500 - 1190672*y^2/46875 + 16485161*y/1406250 - 163856/390625 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km3_2_lo_f11 {P y : ℝ}
    (hAlo : (2 / 3 : ℝ) ≤ P) (hAhi : P ≤ (421 / 500 : ℝ))
    (hBlo : (1/3 - P/3 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (72*P^3*y/5 - 12*P^3/5 + 144*P^2*y^2/5 - 40812*P^2*y/625 + 6302*P^2/625 + 72*P*y^3/5 - 56124*P*y^2/625 + 53332*P*y/625 - 7104*P/625 - 16812*y^3/625 + 8406*y^2/125 - 20153*y/625 + 1259669/312500 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(1259669, 0), (0, 10076500), (21015000, 0), (0, 8406000)], [(0, 3552000), (26666000, 0), (0, 28062000), (4500000, 0)], [(3151000, 0), (0, 20406000), (9000000, 0)], [(0, 750000), (4500000, 0)]] P y := by
    by_cases hdeg : P = (2 / 3 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (2 / 3 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(1259669, 0), (0, 10076500), (21015000, 0), (0, 8406000)], [(0, 3552000), (26666000, 0), (0, 28062000), (4500000, 0)], [(3151000, 0), (0, 20406000), (9000000, 0)], [(0, 750000), (4500000, 0)]]
        (0, 1000) (1500, 0) (1263, 0) (0, 1500) (0, 3) (3, 0) (9, 0) (1, 0) (0, 0) (0, 9)
        (0, 2) (3, 0) 3 145324648290375 1 1000 312500
        [[4134641187500, 12403923562500, 12403923562500, 4134641187500], [14807334375000, 46492240500000, 48562477875000, 16877571750000], [19903835772000, 65627144487000, 72010191175500, 26286882460500], [12164505800976, 42032218108428, 48339176960196, 18438683665250], [2914225814232, 10435978352196, 12444480942147, 4894731767250]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(1259669, 0), (0, 10076500), (21015000, 0), (0, 8406000)], [(0, 3552000), (26666000, 0), (0, 28062000), (4500000, 0)], [(3151000, 0), (0, 20406000), (9000000, 0)], [(0, 750000), (4500000, 0)]] P y = (312500 : ℝ) * (72*P^3*y/5 - 12*P^3/5 + 144*P^2*y^2/5 - 40812*P^2*y/625 + 6302*P^2/625 + 72*P*y^3/5 - 56124*P*y^2/625 + 53332*P*y/625 - 7104*P/625 - 16812*y^3/625 + 8406*y^2/125 - 20153*y/625 + 1259669/312500 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km3_2_lo_comb {P y : ℝ}
    (hAlo : (2 / 3 : ℝ) ≤ P) (hAhi : P ≤ (421 / 500 : ℝ))
    (hBlo : (1/3 - P/3 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (684*P^3*y/25 - 114*P^3/25 + 1314*P^2*y^2/25 - 402339*P^2*y/3125 + 62494*P^2/3125 + 819*P*y^3/25 - 808263*P*y^2/6250 + 37303*P*y/250 - 64824*P/3125 - 382473*y^3/6250 + 1650519*y^2/12500 - 44007313*y/781250 + 5190749/781250 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(10381498, 0), (0, 88014626), (206314875, 0), (0, 95618250)], [(0, 32412000), (233143750, 0), (0, 202065750), (51187500, 0)], [(31247000, 0), (0, 201169500), (82125000, 0)], [(0, 7125000), (42750000, 0)]] P y := by
    by_cases hdeg : P = (2 / 3 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : (2 / 3 : ℝ) < P := lt_of_le_of_ne hAlo (Ne.symm hdeg)
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(10381498, 0), (0, 88014626), (206314875, 0), (0, 95618250)], [(0, 32412000), (233143750, 0), (0, 202065750), (51187500, 0)], [(31247000, 0), (0, 201169500), (82125000, 0)], [(0, 7125000), (42750000, 0)]]
        (0, 1000) (1500, 0) (1263, 0) (0, 1500) (0, 3) (3, 0) (9, 0) (1, 0) (0, 0) (0, 9)
        (0, 2) (3, 0) 3 1162597186323000 1 1000 1562500
        [[185230299500000, 555690898500000, 555690898500000, 185230299500000], [611995390452000, 2012349551904000, 2188712932452000, 788358771000000], [827780901142500, 2875077321547500, 3339527891403000, 1292231470998000], [591913894492728, 2000614942315170, 2368881207243396, 957197089559000], [189285758163171, 577746828149940, 659102854008672, 268094090061000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(10381498, 0), (0, 88014626), (206314875, 0), (0, 95618250)], [(0, 32412000), (233143750, 0), (0, 202065750), (51187500, 0)], [(31247000, 0), (0, 201169500), (82125000, 0)], [(0, 7125000), (42750000, 0)]] P y = (1562500 : ℝ) * (684*P^3*y/25 - 114*P^3/25 + 1314*P^2*y^2/25 - 402339*P^2*y/3125 + 62494*P^2/3125 + 819*P*y^3/25 - 808263*P*y^2/6250 + 37303*P*y/250 - 64824*P/3125 - 382473*y^3/6250 + 1650519*y^2/12500 - 44007313*y/781250 + 5190749/781250 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km3_3_hi_f11 {P y : ℝ}
    (hAlo : (2 / 3 : ℝ) ≤ P) (hAhi : P ≤ (421 / 500 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (12*P^3*y^2/5 - 12*P^3*y/5 + 24*P^2*y^3/5 - 9302*P^2*y^2/625 + 6302*P^2*y/625 + 12*P*y^4/5 + 56896*P*y^3/625 - 107228*P*y^2/1875 + 6808*P*y/1125 - 608*P/625 - 2802*y^4/625 - 53*y^3/25 - 12677689*y^2/937500 + 20264287*y/2812500 - 20482/78125 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 737352), (20264287, 0), (0, 38033067), (0, 5962500), (0, 12609000)], [(0, 2736000), (17020000, 0), (0, 160842000), (256032000, 0), (6750000, 0)], [(0, 0), (28359000, 0), (0, 41859000), (13500000, 0)], [(0, 0), (0, 6750000), (6750000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 737352), (20264287, 0), (0, 38033067), (0, 5962500), (0, 12609000)], [(0, 2736000), (17020000, 0), (0, 160842000), (256032000, 0), (6750000, 0)], [(0, 0), (28359000, 0), (0, 41859000), (13500000, 0)], [(0, 0), (0, 6750000), (6750000, 0)]]
      (0, 1000) (1500, 0) (1263, 0) (0, 1500) (0, 500) (0, 0) (4500, 0) (711, 0) (0, 0) (0, 4500)
      (211, 0) (0, 0) 4 1657695607875000 1 1000 2812500
      [[32896777937500000, 185097373287750000, 336763641037918500, 251392201802203500, 66825584335302318], [101402389812500000, 573536783861250000, 1044684513246865500, 779534308563233364, 206973995324832801], [107810560496500000, 607755561034317000, 1104676808506224318, 822955439796032898, 218213959084753500], [38977502575500000, 217885456824331500, 394435820776527801, 293155398718960500, 77624481709444500]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 737352), (20264287, 0), (0, 38033067), (0, 5962500), (0, 12609000)], [(0, 2736000), (17020000, 0), (0, 160842000), (256032000, 0), (6750000, 0)], [(0, 0), (28359000, 0), (0, 41859000), (13500000, 0)], [(0, 0), (0, 6750000), (6750000, 0)]] P y = (2812500 : ℝ) * (12*P^3*y^2/5 - 12*P^3*y/5 + 24*P^2*y^3/5 - 9302*P^2*y^2/625 + 6302*P^2*y/625 + 12*P*y^4/5 + 56896*P*y^3/625 - 107228*P*y^2/1875 + 6808*P*y/1125 - 608*P/625 - 2802*y^4/625 - 53*y^3/25 - 12677689*y^2/937500 + 20264287*y/2812500 - 20482/78125 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km3_3_hi_comb {P y : ℝ}
    (hAlo : (2 / 3 : ℝ) ≤ P) (hAhi : P ≤ (421 / 500 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (79/500 : ℝ)) :
    0 < (114*P^3*y^2/25 - 114*P^3*y/25 + 219*P^2*y^3/25 - 89869*P^2*y^2/3125 + 62494*P^2*y/3125 + 273*P*y^4/50 + 458426*P*y^3/3125 - 1717619*P*y^2/18750 + 200392*P*y/28125 - 4864*P/3125 - 127491*y^4/12500 + 40049*y^3/12500 - 1190672*y^2/46875 + 16485161*y/1406250 - 163856/390625 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 5898816), (164851610, 0), (0, 357201600), (45055125, 0), (0, 143427375)], [(0, 21888000), (100196000, 0), (0, 1288214250), (2062917000, 0), (76781250, 0)], [(0, 0), (281223000, 0), (0, 404410500), (123187500, 0)], [(0, 0), (0, 64125000), (64125000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(0, 5898816), (164851610, 0), (0, 357201600), (45055125, 0), (0, 143427375)], [(0, 21888000), (100196000, 0), (0, 1288214250), (2062917000, 0), (76781250, 0)], [(0, 0), (281223000, 0), (0, 404410500), (123187500, 0)], [(0, 0), (0, 64125000), (64125000, 0)]]
      (0, 1000) (1500, 0) (1263, 0) (0, 1500) (0, 500) (0, 0) (4500, 0) (711, 0) (0, 0) (0, 4500)
      (211, 0) (0, 0) 4 13261564863000000 1 1000 14062500
      [[1474628333500000000, 8831988302670000000, 16218717172254900000, 11947756532077431000, 3086074297082356938], [4803385584500000000, 28526232560820000000, 52190662179210534000, 38369286334576404072, 9900543474019929339], [5491181808484000000, 31890736017346092000, 57866522765622663168, 42408762668381071962, 10940913892019141514], [2137538657988000000, 12087759042823194000, 21718248979090065876, 15861229857862866306, 4092923669762401821]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 5898816), (164851610, 0), (0, 357201600), (45055125, 0), (0, 143427375)], [(0, 21888000), (100196000, 0), (0, 1288214250), (2062917000, 0), (76781250, 0)], [(0, 0), (281223000, 0), (0, 404410500), (123187500, 0)], [(0, 0), (0, 64125000), (64125000, 0)]] P y = (14062500 : ℝ) * (114*P^3*y^2/25 - 114*P^3*y/25 + 219*P^2*y^3/25 - 89869*P^2*y^2/3125 + 62494*P^2*y/3125 + 273*P*y^4/50 + 458426*P*y^3/3125 - 1717619*P*y^2/18750 + 200392*P*y/28125 - 4864*P/3125 - 127491*y^4/12500 + 40049*y^3/12500 - 1190672*y^2/46875 + 16485161*y/1406250 - 163856/390625 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km3_4_lo_f11 {P y : ℝ}
    (hAlo : (421 / 500 : ℝ) ≤ P) (hAhi : P ≤ (8 / 9 : ℝ))
    (hBlo : (1/3 - P/3 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (72*P^3*y/5 - 12*P^3/5 + 144*P^2*y^2/5 - 40812*P^2*y/625 + 6302*P^2/625 + 72*P*y^3/5 - 56124*P*y^2/625 + 53332*P*y/625 - 7104*P/625 - 16812*y^3/625 + 8406*y^2/125 - 20153*y/625 + 1259669/312500 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(1259669, 0), (0, 10076500), (21015000, 0), (0, 8406000)], [(0, 3552000), (26666000, 0), (0, 28062000), (4500000, 0)], [(3151000, 0), (0, 20406000), (9000000, 0)], [(0, 750000), (4500000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(1259669, 0), (0, 10076500), (21015000, 0), (0, 8406000)], [(0, 3552000), (26666000, 0), (0, 28062000), (4500000, 0)], [(3151000, 0), (0, 20406000), (9000000, 0)], [(0, 750000), (4500000, 0)]]
      (0, 3789) (4500, 0) (4000, 0) (0, 4500) (0, 3) (3, 0) (9, 0) (1, 0) (0, 0) (0, 9)
      (0, 2) (3, 0) 3 4876757119650375 1 1000 312500
      [[236052290952792, 845314246527876, 1008002956313907, 396473273147250], [933213682087056, 3375011845906668, 4063177378743876, 1610592585635250], [1388515844844000, 5065583705883000, 6151127979667500, 2454903197050500], [921853443375000, 3388022950500000, 4145073829875000, 1663858320750000], [230491061187500, 852113058562500, 1049102433562500, 423074436187500]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(1259669, 0), (0, 10076500), (21015000, 0), (0, 8406000)], [(0, 3552000), (26666000, 0), (0, 28062000), (4500000, 0)], [(3151000, 0), (0, 20406000), (9000000, 0)], [(0, 750000), (4500000, 0)]] P y = (312500 : ℝ) * (72*P^3*y/5 - 12*P^3/5 + 144*P^2*y^2/5 - 40812*P^2*y/625 + 6302*P^2/625 + 72*P*y^3/5 - 56124*P*y^2/625 + 53332*P*y/625 - 7104*P/625 - 16812*y^3/625 + 8406*y^2/125 - 20153*y/625 + 1259669/312500 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km3_4_lo_comb {P y : ℝ}
    (hAlo : (421 / 500 : ℝ) ≤ P) (hAhi : P ≤ (8 / 9 : ℝ))
    (hBlo : (1/3 - P/3 : ℝ) ≤ y) (hBhi : y ≤ (1/9 : ℝ)) :
    0 < (684*P^3*y/25 - 114*P^3/25 + 1314*P^2*y^2/25 - 402339*P^2*y/3125 + 62494*P^2/3125 + 819*P*y^3/25 - 808263*P*y^2/6250 + 37303*P*y/250 - 64824*P/3125 - 382473*y^3/6250 + 1650519*y^2/12500 - 44007313*y/781250 + 5190749/781250 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(10381498, 0), (0, 88014626), (206314875, 0), (0, 95618250)], [(0, 32412000), (233143750, 0), (0, 202065750), (51187500, 0)], [(31247000, 0), (0, 201169500), (82125000, 0)], [(0, 7125000), (42750000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(10381498, 0), (0, 88014626), (206314875, 0), (0, 95618250)], [(0, 32412000), (233143750, 0), (0, 202065750), (51187500, 0)], [(31247000, 0), (0, 201169500), (82125000, 0)], [(0, 7125000), (42750000, 0)]]
      (0, 3789) (4500, 0) (4000, 0) (0, 4500) (0, 3) (3, 0) (9, 0) (1, 0) (0, 0) (0, 9)
      (0, 2) (3, 0) 3 39014056957203000 1 1000 1562500
      [[15332146411216851, 46797493080145140, 53387331174702432, 21715621294941000], [64907712641434968, 193913133512638770, 219344456255783076, 89357452119279000], [103817897980078500, 302922367688137500, 338795558271495000, 137947808699838000], [74279923191612000, 211368037321224000, 233138227446612000, 94680927135000000], [20036923467500000, 55559466694500000, 60298438486500000, 24374949259500000]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(10381498, 0), (0, 88014626), (206314875, 0), (0, 95618250)], [(0, 32412000), (233143750, 0), (0, 202065750), (51187500, 0)], [(31247000, 0), (0, 201169500), (82125000, 0)], [(0, 7125000), (42750000, 0)]] P y = (1562500 : ℝ) * (684*P^3*y/25 - 114*P^3/25 + 1314*P^2*y^2/25 - 402339*P^2*y/3125 + 62494*P^2/3125 + 819*P*y^3/25 - 808263*P*y^2/6250 + 37303*P*y/250 - 64824*P/3125 - 382473*y^3/6250 + 1650519*y^2/12500 - 44007313*y/781250 + 5190749/781250 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km3_5_hi_f11 {P y : ℝ}
    (hAlo : (421 / 500 : ℝ) ≤ P) (hAhi : P ≤ (8 / 9 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (12*P^3*y^2/5 - 12*P^3*y/5 + 24*P^2*y^3/5 - 9302*P^2*y^2/625 + 6302*P^2*y/625 + 12*P*y^4/5 + 56896*P*y^3/625 - 107228*P*y^2/1875 + 6808*P*y/1125 - 608*P/625 - 2802*y^4/625 - 53*y^3/25 - 12677689*y^2/937500 + 20264287*y/2812500 - 20482/78125 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 737352), (20264287, 0), (0, 38033067), (0, 5962500), (0, 12609000)], [(0, 2736000), (17020000, 0), (0, 160842000), (256032000, 0), (6750000, 0)], [(0, 0), (28359000, 0), (0, 41859000), (13500000, 0)], [(0, 0), (0, 6750000), (6750000, 0)]] P y := by
    by_cases hdeg : P = (8 / 9 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (8 / 9 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 737352), (20264287, 0), (0, 38033067), (0, 5962500), (0, 12609000)], [(0, 2736000), (17020000, 0), (0, 160842000), (256032000, 0), (6750000, 0)], [(0, 0), (28359000, 0), (0, 41859000), (13500000, 0)], [(0, 0), (0, 6750000), (6750000, 0)]]
        (0, 3789) (4500, 0) (4000, 0) (0, 4500) (0, 1) (0, 0) (9, 0) (9, 0) (0, 9) (0, 9)
        (8, 0) (0, 9) 4 114332861360692125000 1 1000 2812500
        [[116932507726500000, 653656370472994500, 1183307462329583403, 879466196156881500, 232873445128333500], [591980906942500000, 3119180877024445500, 5573975406988451454, 4170884843939238000, 1124100673814475000], [1199180796143000000, 5935114313411201000, 10375067570791921500, 7747978903631617500, 2108844850107897000], [1214963236177000000, 5626561875473000000, 9510331214700005500, 7000829747689011000, 1902097172285005500], [615645173062500000, 2656229403863250000, 4274817173214750000, 3043526827089750000, 809293884675750000], [124814333812500000, 499257335250000000, 748886002875000000, 499257335250000000, 124814333812500000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 737352), (20264287, 0), (0, 38033067), (0, 5962500), (0, 12609000)], [(0, 2736000), (17020000, 0), (0, 160842000), (256032000, 0), (6750000, 0)], [(0, 0), (28359000, 0), (0, 41859000), (13500000, 0)], [(0, 0), (0, 6750000), (6750000, 0)]] P y = (2812500 : ℝ) * (12*P^3*y^2/5 - 12*P^3*y/5 + 24*P^2*y^3/5 - 9302*P^2*y^2/625 + 6302*P^2*y/625 + 12*P*y^4/5 + 56896*P*y^3/625 - 107228*P*y^2/1875 + 6808*P*y/1125 - 608*P/625 - 2802*y^4/625 - 53*y^3/25 - 12677689*y^2/937500 + 20264287*y/2812500 - 20482/78125 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km3_5_hi_comb {P y : ℝ}
    (hAlo : (421 / 500 : ℝ) ≤ P) (hAhi : P ≤ (8 / 9 : ℝ))
    (hBlo : (1/9 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (114*P^3*y^2/25 - 114*P^3*y/25 + 219*P^2*y^3/25 - 89869*P^2*y^2/3125 + 62494*P^2*y/3125 + 273*P*y^4/50 + 458426*P*y^3/3125 - 1717619*P*y^2/18750 + 200392*P*y/28125 - 4864*P/3125 - 127491*y^4/12500 + 40049*y^3/12500 - 1190672*y^2/46875 + 16485161*y/1406250 - 163856/390625 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(0, 5898816), (164851610, 0), (0, 357201600), (45055125, 0), (0, 143427375)], [(0, 21888000), (100196000, 0), (0, 1288214250), (2062917000, 0), (76781250, 0)], [(0, 0), (281223000, 0), (0, 404410500), (123187500, 0)], [(0, 0), (0, 64125000), (64125000, 0)]] P y := by
    by_cases hdeg : P = (8 / 9 : ℝ)
    · subst hdeg
      have hy_eq : y = (1 / 9 : ℝ) := by linarith only [hBlo, hBhi]
      subst hy_eq
      simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; norm_num
    · have hstrict : P < (8 / 9 : ℝ) := lt_of_le_of_ne hAhi hdeg
      exact PS1D_PolyReflect.eval2_pos_of_bern_strict
        [[(0, 5898816), (164851610, 0), (0, 357201600), (45055125, 0), (0, 143427375)], [(0, 21888000), (100196000, 0), (0, 1288214250), (2062917000, 0), (76781250, 0)], [(0, 0), (281223000, 0), (0, 404410500), (123187500, 0)], [(0, 0), (0, 64125000), (64125000, 0)]]
        (0, 3789) (4500, 0) (4000, 0) (0, 4500) (0, 1) (0, 0) (9, 0) (9, 0) (0, 9) (0, 9)
        (8, 0) (0, 9) 4 914662890885537000000 1 1000 14062500
        [[6412615973964000000, 36263277128469582000, 65154746937270197628, 47583689573588598918, 12278771009287205463], [32802329333380000000, 174211580677593858000, 310101278661925155504, 229628620462777624224, 60935798422204935534], [67133285034368000000, 333878817303560276000, 582873804051460302000, 433082282040471213000, 116954010258203187000], [68710610964952000000, 318977733846446000000, 539266728648102700000, 396442699616675400000, 107443093850066700000], [35167604290500000000, 151849480094010000000, 244542814539030000000, 174207605958030000000, 46346667222510000000], [7200565000500000000, 28802260002000000000, 43203390003000000000, 28802260002000000000, 7200565000500000000]] P y
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
        (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hstrict])
        (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(0, 5898816), (164851610, 0), (0, 357201600), (45055125, 0), (0, 143427375)], [(0, 21888000), (100196000, 0), (0, 1288214250), (2062917000, 0), (76781250, 0)], [(0, 0), (281223000, 0), (0, 404410500), (123187500, 0)], [(0, 0), (0, 64125000), (64125000, 0)]] P y = (14062500 : ℝ) * (114*P^3*y^2/25 - 114*P^3*y/25 + 219*P^2*y^3/25 - 89869*P^2*y^2/3125 + 62494*P^2*y/3125 + 273*P*y^4/50 + 458426*P*y^3/3125 - 1717619*P*y^2/18750 + 200392*P*y/28125 - 4864*P/3125 - 127491*y^4/12500 + 40049*y^3/12500 - 1190672*y^2/46875 + 16485161*y/1406250 - 163856/390625 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km3_6_lo_f11 {P y : ℝ}
    (hAlo : (8 / 9 : ℝ) ≤ P) (hAhi : P ≤ (237 / 250 : ℝ))
    (hBlo : (1/3 - P/3 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (72*P^3*y/5 - 12*P^3/5 + 144*P^2*y^2/5 - 40812*P^2*y/625 + 6302*P^2/625 + 72*P*y^3/5 - 56124*P*y^2/625 + 53332*P*y/625 - 7104*P/625 - 16812*y^3/625 + 8406*y^2/125 - 20153*y/625 + 1259669/312500 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(1259669, 0), (0, 10076500), (21015000, 0), (0, 8406000)], [(0, 3552000), (26666000, 0), (0, 28062000), (4500000, 0)], [(3151000, 0), (0, 20406000), (9000000, 0)], [(0, 750000), (4500000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(1259669, 0), (0, 10076500), (21015000, 0), (0, 8406000)], [(0, 3552000), (26666000, 0), (0, 28062000), (4500000, 0)], [(3151000, 0), (0, 20406000), (9000000, 0)], [(0, 750000), (4500000, 0)]]
      (0, 2000) (2250, 0) (2133, 0) (0, 2250) (0, 1) (1, 0) (3, 0) (3, 0) (0, 3) (0, 3)
      (2, 0) (0, 2) 3 769853111430375 4 1000 312500
      [[57622765296875, 213028264640625, 262275608390625, 105768609046875], [230525982000000, 826504016625000, 986682998250000, 388123457625000], [348186278814750, 1210451943251250, 1401723535088250, 537280965843750], [235396830209976, 793965409766928, 892627551387000, 333265995000000], [60108761686815, 196974199265445, 215311406158125, 78339877734375]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(1259669, 0), (0, 10076500), (21015000, 0), (0, 8406000)], [(0, 3552000), (26666000, 0), (0, 28062000), (4500000, 0)], [(3151000, 0), (0, 20406000), (9000000, 0)], [(0, 750000), (4500000, 0)]] P y = (312500 : ℝ) * (72*P^3*y/5 - 12*P^3/5 + 144*P^2*y^2/5 - 40812*P^2*y/625 + 6302*P^2/625 + 72*P*y^3/5 - 56124*P*y^2/625 + 53332*P*y/625 - 7104*P/625 - 16812*y^3/625 + 8406*y^2/125 - 20153*y/625 + 1259669/312500 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

lemma cert_d8_km3_6_lo_comb {P y : ℝ}
    (hAlo : (8 / 9 : ℝ) ≤ P) (hAhi : P ≤ (237 / 250 : ℝ))
    (hBlo : (1/3 - P/3 : ℝ) ≤ y) (hBhi : y ≤ (1 - P : ℝ)) :
    0 < (684*P^3*y/25 - 114*P^3/25 + 1314*P^2*y^2/25 - 402339*P^2*y/3125 + 62494*P^2/3125 + 819*P*y^3/25 - 808263*P*y^2/6250 + 37303*P*y/250 - 64824*P/3125 - 382473*y^3/6250 + 1650519*y^2/12500 - 44007313*y/781250 + 5190749/781250 : ℝ) := by
  have hpos : 0 < PS1D_PolyReflect.eval2 [[(10381498, 0), (0, 88014626), (206314875, 0), (0, 95618250)], [(0, 32412000), (233143750, 0), (0, 202065750), (51187500, 0)], [(31247000, 0), (0, 201169500), (82125000, 0)], [(0, 7125000), (42750000, 0)]] P y :=
    PS1D_PolyReflect.eval2_pos_of_bern_strict
      [[(10381498, 0), (0, 88014626), (206314875, 0), (0, 95618250)], [(0, 32412000), (233143750, 0), (0, 202065750), (51187500, 0)], [(31247000, 0), (0, 201169500), (82125000, 0)], [(0, 7125000), (42750000, 0)]]
      (0, 2000) (2250, 0) (2133, 0) (0, 2250) (0, 1) (1, 0) (3, 0) (3, 0) (0, 3) (0, 3)
      (2, 0) (0, 2) 3 769853111430375 2 1000 1562500
      [[1252307716718750, 3472466668406250, 3768652405406250, 1523434328718750], [5471561139520500, 14973312778852500, 15236603953393500, 5676123052561500], [9019999696919625, 24664176302970375, 24063661379361375, 8369960188928625], [6639055755658182, 18322778937973428, 17526784038461550, 5825020633262712], [1838204033997330, 5159081712903570, 4930862999100750, 1607571753468030]] P y
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBlo])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hBhi])
      (by simp only [PS1D_PolyReflect.npVal, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; linarith only [hAlo, hAhi])
      (by decide) (by decide) (by decide) rfl
  have hbr : PS1D_PolyReflect.eval2 [[(10381498, 0), (0, 88014626), (206314875, 0), (0, 95618250)], [(0, 32412000), (233143750, 0), (0, 202065750), (51187500, 0)], [(31247000, 0), (0, 201169500), (82125000, 0)], [(0, 7125000), (42750000, 0)]] P y = (1562500 : ℝ) * (684*P^3*y/25 - 114*P^3/25 + 1314*P^2*y^2/25 - 402339*P^2*y/3125 + 62494*P^2/3125 + 819*P*y^3/25 - 808263*P*y^2/6250 + 37303*P*y/250 - 64824*P/3125 - 382473*y^3/6250 + 1650519*y^2/12500 - 44007313*y/781250 + 5190749/781250 : ℝ) := by
    simp only [PS1D_PolyReflect.eval2, PS1D_PolyReflect.eval1, PS1D_PolyReflect.npVal]; ring
  exact pos_of_mul_pos_right (hbr ▸ hpos) (by positivity)

end MathStudio.PS1D_Wave3B_Certs
