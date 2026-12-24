import MathStudio.Solutions.PS1D_Certs_06
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathStudio.PS1D_Wave3B_Dispatch

lemma lemma8_lam_split {lam lam0 f1_0 f1_1 f2_0 f2_1 : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hf11 : 0 < f1_1) (hf1l : 0 < (1 - lam0) * f1_0 + lam0 * f1_1)
    (hf20 : 0 < f2_0) (hf2l : 0 < (1 - lam0) * f2_0 + lam0 * f2_1) :
    0 < (1 - lam) * f1_0 + lam * f1_1 ∨ 0 < (1 - lam) * f2_0 + lam * f2_1 := by
  by_cases hcmp : lam0 ≤ lam
  · left
    by_cases h1 : lam0 < 1
    · have hid : (1 - lam0) * ((1 - lam) * f1_0 + lam * f1_1) =
          (1 - lam) * ((1 - lam0) * f1_0 + lam0 * f1_1) + (lam - lam0) * f1_1 := by ring
      have hpos : 0 < (1 - lam0) * ((1 - lam) * f1_0 + lam * f1_1) := by
        have ha : 0 ≤ 1 - lam := by linarith
        have hb : 0 ≤ lam - lam0 := by linarith
        by_cases hEq : lam = 1
        · rw [hEq] at hid ⊢; nlinarith only [hid, h1, hf11]
        · have hap : 0 < 1 - lam := lt_of_le_of_ne ha (Ne.symm (sub_ne_zero.mpr (Ne.symm hEq)))
          nlinarith only [hid, hap, hb, hf1l, hf11]
      exact pos_of_mul_pos_right hpos (by linarith)
    · have hle : lam = 1 := by linarith
      rw [hle]; linarith
  · push_neg at hcmp
    right
    by_cases h0 : 0 < lam0
    · have hid : lam0 * ((1 - lam) * f2_0 + lam * f2_1) =
          (lam0 - lam) * f2_0 + lam * ((1 - lam0) * f2_0 + lam0 * f2_1) := by ring
      have hpos : 0 < lam0 * ((1 - lam) * f2_0 + lam * f2_1) := by
        have ha : 0 < lam0 - lam := by linarith
        nlinarith only [hid, ha, hlam0, hf20, hf2l]
      exact pos_of_mul_pos_right hpos (le_of_lt h0)
    · linarith

lemma lemma8_L0_mul {c a d : ℝ} (hd : d ≠ 0) :
    (c * (1 + a / d)) * d = c * (d + a) := by
  rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hd]

lemma combine_lam_f1 {lam0 f1_0 f1_1 D10 D11 Dp0 Eres Lden K10 K11 a b c Ktot : ℝ}
    (hDrel : D10 = D11 * Dp0)
    (halg : c * Eres = a * (Lden * (1 - lam0) * (K10 * (f1_0 * D10))) +
                       b * (Lden * lam0 * (K11 * (f1_1 * D11)) * Dp0))
    (hk1 : Ktot = Lden * a * K10) (hk2 : Ktot = Lden * b * K11)
    (hKtot : 0 < Ktot) (hc_pos : 0 < c) (hE : 0 < Eres) (hD10 : 0 < D10) :
    0 < (1 - lam0) * f1_0 + lam0 * f1_1 := by
  have hlin : Ktot * (((1 - lam0) * f1_0 + lam0 * f1_1) * D10) = c * Eres := by
    rw [halg, hDrel]
    calc Ktot * (((1 - lam0) * f1_0 + lam0 * f1_1) * (D11 * Dp0))
        = Ktot * ((1 - lam0) * f1_0 * (D11 * Dp0)) + Ktot * (lam0 * f1_1 * (D11 * Dp0)) := by ring
      _ = (Lden * a * K10) * ((1 - lam0) * f1_0 * (D11 * Dp0)) +
          (Lden * b * K11) * (lam0 * f1_1 * (D11 * Dp0)) := by
        exact congrArg₂ (· + ·) (by rw [hk1]) (by rw [hk2])
      _ = a * (Lden * (1 - lam0) * (K10 * (f1_0 * (D11 * Dp0)))) +
          b * (Lden * lam0 * (K11 * (f1_1 * D11)) * Dp0) := by ring
  exact pos_of_mul_pos_left (pos_of_mul_pos_right (hlin.symm ▸ mul_pos hc_pos hE) (le_of_lt hKtot)) (le_of_lt hD10)

lemma combine_lam_f2 {lam0 f2_0 f2_1 D20 D21 Dmul Eres Lden K20 K21 a b c Ktot : ℝ}
    (hDrel : D21 = D20 * Dmul)
    (halg : c * Eres = a * (Lden * (1 - lam0) * (K20 * (f2_0 * D20)) * Dmul) +
                       b * (Lden * lam0 * (K21 * (f2_1 * D21))))
    (hk1 : Ktot = Lden * a * K20) (hk2 : Ktot = Lden * b * K21)
    (hKtot : 0 < Ktot) (hc_pos : 0 < c) (hE : 0 < Eres) (hD21 : 0 < D21) :
    0 < (1 - lam0) * f2_0 + lam0 * f2_1 := by
  have hlin : Ktot * (((1 - lam0) * f2_0 + lam0 * f2_1) * D21) = c * Eres := by
    rw [halg, hDrel]
    calc Ktot * (((1 - lam0) * f2_0 + lam0 * f2_1) * (D20 * Dmul))
        = Ktot * ((1 - lam0) * f2_0 * (D20 * Dmul)) + Ktot * (lam0 * f2_1 * (D20 * Dmul)) := by ring
      _ = (Lden * a * K20) * ((1 - lam0) * f2_0 * (D20 * Dmul)) +
          (Lden * b * K21) * (lam0 * f2_1 * (D20 * Dmul)) := by
        exact congrArg₂ (· + ·) (by rw [hk1]) (by rw [hk2])
      _ = a * (Lden * (1 - lam0) * (K20 * (f2_0 * D20)) * Dmul) +
          b * (Lden * lam0 * (K21 * (f2_1 * (D20 * Dmul)))) := by ring
  exact pos_of_mul_pos_left (pos_of_mul_pos_right (hlin.symm ▸ mul_pos hc_pos hE) (le_of_lt hKtot)) (le_of_lt hD21)

lemma combine_h21 {F D EL ED Q21 EQ E21 KL KD KQ K21 a b c : ℝ}
    (hraw : F * D = (1 / KL) * EL - Q21 * ((1 / KD) * ED))
    (hQ : KQ * Q21 = EQ)
    (halg : c * E21 = a * EL - b * (EQ * ED))
    (hc : c ≠ 0)
    (hk1 : c * K21 / KL = a) (hk2 : c * K21 / KD = b * KQ) :
    K21 * (F * D) = E21 := by
  apply mul_left_cancel₀ hc
  rw [halg, ← hQ, hraw]
  have h1 : c * (K21 * ((1 / KL) * EL)) = (c * K21 / KL) * EL := by ring
  have h2 : c * (K21 * (Q21 * ((1 / KD) * ED))) = (c * K21 / KD) * (Q21 * ED) := by ring
  calc c * (K21 * ((1 / KL) * EL - Q21 * ((1 / KD) * ED)))
      = c * (K21 * ((1 / KL) * EL)) - c * (K21 * (Q21 * ((1 / KD) * ED))) := by ring
    _ = (c * K21 / KL) * EL - (c * K21 / KD) * (Q21 * ED) := by rw [h1, h2]
    _ = a * EL - (b * KQ) * (Q21 * ED) := by rw [hk1, hk2]
    _ = a * EL - b * (KQ * Q21 * ED) := by ring

lemma combine_sub_pos {F D A B C E Eres KA KB KC KD c1 c2 ct Ktot : ℝ}
    (hfact : F * D = A * B - C * E)
    (halg : ct * Eres = c1 * (KA * A * (KB * B)) - c2 * (KC * C * (KD * E)))
    (hk1 : Ktot = c1 * KA * KB) (hk2 : Ktot = c2 * KC * KD)
    (hKtot : 0 < Ktot) (hct : 0 < ct) (hE : 0 < Eres) (hD : 0 < D) :
    0 < F := by
  have hlin : Ktot * (F * D) = ct * Eres := by
    rw [halg, hfact]
    calc Ktot * (A * B - C * E)
        = Ktot * (A * B) - Ktot * (C * E) := by ring
      _ = (c1 * KA * KB) * (A * B) - (c2 * KC * KD) * (C * E) :=
        congrArg₂ (· - ·) (by rw [hk1]) (by rw [hk2])
      _ = c1 * (KA * A * (KB * B)) - c2 * (KC * C * (KD * E)) := by ring
  exact pos_of_mul_pos_left (pos_of_mul_pos_right (hlin.symm ▸ mul_pos hct hE) (le_of_lt hKtot)) (le_of_lt hD)

end MathStudio.PS1D_Wave3B_Dispatch
