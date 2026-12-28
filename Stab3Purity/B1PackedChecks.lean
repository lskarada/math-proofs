module

public import Stab3Purity.B1PackedRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity.B1

lemma checkRepPackedOrb_8 : checkRepPackedOrb 8 = true := by rfl
lemma checkRepPackedOrb_9 : checkRepPackedOrb 9 = true := by rfl
lemma checkRepPackedOrb_10 : checkRepPackedOrb 10 = true := by rfl
lemma checkRepPackedOrb_11 : checkRepPackedOrb 11 = true := by rfl
lemma checkRepPackedOrb_12 : checkRepPackedOrb 12 = true := by rfl
lemma checkRepPackedOrb_13 : checkRepPackedOrb 13 = true := by rfl
lemma checkRepPackedOrb_14 : checkRepPackedOrb 14 = true := by rfl
lemma checkRepPackedOrb_15 : checkRepPackedOrb 15 = true := by rfl

lemma repPackedGet_eq (a : Fin K) (c : ℕ) (hc : c < nChunks) :
    repPackedGet a.1 c =
      packRepChunk4 a.1 (makePowQuad (pow2Fast b_PP) (pow2Fast b_DP) (pow2Fast b_RR) 7 1 [])
        (128 * c) (min N (128 * (c + 1))) := by
  have h : checkRepPackedOrb a.1 = true := by
    fin_cases a
    · exact checkRepPackedOrb_0
    · exact checkRepPackedOrb_1
    · exact checkRepPackedOrb_2
    · exact checkRepPackedOrb_3
    · exact checkRepPackedOrb_4
    · exact checkRepPackedOrb_5
    · exact checkRepPackedOrb_6
    · exact checkRepPackedOrb_7
    · exact checkRepPackedOrb_8
    · exact checkRepPackedOrb_9
    · exact checkRepPackedOrb_10
    · exact checkRepPackedOrb_11
    · exact checkRepPackedOrb_12
    · exact checkRepPackedOrb_13
    · exact checkRepPackedOrb_14
    · exact checkRepPackedOrb_15
  unfold checkRepPackedOrb at h
  rw [forceNat_eq, forceNat_eq, forceNat_eq, forceList_eq] at h
  have hc' := allRangePow2_spec 5 0 nChunks _ h c (Nat.zero_le _) hc (lt_of_lt_of_le hc (by decide))
  exact repPackedEq_spec _ _ hc'

def packVertChunk4Aux (w : List ℕ) (b : ℕ) (sg : Bool) (lo0 hi0 : ℕ) : List PowQuad → ℕ → ℕ → VertPack4
  | [], lo, hi =>
    if lo < hi then
      match applyWordNode w (lo0 + hi0 - 1 - lo) false with
      | (j', sgj) =>
        match repSymLookup b j' with
        | 0 => ⟨M_P, M_P, M_D, M_R, M_P, M_R, M_D⟩
        | v' + 1 =>
          forceNat (symShiftVal (flipSymIdx (xor sg sgj) (v' + 1))) fun sv =>
          forceNat (sv &&& shMaskP) fun pv =>
          forceNat ((sv >>> shBitsP) &&& shMaskR) fun rv =>
          forceNat (sv >>> shBitsPR) fun dv =>
          ⟨pv, pv, dv, rv, pv, rv, dv⟩
    else ⟨0, 0, 0, 0, 0, 0, 0⟩
  | ⟨half, p1, p2, p3⟩ :: ps, lo, hi =>
    let mid := lo + half
    if hi ≤ mid then packVertChunk4Aux w b sg lo0 hi0 ps lo hi
    else
      match packVertChunk4Aux w b sg lo0 hi0 ps lo mid, packVertChunk4Aux w b sg lo0 hi0 ps mid hi with
      | ⟨lp1, lp2, ld2, lr2, lsP, lsR, lsD⟩, ⟨rp1, rp2, rd2, rr2, rsP, rsR, rsD⟩ =>
        ⟨lp1 + p1 * rp1, lp2 + p2 * rp2, ld2 + p2 * rd2, lr2 + p3 * rr2,
         lsP + rsP, lsR + rsR, lsD + rsD⟩

lemma packVertChunk4Aux_spec (ci : ℕ) (hci : ci < C_cov) (lo0 hi0 : ℕ) (hhi0N : hi0 ≤ N) :
    ∀ (ps : List PowQuad), IsValidPowQuad (2 ^ b_PP) (2 ^ b_DP) (2 ^ b_RR) ps →
    ∀ (lo hi : ℕ), lo0 ≤ lo → hi ≤ hi0 →
      let res := packVertChunk4Aux (coverWTree.get ci) (coverVertOrbNat ci) (coverVertSg ci) lo0 hi0 ps lo hi
      res.p1 = kronShiftPack b_PP (fun j => (vertEntryZ P_Z_tree ci (lo0 + hi0 - 1 - j) + (M_P : ℤ)).toNat) ps.length lo hi ∧
      res.p2 = kronShiftPack b_DP (fun j => (vertEntryZ P_Z_tree ci (lo0 + hi0 - 1 - j) + (M_P : ℤ)).toNat) ps.length lo hi ∧
      res.d2 = kronShiftPack b_DP (fun j => (vertEntryZ Delta_Z_tree ci (lo0 + hi0 - 1 - j) + (M_D : ℤ)).toNat) ps.length lo hi ∧
      res.r2 = kronShiftPack b_RR (fun j => (vertEntryZ R_Z_tree ci (lo0 + hi0 - 1 - j) + (M_R : ℤ)).toNat) ps.length lo hi ∧
      res.sP = sumNatPow2 (fun j => (vertEntryZ P_Z_tree ci (lo0 + hi0 - 1 - j) + (M_P : ℤ)).toNat) ps.length lo hi ∧
      res.sR = sumNatPow2 (fun j => (vertEntryZ R_Z_tree ci (lo0 + hi0 - 1 - j) + (M_R : ℤ)).toNat) ps.length lo hi ∧
      res.sD = sumNatPow2 (fun j => (vertEntryZ Delta_Z_tree ci (lo0 + hi0 - 1 - j) + (M_D : ℤ)).toNat) ps.length lo hi := by
  intro ps
  induction ps with
  | nil =>
    intro _ lo hi hlo0 hhi0
    dsimp only; unfold packVertChunk4Aux kronShiftPack sumNatPow2; simp only [List.length_nil]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      have hs := vertShift_eq ci hci ⟨lo0 + hi0 - 1 - lo, by omega⟩
      dsimp only [Fin.val_mk] at hs
      cases hwn : applyWordNode (coverWTree.get ci) (lo0 + hi0 - 1 - lo) false with
      | mk j' sgj =>
        rw [hwn] at hs; dsimp only at hs ⊢
        cases hv : repSymLookup (coverVertOrbNat ci) j' with
        | zero =>
          rw [hv] at hs; simp only [beq_self_eq_true, ↓reduceIte] at hs
          exact ⟨hs.1, hs.1, hs.2.2, hs.2.1, hs.1, hs.2.1, hs.2.2⟩
        | succ v' =>
          dsimp only; simp only [forceNat_eq]
          rw [hv] at hs
          have hbv : (v' + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero v')
          simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hs
          exact ⟨hs.1, hs.1, hs.2.2, hs.2.1, hs.1, hs.2.1, hs.2.2⟩
    · simp [hlt]
  | cons q qs ih =>
    intro hval lo hi hlo0 hhi0
    rcases q with ⟨half, p1, p2, p3⟩
    obtain ⟨hh, hp1, hp2, hp3, hqs⟩ := hval
    dsimp only at hh hp1 hp2 hp3 ⊢
    unfold packVertChunk4Aux kronShiftPack; simp only [List.length_cons, sumNatPow2, hh]
    by_cases hmid : hi ≤ lo + 2 ^ qs.length
    · simp only [hmid, ↓reduceIte]; exact ih hqs lo hi hlo0 hhi0
    · simp only [hmid, ↓reduceIte]
      have h1 := ih hqs lo (lo + 2 ^ qs.length) hlo0 (by omega)
      have h2 := ih hqs (lo + 2 ^ qs.length) hi (le_trans hlo0 (Nat.le_add_right _ _)) hhi0
      cases hl : packVertChunk4Aux (coverWTree.get ci) (coverVertOrbNat ci) (coverVertSg ci) lo0 hi0 qs lo (lo + 2 ^ qs.length) with
      | mk lp1 lp2 ld2 lr2 lsP lsR lsD =>
        cases hr : packVertChunk4Aux (coverWTree.get ci) (coverVertOrbNat ci) (coverVertSg ci) lo0 hi0 qs (lo + 2 ^ qs.length) hi with
        | mk rp1 rp2 rd2 rr2 rsP rsR rsD =>
          rw [hl] at h1; rw [hr] at h2; dsimp only at h1 h2 ⊢
          exact ⟨by rw [h1.1, h2.1, hp1, ← pow_mul, mul_comm],
                 by rw [h1.2.1, h2.2.1, hp2, ← pow_mul, mul_comm],
                 by rw [h1.2.2.1, h2.2.2.1, hp2, ← pow_mul, mul_comm],
                 by rw [h1.2.2.2.1, h2.2.2.2.1, hp3, ← pow_mul, mul_comm],
                 by rw [h1.2.2.2.2.1, h2.2.2.2.2.1],
                 by rw [h1.2.2.2.2.2.1, h2.2.2.2.2.2.1],
                 by rw [h1.2.2.2.2.2.2, h2.2.2.2.2.2.2]⟩

lemma sum_Ico_rev_nat (f : ℕ → ℕ) (lo hi : ℕ) :
    ∑ j ∈ Finset.Ico lo hi, f (lo + hi - 1 - j) = ∑ j ∈ Finset.Ico lo hi, f j := by
  refine Finset.sum_bij (fun j _ => lo + hi - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj; have := Finset.mem_Ico.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro x hx y hy h; have := Finset.mem_Ico.mp hx; have := Finset.mem_Ico.mp hy; omega
  · intro y hy; have := Finset.mem_Ico.mp hy; refine ⟨lo + hi - 1 - y, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

def addQuadAcc : List QuadAcc → List QuadAcc → List QuadAcc
  | ⟨a1, a2, a3, a4⟩ :: as, ⟨b1, b2, b3, b4⟩ :: bs => ⟨a1 + b1, a2 + b2, a3 + b3, a4 + b4⟩ :: addQuadAcc as bs
  | _, _ => []

lemma addQuadAcc_length : ∀ (l₁ l₂ : List QuadAcc), l₁.length = l₂.length → (addQuadAcc l₁ l₂).length = l₁.length := by
  intro l₁; induction l₁ with
  | nil => intro l₂ h; cases l₂ <;> simp_all [addQuadAcc]
  | cons a as ih =>
    intro l₂ h; rcases a with ⟨a1, a2, a3, a4⟩
    cases l₂ with | nil => simp at h | cons b bs => rcases b with ⟨b1, b2, b3, b4⟩; simp [addQuadAcc, ih bs (by simpa using h)]

lemma addQuadAcc_getElem : ∀ (l₁ l₂ : List QuadAcc) (h : l₁.length = l₂.length) (i : ℕ) (hi : i < l₁.length),
    (addQuadAcc l₁ l₂)[i]'(by rw [addQuadAcc_length l₁ l₂ h]; exact hi) =
      ⟨l₁[i].dPP + (l₂[i]'(h ▸ hi)).dPP, l₁[i].dPD + (l₂[i]'(h ▸ hi)).dPD,
       l₁[i].dDP + (l₂[i]'(h ▸ hi)).dDP, l₁[i].dRR + (l₂[i]'(h ▸ hi)).dRR⟩ := by
  intro l₁; induction l₁ with
  | nil => intro _ _ _ hi; simp at hi
  | cons a as ih =>
    intro l₂ h i hi; rcases a with ⟨a1, a2, a3, a4⟩
    cases l₂ with
    | nil => simp at h
    | cons b bs =>
      rcases b with ⟨b1, b2, b3, b4⟩
      cases i with
      | zero => rfl
      | succ j => exact ih bs (by simpa using h) j (by simpa using hi)

def evalVertChunks (B1 B2 B3 q127_1 q127_2 q127_3 : ℕ) (pows : List PowQuad)
    (w : List ℕ) (b : ℕ) (sg : Bool) (ps : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → (List QuadAcc × ℕ × ℕ × ℕ)
  | 0, c, lo, hi =>
    if lo < hi then
      forceNat c fun c' =>
      let m := hi - lo
      forceNat (if m == 128 then q127_1 else pow2Fast (b_PP * (m - 1))) fun q1 =>
      forceNat (if m == 128 then q127_2 else pow2Fast (b_DP * (m - 1))) fun q2 =>
      forceNat (if m == 128 then q127_3 else pow2Fast (b_RR * (m - 1))) fun q3 =>
      match packVertChunk4Aux w b sg lo hi pows lo hi with
      | ⟨vp1, vp2, vd2, vr2, vsP, vsR, vsD⟩ =>
        forceNat vp1 fun vp1' =>
        forceNat vp2 fun vp2' =>
        forceNat vd2 fun vd2' =>
        forceNat vr2 fun vr2' =>
        let ds := ps.map fun p =>
          match repPackedGet p.1 c' with
          | ⟨rp1, rp2, rd2, rr2⟩ =>
            ⟨kronShiftDotFast B1 q1 rp1 vp1',
             kronShiftDotFast B2 q2 rp2 vd2',
             kronShiftDotFast B2 q2 rd2 vp2',
             kronShiftDotFast B3 q3 rr2 vr2'⟩
        (ds, vsP, vsR, vsD)
    else (ps.map fun _ => ⟨0, 0, 0, 0⟩, 0, 0, 0)
  | k + 1, c, lo, hi =>
    let mid := lo + 2 ^ (k + 7)
    if hi ≤ mid then evalVertChunks B1 B2 B3 q127_1 q127_2 q127_3 pows w b sg ps k c lo hi
    else
      match evalVertChunks B1 B2 B3 q127_1 q127_2 q127_3 pows w b sg ps k c lo mid,
            evalVertChunks B1 B2 B3 q127_1 q127_2 q127_3 pows w b sg ps k (c + 2 ^ k) mid hi with
      | (ds1, sp1, sr1, sd1), (ds2, sp2, sr2, sd2) => (addQuadAcc ds1 ds2, sp1 + sp2, sr1 + sr2, sd1 + sd2)

lemma certConsts_props :
    0 < D_P ∧ 0 < D_R ∧ 0 < D_Q ∧ 0 < D_Delta ∧ 0 < eps_den ∧ 0 < L_RR ∧
    m_RR * (D_R * D_R) = L_RR ∧ m_P * (eps_den * D_P) = eps_num * L_RR ∧
    m_Delta * D_Delta = L_RR ∧ m_Q * D_Q = L_RR ∧
    b_PP < 4096 ∧ b_DP < 4096 ∧ b_RR < 4096 ∧
    (2 ^ 7) * (2 * M_P) * (2 * M_P) < 2 ^ b_PP ∧
    (2 ^ 7) * (2 * M_P) * (2 * M_D) < 2 ^ b_DP ∧
    (2 ^ 7) * (2 * M_D) * (2 * M_P) < 2 ^ b_DP ∧
    (2 ^ 7) * (2 * M_R) * (2 * M_R) < 2 ^ b_RR ∧
    (∀ s : Fin M_sym, -(M_P : ℤ) < P_Z s.1 ∧ P_Z s.1 < (M_P : ℤ)) ∧
    (∀ s : Fin M_sym, -(M_R : ℤ) < R_Z s.1 ∧ R_Z s.1 < (M_R : ℤ)) ∧
    (∀ s : Fin M_sym, -(M_D : ℤ) < Delta_Z s.1 ∧ Delta_Z s.1 < (M_D : ℤ)) := by
  have h := checkCertConsts_true
  unfold checkCertConsts at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, hb1⟩, hb2⟩, hb3⟩, h11⟩, h12⟩, h13⟩, h14⟩, hall⟩ := h
  rw [pow2Fast_eq b_PP (by omega)] at h11
  rw [pow2Fast_eq b_DP (by omega)] at h12 h13
  rw [pow2Fast_eq b_RR (by omega)] at h14
  have hP : ∀ s : Fin M_sym, -(M_P : ℤ) < P_Z s.1 ∧ P_Z s.1 < (M_P : ℤ) := fun s => by
    have hs := allRangePow2_spec 10 0 M_sym _ hall s.1 (Nat.zero_le _) s.2 (lt_of_lt_of_le s.2 (by decide))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1.1
  have hR : ∀ s : Fin M_sym, -(M_R : ℤ) < R_Z s.1 ∧ R_Z s.1 < (M_R : ℤ) := fun s => by
    have hs := allRangePow2_spec 10 0 M_sym _ hall s.1 (Nat.zero_le _) s.2 (lt_of_lt_of_le s.2 (by decide))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1.2
  have hD : ∀ s : Fin M_sym, -(M_D : ℤ) < Delta_Z s.1 ∧ Delta_Z s.1 < (M_D : ℤ) := fun s => by
    have hs := allRangePow2_spec 10 0 M_sym _ hall s.1 (Nat.zero_le _) s.2 (lt_of_lt_of_le s.2 (by decide))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.2
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hb1, hb2, hb3, h11, h12, h13, h14, hP, hR, hD⟩

lemma evalVertChunks_spec (B1 B2 B3 q127_1 q127_2 q127_3 : ℕ) (pows : List PowQuad)
    (hB1 : B1 = 2 ^ b_PP) (hB2 : B2 = 2 ^ b_DP) (hB3 : B3 = 2 ^ b_RR)
    (hq127_1 : q127_1 = 2 ^ (b_PP * 127)) (hq127_2 : q127_2 = 2 ^ (b_DP * 127)) (hq127_3 : q127_3 = 2 ^ (b_RR * 127))
    (hpows_eq : pows = makePowQuad (pow2Fast b_PP) (pow2Fast b_DP) (pow2Fast b_RR) 7 1 [])
    (hpows_len : pows.length = 7) (hpows_val : IsValidPowQuad (2 ^ b_PP) (2 ^ b_DP) (2 ^ b_RR) pows)
    (ci : ℕ) (hci : ci < C_cov) (ps : List (ℕ × ℕ)) (hps_a : ∀ p ∈ ps, p.1 < K) :
    ∀ (k c lo hi : ℕ), lo = 128 * c → hi = min N (128 * (c + 2 ^ k)) → lo ≤ hi →
      let res := evalVertChunks B1 B2 B3 q127_1 q127_2 q127_3 pows (coverWTree.get ci) (coverVertOrbNat ci) (coverVertSg ci) ps k c lo hi
      ∃ (hlen : res.1.length = ps.length),
        res.2.1 = (∑ j ∈ Finset.Ico lo hi, (vertEntryZ P_Z_tree ci j + (M_P : ℤ)).toNat) ∧
        res.2.2.1 = (∑ j ∈ Finset.Ico lo hi, (vertEntryZ R_Z_tree ci j + (M_R : ℤ)).toNat) ∧
        res.2.2.2 = (∑ j ∈ Finset.Ico lo hi, (vertEntryZ Delta_Z_tree ci j + (M_D : ℤ)).toNat) ∧
        ∀ (idx : ℕ) (hidx : idx < ps.length),
          let a := ps[idx].1
          let acc := res.1[idx]'(hlen ▸ hidx)
          acc.dPP = kronChunkSum b_PP 7 (fun l h => kronShiftPack b_PP (fun j => (repEntryZ P_Z_tree a j + (M_P : ℤ)).toNat) 7 l h) (fun l h => kronShiftPack b_PP (fun j => (vertEntryZ P_Z_tree ci (l + h - 1 - j) + (M_P : ℤ)).toNat) 7 l h) k lo hi ∧
          acc.dPD = kronChunkSum b_DP 7 (fun l h => kronShiftPack b_DP (fun j => (repEntryZ P_Z_tree a j + (M_P : ℤ)).toNat) 7 l h) (fun l h => kronShiftPack b_DP (fun j => (vertEntryZ Delta_Z_tree ci (l + h - 1 - j) + (M_D : ℤ)).toNat) 7 l h) k lo hi ∧
          acc.dDP = kronChunkSum b_DP 7 (fun l h => kronShiftPack b_DP (fun j => (repEntryZ Delta_Z_tree a j + (M_D : ℤ)).toNat) 7 l h) (fun l h => kronShiftPack b_DP (fun j => (vertEntryZ P_Z_tree ci (l + h - 1 - j) + (M_P : ℤ)).toNat) 7 l h) k lo hi ∧
          acc.dRR = kronChunkSum b_RR 7 (fun l h => kronShiftPack b_RR (fun j => (repEntryZ R_Z_tree a j + (M_R : ℤ)).toNat) 7 l h) (fun l h => kronShiftPack b_RR (fun j => (vertEntryZ R_Z_tree ci (l + h - 1 - j) + (M_R : ℤ)).toNat) 7 l h) k lo hi := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hb1, hb2, hb3, _⟩ := certConsts_props
  intro k
  induction k with
  | zero =>
    intro c lo hi hlo hhi_eq hle
    have hhiN : hi ≤ N := by rw [hhi_eq]; exact Nat.min_le_left _ _
    have hhi : hi ≤ lo + 2 ^ 7 := by rw [hlo, hhi_eq]; have := Nat.min_le_right N (128 * (c + 2 ^ 0)); omega
    unfold evalVertChunks; dsimp only
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte, forceNat_eq]
      have hc_lt : c < nChunks := by have h1 : 128 * c < N := by omega
                                     dsimp [N, nChunks] at h1 ⊢; omega
      have hpv := packVertChunk4Aux_spec ci hci lo hi hhiN pows hpows_val lo hi (le_refl _) (le_refl _)
      cases hvc : packVertChunk4Aux (coverWTree.get ci) (coverVertOrbNat ci) (coverVertSg ci) lo hi pows lo hi with
      | mk vp1 vp2 vd2 vr2 vsP vsR vsD =>
        rw [hvc] at hpv; dsimp only at hpv ⊢
        rw [hpows_len] at hpv
        refine ⟨by simp, ?_, ?_, ?_, ?_⟩
        · rw [hpv.2.2.2.2.1, sumNatPow2_spec _ 7 lo hi hle hhi]; exact sum_Ico_rev_nat (fun j => (vertEntryZ P_Z_tree ci j + (M_P : ℤ)).toNat) lo hi
        · rw [hpv.2.2.2.2.2.1, sumNatPow2_spec _ 7 lo hi hle hhi]; exact sum_Ico_rev_nat (fun j => (vertEntryZ R_Z_tree ci j + (M_R : ℤ)).toNat) lo hi
        · rw [hpv.2.2.2.2.2.2, sumNatPow2_spec _ 7 lo hi hle hhi]; exact sum_Ico_rev_nat (fun j => (vertEntryZ Delta_Z_tree ci j + (M_D : ℤ)).toNat) lo hi
        · intro idx hidx
          have haK : ps[idx].1 < K := hps_a ps[idx] (List.getElem_mem hidx)
          have hpr := packRepChunk4_spec ⟨ps[idx].1, haK⟩ pows hpows_val lo hi hhiN
          dsimp only [Fin.val_mk] at hpr; rw [hpows_len] at hpr
          have hrp_eq : repPackedGet ps[idx].1 c = packRepChunk4 ps[idx].1 pows lo hi := by
            have h0 := repPackedGet_eq ⟨ps[idx].1, haK⟩ c hc_lt
            dsimp only [Fin.val_mk] at h0
            rw [h0, ← hpows_eq, ← hlo]
            have h1 : 128 * (c + 1) = 128 * (c + 2 ^ 0) := rfl
            rw [h1, ← hhi_eq]
          have hm_le : hi - lo ≤ 128 := by omega
          have hq1 : (if hi - lo == 128 then q127_1 else pow2Fast (b_PP * (hi - lo - 1))) = 2 ^ (b_PP * (hi - lo - 1)) := by
            split_ifs with hm
            · have hm' : hi - lo - 1 = 127 := by have := beq_iff_eq.mp hm; omega
              rw [hm']; exact hq127_1
            · exact pow2Fast_eq _ (by have : b_PP * (hi - lo - 1) ≤ 4096 * 128 := Nat.mul_le_mul (by omega) (by omega); omega)
          have hq2 : (if hi - lo == 128 then q127_2 else pow2Fast (b_DP * (hi - lo - 1))) = 2 ^ (b_DP * (hi - lo - 1)) := by
            split_ifs with hm
            · have hm' : hi - lo - 1 = 127 := by have := beq_iff_eq.mp hm; omega
              rw [hm']; exact hq127_2
            · exact pow2Fast_eq _ (by have : b_DP * (hi - lo - 1) ≤ 4096 * 128 := Nat.mul_le_mul (by omega) (by omega); omega)
          have hq3 : (if hi - lo == 128 then q127_3 else pow2Fast (b_RR * (hi - lo - 1))) = 2 ^ (b_RR * (hi - lo - 1)) := by
            split_ifs with hm
            · have hm' : hi - lo - 1 = 127 := by have := beq_iff_eq.mp hm; omega
              rw [hm']; exact hq127_3
            · exact pow2Fast_eq _ (by have : b_RR * (hi - lo - 1) ≤ 4096 * 128 := Nat.mul_le_mul (by omega) (by omega); omega)
          simp only [List.getElem_map, kronChunkSum, hlt, ↓reduceIte]
          cases hrc : repPackedGet ps[idx].1 c with
          | mk rp1 rp2 rd2 rr2 =>
            rw [hrp_eq] at hrc; rw [hrc] at hpr; dsimp only at hpr ⊢
            exact ⟨by rw [kronShiftDotFast_eq b_PP (hi - lo) _ _ _ _ hB1 hq1, hpr.1, hpv.1],
                   by rw [kronShiftDotFast_eq b_DP (hi - lo) _ _ _ _ hB2 hq2, hpr.2.1, hpv.2.2.1],
                   by rw [kronShiftDotFast_eq b_DP (hi - lo) _ _ _ _ hB2 hq2, hpr.2.2.1, hpv.2.1],
                   by rw [kronShiftDotFast_eq b_RR (hi - lo) _ _ _ _ hB3 hq3, hpr.2.2.2, hpv.2.2.2.1]⟩
    · have heq : hi = lo := by omega
      subst heq; simp only [hlt, ↓reduceIte]
      refine ⟨by simp, by simp, by simp, by simp, fun idx hidx => by simp [kronChunkSum]⟩
  | succ k ih =>
    intro c lo hi hlo hhi_eq hle
    have hpow7 : 2 ^ (k + 7) = 128 * 2 ^ k := by rw [Nat.pow_add]; ring
    have hpow1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    have hmid_eq : lo + 2 ^ (k + 7) = 128 * (c + 2 ^ k) := by rw [hlo, hpow7]; ring
    unfold evalVertChunks; dsimp only
    by_cases hmid : hi ≤ lo + 2 ^ (k + 7)
    · simp only [hmid, ↓reduceIte]
      have hhi_sub : hi = min N (128 * (c + 2 ^ k)) := by rw [hhi_eq] at hmid ⊢; rw [hmid_eq] at hmid; omega
      obtain ⟨hlen, hsp, hsr, hsd, hall⟩ := ih c lo hi hlo hhi_sub hle
      refine ⟨hlen, hsp, hsr, hsd, fun idx hidx => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hall idx hidx
      simp only [kronChunkSum, hmid, ↓reduceIte]; exact ⟨h1, h2, h3, h4⟩
    · simp only [hmid, ↓reduceIte]
      have hmid_min : lo + 2 ^ (k + 7) = min N (128 * (c + 2 ^ k)) := by
        rw [hhi_eq] at hmid; rw [hmid_eq] at hmid ⊢; omega
      have hhi_right : hi = min N (128 * ((c + 2 ^ k) + 2 ^ k)) := by
        rw [hhi_eq, hpow1]; congr 2; ring
      obtain ⟨hl1, hsp1, hsr1, hsd1, ha1⟩ := ih c lo (lo + 2 ^ (k + 7)) hlo hmid_min (Nat.le_add_right _ _)
      obtain ⟨hl2, hsp2, hsr2, hsd2, ha2⟩ := ih (c + 2 ^ k) (lo + 2 ^ (k + 7)) hi hmid_eq hhi_right (by omega)
      have hlen_eq : (evalVertChunks B1 B2 B3 q127_1 q127_2 q127_3 pows (coverWTree.get ci) (coverVertOrbNat ci) (coverVertSg ci) ps k c lo (lo + 2 ^ (k + 7))).1.length =
          (evalVertChunks B1 B2 B3 q127_1 q127_2 q127_3 pows (coverWTree.get ci) (coverVertOrbNat ci) (coverVertSg ci) ps k (c + 2 ^ k) (lo + 2 ^ (k + 7)) hi).1.length := hl1.trans hl2.symm
      refine ⟨(addQuadAcc_length _ _ hlen_eq).trans hl1, ?_, ?_, ?_, ?_⟩
      · rw [hsp1, hsp2]; exact Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _) (by omega)
      · rw [hsr1, hsr2]; exact Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _) (by omega)
      · rw [hsd1, hsd2]; exact Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _) (by omega)
      · intro idx hidx
        have hget := addQuadAcc_getElem _ _ hlen_eq idx (hl1 ▸ hidx)
        obtain ⟨a1, b1, c1, d1⟩ := ha1 idx hidx
        obtain ⟨a2, b2, c2, d2⟩ := ha2 idx hidx
        simp only [kronChunkSum, hmid, ↓reduceIte, hget, a1, b1, c1, d1, a2, b2, c2, d2, and_self]

def checkPairAcc (v : ℕ) (totSP totSR totSD : ℕ) (a : ℕ) : QuadAcc → Bool
  | ⟨dPP, dPD, dDP, dRR⟩ =>
    let dotPP : ℤ := (dPP : ℤ) - (M_P : ℤ) * repSumP a - (M_P : ℤ) * (totSP : ℤ)
    let dotPD : ℤ := (dPD : ℤ) - (M_D : ℤ) * repSumP a - (M_P : ℤ) * (totSD : ℤ)
    let dotDP : ℤ := (dDP : ℤ) - (M_P : ℤ) * repSumD a - (M_D : ℤ) * (totSP : ℤ)
    let dotRR : ℤ := (dRR : ℤ) - (M_R : ℤ) * repSumR a - (M_R : ℤ) * (totSR : ℤ)
    let pv := repEntryZ P_Z_tree a v
    let qv := repEntryZ Q_Z_tree a v
    let dv := repEntryZ Delta_Z_tree a v
    (dotPP == (D_P : ℤ) * pv) &&
    (dotPD + dotDP == 2 * (D_P : ℤ) * dv) &&
    ((m_RR : ℤ) * dotRR + (m_P : ℤ) * pv + (m_Delta : ℤ) * dv == (m_Q : ℤ) * qv)

def checkPairsZip (v : ℕ) (totSP totSR totSD : ℕ) : List (ℕ × ℕ) → List QuadAcc → Bool
  | [], [] => true
  | (a, _) :: ps, acc :: accs => checkPairAcc v totSP totSR totSD a acc && checkPairsZip v totSP totSR totSD ps accs
  | _, _ => false

lemma checkPairsZip_get (v : ℕ) (totSP totSR totSD : ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (accs : List QuadAcc) (hlen : accs.length = ps.length),
      checkPairsZip v totSP totSR totSD ps accs = true →
      ∀ (idx : ℕ) (hidx : idx < ps.length), checkPairAcc v totSP totSR totSD ps[idx].1 (accs[idx]'(hlen ▸ hidx)) = true := by
  intro ps; induction ps with
  | nil => intro accs _ _ _ hidx; simp at hidx
  | cons p ps ih =>
    intro accs hlen hchk idx hidx
    cases accs with
    | nil => simp at hlen
    | cons acc accs =>
      rcases p with ⟨a, s⟩
      simp only [checkPairsZip, Bool.and_eq_true] at hchk
      cases idx with
      | zero => exact hchk.1
      | succ j => exact ih accs (by simpa using hlen) hchk.2 j (by simpa using hidx)

def checkVertResult (v : ℕ) (ps : List (ℕ × ℕ)) : (List QuadAcc × ℕ × ℕ × ℕ) → Bool
  | (ds, totSP, totSR, totSD) => checkPairsZip v totSP totSR totSD ps ds

end Stab3Purity.B1
