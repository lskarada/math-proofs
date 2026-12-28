module

public import Stab3Purity.B1PackedChecks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity.B1

/-! ### `Expr.proj`-Free Strict Engine (`VertPack4Fast`, `EvalResFast`, `evalVertChunksFast`) -/

inductive VertPack4Fast where
  | mk (p1 p2 d2 r2 sP sR sD : ℕ) : VertPack4Fast
  | unused : VertPack4Fast

def packVertChunk4Fast (w : List ℕ) (b : ℕ) (sg : Bool) (lo0 hi0 : ℕ) :
    List PowQuad → ℕ → ℕ → VertPack4Fast
  | [], lo, hi =>
    if lo < hi then
      applyWordNodeCPS w (lo0 + hi0 - 1 - lo) false fun j' sgj =>
        match repSymLookup b j' with
        | 0 => .mk M_P M_P M_D M_R M_P M_R M_D
        | v' + 1 =>
          forceNat (symShiftVal (flipSymIdx (xor sg sgj) (v' + 1))) fun sv =>
          forceNat (sv &&& shMaskP) fun pv =>
          forceNat ((sv >>> shBitsP) &&& shMaskR) fun rv =>
          forceNat (sv >>> shBitsPR) fun dv =>
          .mk pv pv dv rv pv rv dv
    else .mk 0 0 0 0 0 0 0
  | ⟨half, p1, p2, p3⟩ :: ps, lo, hi =>
    let mid := lo + half
    if hi ≤ mid then packVertChunk4Fast w b sg lo0 hi0 ps lo hi
    else
      match packVertChunk4Fast w b sg lo0 hi0 ps lo mid with
      | .mk lp1 lp2 ld2 lr2 lsP lsR lsD =>
        match packVertChunk4Fast w b sg lo0 hi0 ps mid hi with
        | .mk rp1 rp2 rd2 rr2 rsP rsR rsD =>
          forceNat (lp1 + p1 * rp1) fun np1 =>
          forceNat (lp2 + p2 * rp2) fun np2 =>
          forceNat (ld2 + p2 * rd2) fun nd2 =>
          forceNat (lr2 + p3 * rr2) fun nr2 =>
          forceNat (lsP + rsP) fun nsP =>
          forceNat (lsR + rsR) fun nsR =>
          forceNat (lsD + rsD) fun nsD =>
          .mk np1 np2 nd2 nr2 nsP nsR nsD
        | .unused => .unused
      | .unused => .unused

lemma packVertChunk4Fast_eq (w : List ℕ) (b : ℕ) (sg : Bool) (lo0 hi0 : ℕ) :
    ∀ (ps : List PowQuad) (lo hi : ℕ),
      packVertChunk4Fast w b sg lo0 hi0 ps lo hi =
        let r := packVertChunk4Aux w b sg lo0 hi0 ps lo hi
        .mk r.p1 r.p2 r.d2 r.r2 r.sP r.sR r.sD := by
  intro ps
  induction ps with
  | nil =>
    intro lo hi; unfold packVertChunk4Fast packVertChunk4Aux
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte, applyWordNodeCPS_eq]
      cases applyWordNode w (lo0 + hi0 - 1 - lo) false with
      | mk j' sgj =>
        dsimp only
        cases repSymLookup b j' with
        | zero => rfl
        | succ v' => simp only [forceNat_eq]
    · simp only [hlt, ↓reduceIte]
  | cons q qs ih =>
    intro lo hi; rcases q with ⟨half, p1, p2, p3⟩
    unfold packVertChunk4Fast packVertChunk4Aux; dsimp only
    by_cases hmid : hi ≤ lo + half
    · simp only [hmid, ↓reduceIte]; exact ih lo hi
    · simp only [hmid, ↓reduceIte, ih lo (lo + half), ih (lo + half) hi, forceNat_eq]

inductive EvalResFast where
  | mk (ds : List QuadAcc) (sp sr sd : ℕ) : EvalResFast
  | unused : EvalResFast

def mapVertPairsFast (B1 B2 B3 q1 q2 q3 vp1 vp2 vd2 vr2 c : ℕ) : List (ℕ × ℕ) → List QuadAcc
  | [] => []
  | p :: ps =>
    match repPackedGet p.1 c with
    | ⟨rp1, rp2, rd2, rr2⟩ =>
      forceNat (kronShiftDotFast B1 q1 rp1 vp1) fun d1 =>
      forceNat (kronShiftDotFast B2 q2 rp2 vd2) fun d2 =>
      forceNat (kronShiftDotFast B2 q2 rd2 vp2) fun d3 =>
      forceNat (kronShiftDotFast B3 q3 rr2 vr2) fun d4 =>
      forceList (mapVertPairsFast B1 B2 B3 q1 q2 q3 vp1 vp2 vd2 vr2 c ps) fun rest =>
      ⟨d1, d2, d3, d4⟩ :: rest

lemma mapVertPairsFast_eq (B1 B2 B3 q1 q2 q3 vp1 vp2 vd2 vr2 c : ℕ) (ps : List (ℕ × ℕ)) :
    mapVertPairsFast B1 B2 B3 q1 q2 q3 vp1 vp2 vd2 vr2 c ps =
      ps.map (fun p =>
        match repPackedGet p.1 c with
        | ⟨rp1, rp2, rd2, rr2⟩ =>
          ⟨kronShiftDotFast B1 q1 rp1 vp1,
           kronShiftDotFast B2 q2 rp2 vd2,
           kronShiftDotFast B2 q2 rd2 vp2,
           kronShiftDotFast B3 q3 rr2 vr2⟩) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold mapVertPairsFast
    simp only [forceNat_eq, forceList_eq, ih, List.map_cons]

def addQuadAccFast : List QuadAcc → List QuadAcc → List QuadAcc
  | ⟨a1, a2, a3, a4⟩ :: as, ⟨b1, b2, b3, b4⟩ :: bs =>
    forceNat (a1 + b1) fun c1 =>
    forceNat (a2 + b2) fun c2 =>
    forceNat (a3 + b3) fun c3 =>
    forceNat (a4 + b4) fun c4 =>
    forceList (addQuadAccFast as bs) fun rest =>
    ⟨c1, c2, c3, c4⟩ :: rest
  | _, _ => []

lemma addQuadAccFast_eq : ∀ (l₁ l₂ : List QuadAcc), addQuadAccFast l₁ l₂ = addQuadAcc l₁ l₂ := by
  intro l₁; induction l₁ with
  | nil => intro l₂; cases l₂ <;> rfl
  | cons a as ih =>
    intro l₂; rcases a with ⟨a1, a2, a3, a4⟩
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      rcases b with ⟨b1, b2, b3, b4⟩
      unfold addQuadAccFast addQuadAcc
      simp only [forceNat_eq, forceList_eq, ih bs]

def evalVertChunksFast (B1 B2 B3 q127_1 q127_2 q127_3 : ℕ) (pows : List PowQuad)
    (w : List ℕ) (b : ℕ) (sg : Bool) (ps : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → EvalResFast
  | 0, c, lo, hi =>
    if lo < hi then
      forceNat c fun c' =>
      let m := hi - lo
      forceNat (if m == 128 then q127_1 else pow2Fast (b_PP * (m - 1))) fun q1 =>
      forceNat (if m == 128 then q127_2 else pow2Fast (b_DP * (m - 1))) fun q2 =>
      forceNat (if m == 128 then q127_3 else pow2Fast (b_RR * (m - 1))) fun q3 =>
      match packVertChunk4Fast w b sg lo hi pows lo hi with
      | .mk vp1 vp2 vd2 vr2 vsP vsR vsD =>
        forceList (mapVertPairsFast B1 B2 B3 q1 q2 q3 vp1 vp2 vd2 vr2 c' ps) fun ds =>
        .mk ds vsP vsR vsD
      | .unused => .unused
    else .mk (ps.map fun _ => ⟨0, 0, 0, 0⟩) 0 0 0
  | n + 1, c, lo, hi =>
    let mid := lo + 2 ^ (n + 7)
    if hi ≤ mid then evalVertChunksFast B1 B2 B3 q127_1 q127_2 q127_3 pows w b sg ps n c lo hi
    else
      match evalVertChunksFast B1 B2 B3 q127_1 q127_2 q127_3 pows w b sg ps n c lo mid with
      | .mk ds1 sp1 sr1 sd1 =>
        match evalVertChunksFast B1 B2 B3 q127_1 q127_2 q127_3 pows w b sg ps n (c + 2 ^ n) mid hi with
        | .mk ds2 sp2 sr2 sd2 =>
          forceList (addQuadAccFast ds1 ds2) fun ds =>
          forceNat (sp1 + sp2) fun sp =>
          forceNat (sr1 + sr2) fun sr =>
          forceNat (sd1 + sd2) fun sd =>
          .mk ds sp sr sd
        | .unused => .unused
      | .unused => .unused

lemma evalVertChunksFast_eq (B1 B2 B3 q127_1 q127_2 q127_3 : ℕ) (pows : List PowQuad)
    (w : List ℕ) (b : ℕ) (sg : Bool) (ps : List (ℕ × ℕ)) :
    ∀ (n c lo hi : ℕ),
      evalVertChunksFast B1 B2 B3 q127_1 q127_2 q127_3 pows w b sg ps n c lo hi =
        let r := evalVertChunks B1 B2 B3 q127_1 q127_2 q127_3 pows w b sg ps n c lo hi
        .mk r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  intro n
  induction n with
  | zero =>
    intro c lo hi
    unfold evalVertChunksFast evalVertChunks
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte, forceNat_eq, packVertChunk4Fast_eq, forceList_eq, mapVertPairsFast_eq]
    · simp only [hlt, ↓reduceIte]
  | succ n ih =>
    intro c lo hi
    unfold evalVertChunksFast evalVertChunks; dsimp only
    by_cases hmid : hi ≤ lo + 2 ^ (n + 7)
    · simp only [hmid, ↓reduceIte]; exact ih c lo hi
    · simp only [hmid, ↓reduceIte, ih c lo (lo + 2 ^ (n + 7)), ih (c + 2 ^ n) (lo + 2 ^ (n + 7)) hi,
                 forceList_eq, forceNat_eq, addQuadAccFast_eq]

def checkVertResultFast (v : ℕ) (ps : List (ℕ × ℕ)) : EvalResFast → Bool
  | .mk ds totSP totSR totSD => checkPairsZip v totSP totSR totSD ps ds
  | .unused => false

def checkCoverVert (ci : ℕ) : Bool :=
  forceList (coverPairsTree.get ci) fun ps =>
  forceNat (coverVertNat ci) fun v =>
  forceList (coverWTree.get ci) fun w =>
  forceNat (coverVertOrbNat ci) fun b =>
  forceBool (coverVertSg ci) fun sg =>
  forceNat (pow2Fast b_PP) fun B1 =>
  forceNat (pow2Fast b_DP) fun B2 =>
  forceNat (pow2Fast b_RR) fun B3 =>
  forceNat (pow2Fast (b_PP * 127)) fun q1 =>
  forceNat (pow2Fast (b_DP * 127)) fun q2 =>
  forceNat (pow2Fast (b_RR * 127)) fun q3 =>
  forceList (makePowQuad B1 B2 B3 7 1 []) fun pows =>
  checkVertResultFast v ps (evalVertChunksFast B1 B2 B3 q1 q2 q3 pows w b sg ps 5 0 0 N)

lemma checkVertResultFast_evalFast (B1 B2 B3 q1 q2 q3 : ℕ) (pows : List PowQuad)
    (w : List ℕ) (b : ℕ) (sg : Bool) (v : ℕ) (ps : List (ℕ × ℕ)) (k c lo hi : ℕ) :
    checkVertResultFast v ps (evalVertChunksFast B1 B2 B3 q1 q2 q3 pows w b sg ps k c lo hi) =
      let r := evalVertChunks B1 B2 B3 q1 q2 q3 pows w b sg ps k c lo hi
      checkPairsZip v r.2.1 r.2.2.1 r.2.2.2 ps r.1 := by
  rw [evalVertChunksFast_eq]; rfl

lemma shift_dot_cancel (s r v M1 M2 n : ℤ) :
    (s + M2 * r + M1 * v + n * M1 * M2) - M2 * r - M1 * (v + n * M2) = s := by ring

lemma mat_add_apply (A B : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    (A + B) i j = A i j + B i j := rfl

lemma mat_smul_apply (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    (c • A) i j = c * A i j := rfl

lemma kronChunkSum_spec_direct (b c_bits M1 M2 : ℕ) (a b_fn : ℕ → ℤ)
    (hB : (2 ^ c_bits) * (2 * M1) * (2 * M2) < 2 ^ b)
    (k lo hi : ℕ) (hle : lo ≤ hi) (hhi : hi ≤ lo + 2 ^ (k + c_bits))
    (ha : ∀ j, lo ≤ j → j < hi → -(M1 : ℤ) < a j ∧ a j < (M1 : ℤ))
    (hb : ∀ j, lo ≤ j → j < hi → -(M2 : ℤ) < b_fn j ∧ b_fn j < (M2 : ℤ)) :
    ((kronChunkSum b c_bits
      (fun l h => kronShiftPack b (fun j => (a j + (M1 : ℤ)).toNat) c_bits l h)
      (fun l h => kronShiftPack b (fun j => (b_fn (l + h - 1 - j) + (M2 : ℤ)).toNat) c_bits l h)
      k lo hi : ℕ) : ℤ) =
      (∑ j ∈ Finset.Ico lo hi, a j * b_fn j) +
      (M2 : ℤ) * (∑ j ∈ Finset.Ico lo hi, a j) +
      (M1 : ℤ) * (∑ j ∈ Finset.Ico lo hi, b_fn j) +
      ((hi - lo : ℕ) : ℤ) * (M1 : ℤ) * (M2 : ℤ) :=
  kronChunkSum_spec b c_bits M1 M2 a b_fn _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hB k lo hi hle hhi ha hb

lemma rat_cert_eq_RR (sRR pV dV qV DR DP DD DQ eN eD L mRR mP mD mQ : ℝ)
    (hDR_ne : DR ≠ 0) (hDP_ne : DP ≠ 0) (hDD_ne : DD ≠ 0) (hDQ_ne : DQ ≠ 0)
    (heD_ne : eD ≠ 0) (hL_ne : L ≠ 0)
    (hR1 : mRR * (DR * DR) = L) (hR2 : mP * (eD * DP) = eN * L)
    (hR3 : mD * DD = L) (hR4 : mQ * DQ = L)
    (hZ : mRR * sRR + mP * pV + mD * dV = mQ * qV) :
    sRR / (DR * DR) + eN / eD * (pV / DP) + dV / DD = qV / DQ := by
  have h1 : sRR / (DR * DR) = (mRR * sRR) / L := by
    refine (eq_div_iff hL_ne).mpr ?_
    rw [← hR1, mul_comm mRR (DR * DR), ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hDR_ne hDR_ne), mul_comm]
  have h2 : eN / eD * (pV / DP) = (mP * pV) / L := by
    refine (eq_div_iff hL_ne).mpr ?_
    rw [div_mul_div_comm, div_mul_eq_mul_div, mul_right_comm eN pV L, ← hR2, mul_right_comm mP (eD * DP) pV, mul_div_cancel_right₀ _ (mul_ne_zero heD_ne hDP_ne)]
  have h3 : dV / DD = (mD * dV) / L := by
    refine (eq_div_iff hL_ne).mpr ?_
    rw [← hR3, mul_comm mD DD, ← mul_assoc, div_mul_cancel₀ _ hDD_ne, mul_comm]
  have h4 : qV / DQ = (mQ * qV) / L := by
    refine (eq_div_iff hL_ne).mpr ?_
    rw [← hR4, mul_comm mQ DQ, ← mul_assoc, div_mul_cancel₀ _ hDQ_ne, mul_comm]
  rw [h1, h2, h3, h4, ← add_div, ← add_div, hZ]

lemma checkCoverVert_eqs_aux (B1 B2 B3 q127_1 q127_2 q127_3 : ℕ) (pows : List PowQuad)
    (hB1 : B1 = 2 ^ b_PP) (hB2 : B2 = 2 ^ b_DP) (hB3 : B3 = 2 ^ b_RR)
    (hq127_1 : q127_1 = 2 ^ (b_PP * 127)) (hq127_2 : q127_2 = 2 ^ (b_DP * 127)) (hq127_3 : q127_3 = 2 ^ (b_RR * 127))
    (hpows_eq : pows = makePowQuad (pow2Fast b_PP) (pow2Fast b_DP) (pow2Fast b_RR) 7 1 [])
    (hpows_len : pows.length = 7) (hpows_val : IsValidPowQuad (2 ^ b_PP) (2 ^ b_DP) (2 ^ b_RR) pows)
    (ci : ℕ) (hci : ci < C_cov)
    (k_top : ℕ) (hk_min : N = min N (128 * (0 + 2 ^ k_top))) (hk_le : N ≤ 0 + 2 ^ (k_top + 7))
    (ev : List QuadAcc × ℕ × ℕ × ℕ)
    (hev : ev = evalVertChunks B1 B2 B3 q127_1 q127_2 q127_3 pows (coverWTree.get ci) (coverVertOrbNat ci) (coverVertSg ci) (coverPairsTree.get ci) k_top 0 0 N)
    (hchk : checkPairsZip (coverVertNat ci) ev.2.1 ev.2.2.1 ev.2.2.2 (coverPairsTree.get ci) ev.1 = true)
    (idx : ℕ) (hidx : idx < (coverPairsTree.get ci).length) (a : Fin K)
    (ha : (coverPairsTree.get ci)[idx].1 = a.1) (v : Fin N) (hv : coverVertNat ci = v.1) :
    (P_mat * P_mat) (orbRep a) v = P_mat (orbRep a) v ∧
    (P_mat * Delta_mat + Delta_mat * P_mat) (orbRep a) v = ((2 : ℝ) • Delta_mat) (orbRep a) v ∧
    (R_mat * R_mat + epsVal • P_mat + Delta_mat) (orbRep a) v = Q_mat (orbRep a) v := by
  obtain ⟨hDP, hDR, hDQ, hDD, heD, hL, hmRR, hmP, hmD, hmQ, _, _, _, hbPP, hbPD, hbDP, hbRR, hMP, hMR, hMD⟩ := certConsts_props
  have hMP_pos : 0 < M_P := by have := hMP ⟨0, by decide⟩; omega
  have hMR_pos : 0 < M_R := by have := hMR ⟨0, by decide⟩; omega
  have hMD_pos : 0 < M_D := by have := hMD ⟨0, by decide⟩; omega
  have hbP := entryZ_bounds P_Z_tree M_P hMP hMP_pos
  have hbR := entryZ_bounds R_Z_tree M_R hMR hMR_pos
  have hbD := entryZ_bounds Delta_Z_tree M_D hMD hMD_pos
  have hps_a : ∀ p ∈ coverPairsTree.get ci, p.1 < K := by
    have hcv := checkCoverVerts1_at ci hci
    dsimp only at hcv; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcv
    exact hcv.1.2
  have hev_spec := evalVertChunks_spec B1 B2 B3 q127_1 q127_2 q127_3 pows hB1 hB2 hB3 hq127_1 hq127_2 hq127_3 hpows_eq hpows_len hpows_val ci hci (coverPairsTree.get ci) hps_a k_top 0 0 N rfl hk_min (Nat.zero_le _)
  dsimp only at hev_spec
  rw [← hev] at hev_spec
  obtain ⟨hlen, hsp, hsr, hsd, hall⟩ := hev_spec
  have hpair_ok := checkPairsZip_get (coverVertNat ci) ev.2.1 ev.2.2.1 ev.2.2.2 (coverPairsTree.get ci) ev.1 hlen hchk idx hidx
  obtain ⟨hdPP, hdPD, hdDP, hdRR⟩ := hall idx hidx
  rw [ha] at hdPP hdPD hdDP hdRR hpair_ok
  have hksPP := kronChunkSum_spec_direct b_PP 7 M_P M_P (repEntryZ P_Z_tree a.1) (vertEntryZ P_Z_tree ci)
    hbPP k_top 0 N (Nat.zero_le _) hk_le
    (fun j _ hj => hbP.1 a ⟨j, hj⟩) (fun j _ hj => hbP.2 ci hci ⟨j, hj⟩)
  have hksPD := kronChunkSum_spec_direct b_DP 7 M_P M_D (repEntryZ P_Z_tree a.1) (vertEntryZ Delta_Z_tree ci)
    hbPD k_top 0 N (Nat.zero_le _) hk_le
    (fun j _ hj => hbP.1 a ⟨j, hj⟩) (fun j _ hj => hbD.2 ci hci ⟨j, hj⟩)
  have hksDP := kronChunkSum_spec_direct b_DP 7 M_D M_P (repEntryZ Delta_Z_tree a.1) (vertEntryZ P_Z_tree ci)
    hbDP k_top 0 N (Nat.zero_le _) hk_le
    (fun j _ hj => hbD.1 a ⟨j, hj⟩) (fun j _ hj => hbP.2 ci hci ⟨j, hj⟩)
  have hksRR := kronChunkSum_spec_direct b_RR 7 M_R M_R (repEntryZ R_Z_tree a.1) (vertEntryZ R_Z_tree ci)
    hbRR k_top 0 N (Nat.zero_le _) hk_le
    (fun j _ hj => hbR.1 a ⟨j, hj⟩) (fun j _ hj => hbR.2 ci hci ⟨j, hj⟩)
  have hshift_sum : ∀ (tbl : Tree8 ℤ) (M : ℕ), (∀ j : Fin N, -(M : ℤ) < vertEntryZ tbl ci j.1) →
      ((∑ j ∈ Finset.Ico 0 N, (vertEntryZ tbl ci j + (M : ℤ)).toNat : ℕ) : ℤ) =
        (∑ j ∈ Finset.Ico 0 N, vertEntryZ tbl ci j) + (N : ℤ) * (M : ℤ) := by
    intro tbl M hlo; push_cast
    have ht : ∀ j ∈ Finset.Ico 0 N, ((vertEntryZ tbl ci j + (M : ℤ)).toNat : ℤ) = vertEntryZ tbl ci j + (M : ℤ) := by
      intro j hj; have hlt := (Finset.mem_Ico.mp hj).2; have h1 := hlo ⟨j, hlt⟩; dsimp only [Fin.val_mk] at h1; omega
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
  have hspZ : (ev.2.1 : ℤ) = (∑ j ∈ Finset.Ico 0 N, vertEntryZ P_Z_tree ci j) + (N : ℤ) * (M_P : ℤ) := by
    rw [hsp]; exact hshift_sum P_Z_tree M_P (fun j => (hbP.2 ci hci j).1)
  have hsrZ : (ev.2.2.1 : ℤ) = (∑ j ∈ Finset.Ico 0 N, vertEntryZ R_Z_tree ci j) + (N : ℤ) * (M_R : ℤ) := by
    rw [hsr]; exact hshift_sum R_Z_tree M_R (fun j => (hbR.2 ci hci j).1)
  have hsdZ : (ev.2.2.2 : ℤ) = (∑ j ∈ Finset.Ico 0 N, vertEntryZ Delta_Z_tree ci j) + (N : ℤ) * (M_D : ℤ) := by
    rw [hsd]; exact hshift_sum Delta_Z_tree M_D (fun j => (hbD.2 ci hci j).1)
  obtain ⟨hrsP, hrsR, hrsD⟩ := repSums_eq a
  have hdots :
      (∑ j ∈ Finset.Ico 0 N, repEntryZ P_Z_tree a.1 j * vertEntryZ P_Z_tree ci j) = (D_P : ℤ) * repEntryZ P_Z_tree a.1 v.1 ∧
      (∑ j ∈ Finset.Ico 0 N, repEntryZ P_Z_tree a.1 j * vertEntryZ Delta_Z_tree ci j) +
        (∑ j ∈ Finset.Ico 0 N, repEntryZ Delta_Z_tree a.1 j * vertEntryZ P_Z_tree ci j) =
        2 * (D_P : ℤ) * repEntryZ Delta_Z_tree a.1 v.1 ∧
      (m_RR : ℤ) * (∑ j ∈ Finset.Ico 0 N, repEntryZ R_Z_tree a.1 j * vertEntryZ R_Z_tree ci j) +
        (m_P : ℤ) * repEntryZ P_Z_tree a.1 v.1 + (m_Delta : ℤ) * repEntryZ Delta_Z_tree a.1 v.1 =
        (m_Q : ℤ) * repEntryZ Q_Z_tree a.1 v.1 := by
    cases hacc : ev.1[idx]'(hlen ▸ hidx) with
    | mk dPPv dPDv dDPv dRRv =>
      rw [hacc] at hpair_ok hdPP hdPD hdDP hdRR; dsimp only at hdPP hdPD hdDP hdRR
      unfold checkPairAcc at hpair_ok
      simp only [Bool.and_eq_true, beq_iff_eq, hdPP, hdPD, hdDP, hdRR, hksPP, hksPD, hksDP, hksRR, hrsP, hrsR, hrsD, hspZ, hsrZ, hsdZ, Nat.sub_zero, hv, shift_dot_cancel] at hpair_ok
      exact ⟨hpair_ok.1.1, hpair_ok.1.2, hpair_ok.2⟩
  obtain ⟨hdotPP, hdotJ, hdotRR⟩ := hdots
  have hmul_eq : ∀ (t1 t2 : Tree8 ℤ) (D1 D2 : ℕ),
      (matOf (fun s => (t1.get s.1 : ℝ) / (D1 : ℝ)) * matOf (fun s => (t2.get s.1 : ℝ) / (D2 : ℝ))) (orbRep a) v =
        (((∑ j ∈ Finset.Ico 0 N, repEntryZ t1 a.1 j * vertEntryZ t2 ci j : ℤ) : ℝ)) / ((D1 : ℝ) * (D2 : ℝ)) := by
    intro t1 t2 D1 D2
    simp only [Matrix.mul_apply]
    have hsym : ∀ j : Fin N, matOf (fun s => (t2.get s.1 : ℝ) / (D2 : ℝ)) j v = matOf (fun s => (t2.get s.1 : ℝ) / (D2 : ℝ)) v j := fun j => by
      simpa [Matrix.IsSymm] using congr_fun (congr_fun (matOf_isSymm (fun s => (t2.get s.1 : ℝ) / (D2 : ℝ))) v) j
    have hterm : ∀ j : Fin N, matOf (fun s => (t1.get s.1 : ℝ) / (D1 : ℝ)) (orbRep a) j * matOf (fun s => (t2.get s.1 : ℝ) / (D2 : ℝ)) j v =
        (((repEntryZ t1 a.1 j.1 * vertEntryZ t2 ci j.1 : ℤ) : ℝ)) / ((D1 : ℝ) * (D2 : ℝ)) := by
      intro j; rw [hsym j, ← repEntryZ_spec t1 D1 a j]
      obtain ⟨hvlt, hve⟩ := vertEntryZ_spec t2 D2 ci hci j
      have hvf : (⟨coverVertNat ci, hvlt⟩ : Fin N) = v := Fin.ext hv
      rw [hvf] at hve; rw [← hve]; push_cast; ring
    simp_rw [hterm, ← Finset.sum_div]
    refine congrArg (· / ((D1 : ℝ) * (D2 : ℝ))) ?_; push_cast
    refine Finset.sum_bij (fun (j : Fin N) _ => j.1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, j.2⟩
    · intro x _ y _ h; exact Fin.ext h
    · intro j hj; exact ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hDP_ne : (D_P : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hDP)
  have hDR_ne : (D_R : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hDR)
  have hDQ_ne : (D_Q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hDQ)
  have hDD_ne : (D_Delta : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hDD)
  have heD_ne : (eps_den : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt heD)
  have hL_ne : (L_RR : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hL)
  refine ⟨?_, ?_, ?_⟩
  · unfold P_mat P_Z; rw [hmul_eq P_Z_tree P_Z_tree D_P D_P, hdotPP, ← repEntryZ_spec P_Z_tree D_P a v]; push_cast; exact mul_div_mul_left _ _ hDP_ne
  · rw [mat_add_apply, mat_smul_apply]
    unfold P_mat Delta_mat P_Z Delta_Z
    rw [hmul_eq P_Z_tree Delta_Z_tree D_P D_Delta, hmul_eq Delta_Z_tree P_Z_tree D_Delta D_P, ← repEntryZ_spec Delta_Z_tree D_Delta a v]
    have hJR : ((∑ j ∈ Finset.Ico 0 N, repEntryZ P_Z_tree a.1 j * vertEntryZ Delta_Z_tree ci j : ℤ) : ℝ) +
        ((∑ j ∈ Finset.Ico 0 N, repEntryZ Delta_Z_tree a.1 j * vertEntryZ P_Z_tree ci j : ℤ) : ℝ) =
        2 * (D_P : ℝ) * (repEntryZ Delta_Z_tree a.1 v.1 : ℝ) := by exact_mod_cast hdotJ
    rw [mul_comm (D_Delta : ℝ) (D_P : ℝ), ← add_div, hJR, mul_assoc, mul_div_assoc, mul_div_mul_left _ _ hDP_ne]
  · rw [mat_add_apply, mat_add_apply, mat_smul_apply, epsVal]
    unfold R_mat P_mat Delta_mat Q_mat R_Z P_Z Delta_Z Q_Z
    rw [hmul_eq R_Z_tree R_Z_tree D_R D_R, ← repEntryZ_spec P_Z_tree D_P a v, ← repEntryZ_spec Delta_Z_tree D_Delta a v, ← repEntryZ_spec Q_Z_tree D_Q a v]
    exact rat_cert_eq_RR _ _ _ _ (D_R : ℝ) (D_P : ℝ) (D_Delta : ℝ) (D_Q : ℝ) (eps_num : ℝ) (eps_den : ℝ) (L_RR : ℝ) (m_RR : ℝ) (m_P : ℝ) (m_Delta : ℝ) (m_Q : ℝ)
      hDR_ne hDP_ne hDD_ne hDQ_ne heD_ne hL_ne
      (by exact_mod_cast hmRR) (by exact_mod_cast hmP) (by exact_mod_cast hmD) (by exact_mod_cast hmQ) (by exact_mod_cast hdotRR)

lemma checkCoverVert_eqs (ci : ℕ) (hci : ci < C_cov) (hchk : checkCoverVert ci = true)
    (idx : ℕ) (hidx : idx < (coverPairsTree.get ci).length) (a : Fin K)
    (ha : (coverPairsTree.get ci)[idx].1 = a.1) (v : Fin N) (hv : coverVertNat ci = v.1) :
    (P_mat * P_mat) (orbRep a) v = P_mat (orbRep a) v ∧
    (P_mat * Delta_mat + Delta_mat * P_mat) (orbRep a) v = ((2 : ℝ) • Delta_mat) (orbRep a) v ∧
    (R_mat * R_mat + epsVal • P_mat + Delta_mat) (orbRep a) v = Q_mat (orbRep a) v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hb1, hb2, hb3, _⟩ := certConsts_props
  have hB1 : pow2Fast b_PP = 2 ^ b_PP := pow2Fast_eq b_PP (by omega)
  have hB2 : pow2Fast b_DP = 2 ^ b_DP := pow2Fast_eq b_DP (by omega)
  have hB3 : pow2Fast b_RR = 2 ^ b_RR := pow2Fast_eq b_RR (by omega)
  have hq127_1 : pow2Fast (b_PP * 127) = 2 ^ (b_PP * 127) := pow2Fast_eq (b_PP * 127) (by omega)
  have hq127_2 : pow2Fast (b_DP * 127) = 2 ^ (b_DP * 127) := pow2Fast_eq (b_DP * 127) (by omega)
  have hq127_3 : pow2Fast (b_RR * 127) = 2 ^ (b_RR * 127) := pow2Fast_eq (b_RR * 127) (by omega)
  have hmpq := makePowQuad_spec (2 ^ b_PP) (2 ^ b_DP) (2 ^ b_RR) 7 (pow2Fast b_PP) (pow2Fast b_DP) (pow2Fast b_RR) 1 [] trivial (by simp) (by rw [List.length_nil, pow_zero, pow_one]; exact hB1) (by rw [List.length_nil, pow_zero, pow_one]; exact hB2) (by rw [List.length_nil, pow_zero, pow_one]; exact hB3)
  simp only [List.length_nil, add_zero] at hmpq
  unfold checkCoverVert at hchk
  rw [forceList_eq, forceNat_eq, forceList_eq, forceNat_eq, forceBool_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceList_eq, checkVertResultFast_evalFast] at hchk
  exact checkCoverVert_eqs_aux (pow2Fast b_PP) (pow2Fast b_DP) (pow2Fast b_RR) (pow2Fast (b_PP * 127)) (pow2Fast (b_DP * 127)) (pow2Fast (b_RR * 127)) (makePowQuad (pow2Fast b_PP) (pow2Fast b_DP) (pow2Fast b_RR) 7 1 []) hB1 hB2 hB3 hq127_1 hq127_2 hq127_3 rfl hmpq.1 hmpq.2 ci hci 5 (by decide) (by decide) _ rfl hchk idx hidx a ha v hv

end Stab3Purity.B1
