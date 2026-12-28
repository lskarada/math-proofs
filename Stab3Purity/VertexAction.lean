module

public import Stab3Purity.VertexChecksB
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Perm

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity

lemma checkGenPerm1080_all (r : Fin 12) : checkGenPerm1080_r r = true := by
  fin_cases r
  · exact checkGenPerm1080_0
  · exact checkGenPerm1080_1
  · exact checkGenPerm1080_2
  · exact checkGenPerm1080_3
  · exact checkGenPerm1080_4
  · exact checkGenPerm1080_5
  · exact checkGenPerm1080_6
  · exact checkGenPerm1080_7
  · exact checkGenPerm1080_8
  · exact checkGenPerm1080_9
  · exact checkGenPerm1080_10
  · exact checkGenPerm1080_11

lemma genPerm1080Nat_lt (r : Fin 12) (k : Fin 1080) : genPerm1080Nat r k.1 < 1080 := by
  have hL : k.1 / 8 < 135 := by omega
  have h1 := allRangePow2_spec 8 0 135 _ (checkGenPerm1080_all r) (k.1 / 8) (Nat.zero_le _) hL (by omega)
  simp only [hL, ↓reduceDIte] at h1
  unfold genPerm1080Nat; dsimp only
  have hLp : genLagLp r (k.1 / 8) < 135 := by
    by_contra h; simp [h] at h1
  have hmod : (genLagMap8 r (k.1 / 8) / 8 ^ (k.1 % 8)) % 8 < 8 := Nat.mod_lt _ (by decide)
  omega

def genPerm1080 (r : Fin 12) (k : Fin 1080) : Fin 1080 :=
  ⟨genPerm1080Nat r k.1, genPerm1080Nat_lt r k⟩

lemma tripleProdSign_ne_zero (s1 s2 s3 : Bool) (g1 g2 g3 : Fin 64) (e : Fin 8) :
    tripleProdSign s1 s2 s3 g1 g2 g3 e ≠ 0 := by
  unfold tripleProdSign boolSign
  have h1 : (if e.1 % 2 == 1 then if s1 = true then (1 : ℤ) else -1 else 1) ≠ 0 := by
    cases (e.1 % 2 == 1) <;> cases s1 <;> decide
  have h2 : (if (e.1 / 2) % 2 == 1 then if s2 = true then (1 : ℤ) else -1 else 1) ≠ 0 := by
    cases ((e.1 / 2) % 2 == 1) <;> cases s2 <;> decide
  have h3 : (if e.1 / 4 == 1 then if s3 = true then (1 : ℤ) else -1 else 1) ≠ 0 := by
    cases (e.1 / 4 == 1) <;> cases s3 <;> decide
  have h4 : tripleProdBaseSign g1 g2 g3 e ≠ 0 := by
    rcases tripleProdBaseSign_pm g1 g2 g3 e with h | h <;> rw [h] <;> decide
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4

lemma stabVertInt_at_triple (L : Fin 135) (j : Fin 8) (e : Fin 7) :
    let t := lagGens L
    let a := (tripleProdIdx t.1 t.2.1 t.2.2 e.succ).pred (fun h =>
      Fin.succ_ne_zero e (tripleProdIdx_injective_of_valid (lagGens_valid L) (h.trans (tripleProdIdx_zero _ _ _).symm)))
    stabVertInt L j a = tripleProdSign (j.1 % 2 == 0) ((j.1 / 2) % 2 == 0) (j.1 / 4 == 0) t.1 t.2.1 t.2.2 e.succ := by
  intro t a
  unfold stabVertInt; dsimp only
  have ha : a.succ = tripleProdIdx t.1 t.2.1 t.2.2 e.succ := Fin.succ_pred _ _
  have hinj := tripleProdIdx_injective_of_valid (lagGens_valid L)
  rw [Finset.sum_eq_single e.succ]
  · have heq : (tripleProdIdx t.1 t.2.1 t.2.2 e.succ == a.succ) = true := by rw [ha]; simp
    change (if (tripleProdIdx t.1 t.2.1 t.2.2 e.succ == a.succ) = true then _ else _) = _
    simp only [heq, ↓reduceIte]; rfl
  · intro b _ hbe
    have hneq : tripleProdIdx t.1 t.2.1 t.2.2 b ≠ a.succ := by
      rw [ha]; exact fun h => hbe (hinj h)
    change (if (tripleProdIdx t.1 t.2.1 t.2.2 b == a.succ) = true then _ else _) = 0
    simp only [beq_false_of_ne hneq, Bool.false_eq_true, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ e.succ) h

lemma stabVertInt_eq_zero_of_not_in_span (L : Fin 135) (j : Fin 8) (a : Fin 63)
    (h : ∀ e : Fin 7, tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ ≠ a.succ) :
    stabVertInt L j a = 0 := by
  unfold stabVertInt
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases he0 : e = 0
  · subst he0
    have hneq : tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 0 ≠ a.succ := by
      rw [tripleProdIdx_zero]; exact (Fin.succ_ne_zero a).symm
    simp only [beq_false_of_ne hneq, Bool.false_eq_true, ↓reduceIte]
  · have hneq : tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e ≠ a.succ := by
      have := h (e.pred he0); rwa [Fin.succ_pred] at this
    simp only [beq_false_of_ne hneq, Bool.false_eq_true, ↓reduceIte]

lemma genStep_stabVerts (r : Fin 12) (k : Fin 1080) (a : Fin 63) :
    sgnReal (sgnBoolOf (genC3 r).1 a) * stabVerts k a =
      stabVerts (genPerm1080 r k) (permOf (genC3 r).1 a) := by
  let L : Fin 135 := ⟨k.1 / 8, by omega⟩
  let j : Fin 8 := ⟨k.1 % 8, by omega⟩
  have h1 := allRangePow2_spec 8 0 135 _ (checkGenPerm1080_all r) L.1 (Nat.zero_le _) L.2 (by omega)
  simp only [L.2, ↓reduceDIte] at h1
  have hLp : genLagLp r L.1 < 135 := by by_contra h; simp [h] at h1
  simp only [hLp, ↓reduceDIte] at h1
  let Lp : Fin 135 := ⟨genLagLp r L.1, hLp⟩
  let jpNat := (genLagMap8 r L.1 / 8 ^ j.1) % 8
  have hjp : jpNat < 8 := Nat.mod_lt _ (by decide)
  let jp : Fin 8 := ⟨jpNat, hjp⟩
  have hkpL : (⟨(genPerm1080 r k).1 / 8, by omega⟩ : Fin 135) = Lp := by
    apply Fin.ext; dsimp [genPerm1080, genPerm1080Nat, Lp, L, j, jpNat]
    have hm : (genLagMap8 r (k.1 / 8) / 8 ^ (k.1 % 8)) % 8 < 8 := Nat.mod_lt _ (by decide)
    omega
  have hkpj : (⟨(genPerm1080 r k).1 % 8, by omega⟩ : Fin 8) = jp := by
    apply Fin.ext; dsimp [genPerm1080, genPerm1080Nat, jp, L, j, jpNat]
    have hm : (genLagMap8 r (k.1 / 8) / 8 ^ (k.1 % 8)) % 8 < 8 := Nat.mod_lt _ (by decide)
    omega
  have hperm : permOf (genC3 r).1 a = (genStep63 r a).1 := by simp [genC3, genPermBool, permOf]
  have hsgn : sgnBoolOf (genC3 r).1 a = (genStep63 r a).2 := by simp [genC3, genPermBool, sgnBoolOf]
  simp only [stabVerts, hkpL, hkpj, hperm, hsgn]
  change sgnReal (genStep63 r a).2 * (stabVertInt L j a : ℝ) = (stabVertInt Lp jp (genStep63 r a).1 : ℝ)
  have himg_e : ∀ e : Fin 7,
      ∃ ep : Fin 7,
        (genStep63 r ((tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).pred (fun h =>
          Fin.succ_ne_zero e (tripleProdIdx_injective_of_valid (lagGens_valid L) (h.trans (tripleProdIdx_zero _ _ _).symm))))).1.succ =
          tripleProdIdx (lagGens Lp).1 (lagGens Lp).2.1 (lagGens Lp).2.2 ep.succ ∧
        (xor (genStepNat r.1 (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).1).2
          (tripleSignNeg j.1 e.succ.1 (tripleProdBaseSign (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ == -1))) =
          tripleSignNeg jp.1 ep.succ.1 (tripleProdBaseSign (lagGens Lp).1 (lagGens Lp).2.1 (lagGens Lp).2.2 ep.succ == -1) := by
    intro e
    have h2 := allRangePow2_spec 3 1 8 _ h1 e.succ.1 (Nat.succ_le_succ (Nat.zero_le _)) e.succ.2 (by omega)
    simp only [e.succ.2, ↓reduceDIte] at h2
    let epNat := (genLagEMap r L.1 / 8 ^ (e.succ.1 - 1)) % 8
    have hep : epNat < 8 := Nat.mod_lt _ (by decide)
    simp only [epNat, hep, ↓reduceDIte] at h2
    split at h2
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      have hj_ok := allRangePow2_spec 3 0 8 _ h2 j.1 (Nat.zero_le _) j.2 (by omega)
      simp only [beq_iff_eq] at hj_ok
      refine ⟨⟨epNat - 1, by omega⟩, ?_, ?_⟩
      · apply Fin.ext
        have heq_ep : (⟨epNat - 1, by omega⟩ : Fin 7).succ = ⟨epNat, hep⟩ := Fin.ext (by dsimp; omega)
        rw [heq_ep]
        simp only [genStep63, genStep, Fin.val_succ, Fin.val_pred]
        have hne_idx : tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ ≠ 0 :=
          fun h => Fin.succ_ne_zero e (tripleProdIdx_injective_of_valid (lagGens_valid L) (h.trans (tripleProdIdx_zero _ _ _).symm))
        have hsp : (((tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).pred hne_idx).succ).1 =
            (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).1 := by rw [Fin.succ_pred]
        have hne := genStepNat_ne_zero r ((tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).pred hne_idx)
        rw [hsp] at hne
        have hpos : 0 < (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).1 :=
          Nat.pos_of_ne_zero (fun h => hne_idx (Fin.ext h))
        rw [Nat.sub_add_cancel hpos]
        have hq : (genStepNat r.1 (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).1).1 =
            (tripleProdIdx (lagGens Lp).1 (lagGens Lp).2.1 (lagGens Lp).2.2 ⟨epNat, hep⟩).1 := hcond.1
        rw [hq] at hne ⊢
        omega
      · have heq_ep : (⟨epNat - 1, by omega⟩ : Fin 7).succ = ⟨epNat, hep⟩ := Fin.ext (by dsimp; omega)
        have hbn1 : lagBaseNeg L.1 e.succ.1 = (tripleProdBaseSign (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ == -1) :=
          lagBaseNeg_eq L e
        have hbn2 : lagBaseNeg Lp.1 epNat = (tripleProdBaseSign (lagGens Lp).1 (lagGens Lp).2.1 (lagGens Lp).2.2 (⟨epNat - 1, by omega⟩ : Fin 7).succ == -1) := by
          have h := lagBaseNeg_eq Lp ⟨epNat - 1, by omega⟩
          have hval : ((⟨epNat - 1, by omega⟩ : Fin 7).succ).1 = epNat := by dsimp; omega
          rwa [hval] at h
        rw [← hbn1, ← hbn2]
        have hts : ∀ (jv ev : ℕ) (bn : Bool), tripleSignNeg jv ev bn = xor (tripleSignNeg jv ev false) bn := by
          intro jv ev bn; unfold tripleSignNeg; cases bn <;> simp
        rw [hts j.1 e.succ.1, hts jp.1 ((⟨epNat - 1, by omega⟩ : Fin 7).succ).1]
        have hval_ep : ((⟨epNat - 1, by omega⟩ : Fin 7).succ).1 = epNat := by dsimp; omega
        rw [hval_ep]
        have hxor_alg : ∀ s t b1 b2 u : Bool, (xor t (xor (xor b1 s) b2) = u) → xor s (xor t b1) = xor u b2 := by
          intro s t b1 b2 u h; subst h; cases s <;> cases t <;> cases b1 <;> cases b2 <;> decide
        exact hxor_alg _ _ _ _ _ hj_ok
    · exact absurd h2 (by decide)
  have hint : (if (genStep63 r a).2 then -stabVertInt L j a else stabVertInt L j a) =
      stabVertInt Lp jp (genStep63 r a).1 := by
    by_cases hmem : ∃ e : Fin 7, tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ = a.succ
    · obtain ⟨e, he⟩ := hmem
      obtain ⟨ep, hep_idx, hep_sgn⟩ := himg_e e
      have ha_eq : a = (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).pred (fun h =>
          Fin.succ_ne_zero e (tripleProdIdx_injective_of_valid (lagGens_valid L) (h.trans (tripleProdIdx_zero _ _ _).symm))) := by
        apply Fin.succ_inj.mp; rw [Fin.succ_pred]; exact he.symm
      have ha'_eq : (genStep63 r a).1 = (tripleProdIdx (lagGens Lp).1 (lagGens Lp).2.1 (lagGens Lp).2.2 ep.succ).pred (fun h =>
          Fin.succ_ne_zero ep (tripleProdIdx_injective_of_valid (lagGens_valid Lp) (h.trans (tripleProdIdx_zero _ _ _).symm))) := by
        apply Fin.succ_inj.mp; rw [Fin.succ_pred, ha_eq]; exact hep_idx
      have hsgn_eq : (genStep63 r a).2 = (genStepNat r.1 (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).1).2 := by
        rw [he]; rfl
      rw [ha'_eq, stabVertInt_at_triple Lp jp ep, hsgn_eq]
      have hstL : stabVertInt L j a = tripleProdSign (j.1 % 2 == 0) ((j.1 / 2) % 2 == 0) (j.1 / 4 == 0) (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ := by
        rw [ha_eq]; exact stabVertInt_at_triple L j e
      rw [hstL, tripleProdSign_eq_sgn, tripleProdSign_eq_sgn, ← hep_sgn]
      cases (genStepNat r.1 (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).1).2 <;>
        cases tripleSignNeg j.1 e.succ.1 (tripleProdBaseSign (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ == -1) <;> decide
    · push Not at hmem
      have hzero_l : stabVertInt L j a = 0 := stabVertInt_eq_zero_of_not_in_span L j a hmem
      rw [hzero_l, neg_zero, ite_self]
      symm
      refine stabVertInt_eq_zero_of_not_in_span Lp jp (genStep63 r a).1 fun ep0 hep0 => ?_
      let fMap : Fin 7 → Fin 63 := fun e =>
        (genStep63 r ((tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).pred (fun h =>
          Fin.succ_ne_zero e (tripleProdIdx_injective_of_valid (lagGens_valid L) (h.trans (tripleProdIdx_zero _ _ _).symm))))).1
      let spanLp : Finset (Fin 63) := Finset.univ.image fun f : Fin 7 =>
        (tripleProdIdx (lagGens Lp).1 (lagGens Lp).2.1 (lagGens Lp).2.2 f.succ).pred (fun h =>
          Fin.succ_ne_zero f (tripleProdIdx_injective_of_valid (lagGens_valid Lp) (h.trans (tripleProdIdx_zero _ _ _).symm)))
      have hf_sub : Finset.univ.image fMap ⊆ spanLp := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨e, _, rfl⟩
        obtain ⟨ep, hep_idx, _⟩ := himg_e e
        refine Finset.mem_image.mpr ⟨ep, Finset.mem_univ ep, ?_⟩
        apply Fin.succ_inj.mp; rw [Fin.succ_pred]; exact hep_idx.symm
      have hf_inj : Function.Injective fMap := by
        intro e1 e2 heq
        have hp_inj : Function.Injective (fun x : Fin 63 => (genStep63 r x).1) := (permEquiv (genC3 r)).injective
        have h2 := congr_arg Fin.succ (hp_inj heq)
        rw [Fin.succ_pred, Fin.succ_pred] at h2
        exact Fin.succ_inj.mp (tripleProdIdx_injective_of_valid (lagGens_valid L) h2)
      have hsp_inj : Function.Injective (fun f : Fin 7 =>
          (tripleProdIdx (lagGens Lp).1 (lagGens Lp).2.1 (lagGens Lp).2.2 f.succ).pred (fun h =>
            Fin.succ_ne_zero f (tripleProdIdx_injective_of_valid (lagGens_valid Lp) (h.trans (tripleProdIdx_zero _ _ _).symm)))) := by
        intro f1 f2 h
        have h2 := congr_arg Fin.succ h
        rw [Fin.succ_pred, Fin.succ_pred] at h2
        exact Fin.succ_inj.mp (tripleProdIdx_injective_of_valid (lagGens_valid Lp) h2)
      have hcard_eq : (Finset.univ.image fMap).card = spanLp.card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_image_of_injective _ hsp_inj]
      have heq_set : Finset.univ.image fMap = spanLp := Finset.eq_of_subset_of_card_le hf_sub (le_of_eq hcard_eq.symm)
      have hmem_sp : (genStep63 r a).1 ∈ spanLp := by
        refine Finset.mem_image.mpr ⟨ep0, Finset.mem_univ ep0, ?_⟩
        apply Fin.succ_inj.mp; rw [Fin.succ_pred]; exact hep0
      rw [← heq_set] at hmem_sp
      rcases Finset.mem_image.mp hmem_sp with ⟨e0, _, he0⟩
      have hp_inj : Function.Injective (fun x : Fin 63 => (genStep63 r x).1) := (permEquiv (genC3 r)).injective
      have h2 := congr_arg Fin.succ (hp_inj he0)
      rw [Fin.succ_pred] at h2
      exact hmem e0 h2
  have hcast : (if (genStep63 r a).2 then (-stabVertInt L j a : ℝ) else (stabVertInt L j a : ℝ)) =
      (stabVertInt Lp jp (genStep63 r a).1 : ℝ) := by
    rw [← hint]; cases (genStep63 r a).2 <;> simp
  rw [← hcast]
  cases (genStep63 r a).2 <;> simp [sgnReal]

lemma actC3_gen_dot (r : Fin 12) (x : Fin 63 → ℝ) (k : Fin 1080) :
    ∑ a : Fin 63, actC3 (genC3 r) x a * stabVerts k a =
      ∑ a : Fin 63, x a * stabVerts (genPerm1080 r k) a := by
  have h1 : ∀ a : Fin 63, actC3 (genC3 r) x a * stabVerts k a =
      x (permEquiv (genC3 r) a) * stabVerts (genPerm1080 r k) (permEquiv (genC3 r) a) := by
    intro a
    rw [actC3, mul_comm (sgnReal _) (x _), mul_assoc, genStep_stabVerts r k a]
    rfl
  simp_rw [h1]
  exact Fintype.sum_equiv (permEquiv (genC3 r)) _ _ (fun _ => rfl)

lemma pauliPhase_zero_left (g : Fin 64) : pauliPhase 0 g = 0 := by
  have h : allRangePow2 6 0 64 (fun u => if hu : u < 64 then pauliPhase 0 ⟨u, hu⟩ == 0 else true) = true := by rfl
  have h1 := allRangePow2_spec 6 0 64 _ h g.1 (Nat.zero_le _) g.2 (by omega)
  simp only [g.2, ↓reduceDIte, beq_iff_eq] at h1
  exact h1

lemma pauliPhase_zero_right (g : Fin 64) : pauliPhase g 0 = 0 := by
  have h : allRangePow2 6 0 64 (fun u => if hu : u < 64 then pauliPhase ⟨u, hu⟩ 0 == 0 else true) = true := by rfl
  have h1 := allRangePow2_spec 6 0 64 _ h g.1 (Nat.zero_le _) g.2 (by omega)
  simp only [g.2, ↓reduceDIte, beq_iff_eq] at h1
  exact h1

/-- Fast O(134 + 135) proof that all 135 canonical Lagrangians have pairwise distinct 7-element spans! -/
lemma lagGens_strictMono : ∀ L1 L2 : Fin 135, L1.1 < L2.1 →
    tripleKey (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 <
      tripleKey (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 := by
  have hstep : allRangePow2 8 0 134 (fun i =>
      if hi : i + 1 < 135 then
        let t1 := lagGens ⟨i, by omega⟩
        let t2 := lagGens ⟨i + 1, hi⟩
        decide (tripleKey t1.1 t1.2.1 t1.2.2 < tripleKey t2.1 t2.2.1 t2.2.2)
      else true) = true := by rfl
  have hsucc : ∀ i (hi : i + 1 < 135),
      tripleKey (lagGens ⟨i, by omega⟩).1 (lagGens ⟨i, by omega⟩).2.1 (lagGens ⟨i, by omega⟩).2.2 <
      tripleKey (lagGens ⟨i + 1, hi⟩).1 (lagGens ⟨i + 1, hi⟩).2.1 (lagGens ⟨i + 1, hi⟩).2.2 := by
    intro i hi
    have h := allRangePow2_spec 8 0 134 _ hstep i (Nat.zero_le _) (by omega) (by omega)
    simp only [hi, ↓reduceDIte, decide_eq_true_eq] at h
    exact h
  intro L1 L2 hlt
  have hind : ∀ d (hd : L1.1 + d + 1 < 135),
      tripleKey (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 <
      tripleKey (lagGens ⟨L1.1 + d + 1, hd⟩).1 (lagGens ⟨L1.1 + d + 1, hd⟩).2.1 (lagGens ⟨L1.1 + d + 1, hd⟩).2.2 := by
    intro d
    induction d with
    | zero => intro hd; exact hsucc L1.1 hd
    | succ d ih =>
      intro hd
      exact lt_trans (ih (by omega)) (hsucc (L1.1 + d + 1) hd)
  have hEq : (⟨L1.1 + (L2.1 - L1.1 - 1) + 1, by omega⟩ : Fin 135) = L2 := Fin.ext (by dsimp; omega)
  have hres := hind (L2.1 - L1.1 - 1) (by omega)
  rwa [hEq] at hres

/-- Every canonical Lagrangian `lagGens L` is strictly lexicographically minimal in its 7-element span (`135` checks!). -/
lemma lagGens_canon_order (L : Fin 135) :
    let t := lagGens L
    (∀ e : Fin 7, t.1.1 ≤ (tripleProdIdx t.1 t.2.1 t.2.2 e.succ).1) ∧
    (∀ e : Fin 7, tripleProdIdx t.1 t.2.1 t.2.2 e.succ ≠ t.1 → t.2.1.1 ≤ (tripleProdIdx t.1 t.2.1 t.2.2 e.succ).1) ∧
    (∀ e : Fin 7, tripleProdIdx t.1 t.2.1 t.2.2 e.succ ≠ t.1 → tripleProdIdx t.1 t.2.1 t.2.2 e.succ ≠ t.2.1 →
      tripleProdIdx t.1 t.2.1 t.2.2 e.succ ≠ pauliXor t.1 t.2.1 → t.2.2.1 ≤ (tripleProdIdx t.1 t.2.1 t.2.2 e.succ).1) := by
  have hchk : allRangePow2 8 0 135 (fun i =>
      if hi : i < 135 then
        let t := lagGens ⟨i, hi⟩
        allRangePow2 3 1 8 fun e =>
          if he : e < 8 then
            let x := tripleProdIdx t.1 t.2.1 t.2.2 ⟨e, he⟩
            decide (t.1.1 ≤ x.1) &&
            (if x == t.1 then true else decide (t.2.1.1 ≤ x.1)) &&
            (if (x == t.1) || (x == t.2.1) || (x == pauliXor t.1 t.2.1) then true else decide (t.2.2.1 ≤ x.1))
          else true
      else true) = true := by rfl
  have h1 := allRangePow2_spec 8 0 135 _ hchk L.1 (Nat.zero_le _) L.2 (by omega)
  simp only [L.2, ↓reduceDIte] at h1
  refine ⟨?_, ?_, ?_⟩
  · intro e
    have h2 := allRangePow2_spec 3 1 8 _ h1 e.succ.1 (Nat.succ_le_succ (Nat.zero_le _)) e.succ.2 (by omega)
    simp only [e.succ.2, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h2.1.1
  · intro e hne1
    have h2 := allRangePow2_spec 3 1 8 _ h1 e.succ.1 (Nat.succ_le_succ (Nat.zero_le _)) e.succ.2 (by omega)
    simp only [e.succ.2, ↓reduceDIte, Bool.and_eq_true, beq_false_of_ne hne1, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
    exact h2.1.2
  · intro e hne1 hne2 hne3
    have h2 := allRangePow2_spec 3 1 8 _ h1 e.succ.1 (Nat.succ_le_succ (Nat.zero_le _)) e.succ.2 (by omega)
    simp only [e.succ.2, ↓reduceDIte, Bool.and_eq_true, beq_false_of_ne hne1, beq_false_of_ne hne2,
      beq_false_of_ne hne3, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
    exact h2.2

lemma stabVerts_injective : Function.Injective stabVerts := by
  intro k1 k2 heq
  let L1 : Fin 135 := ⟨k1.1 / 8, by omega⟩
  let j1 : Fin 8 := ⟨k1.1 % 8, by omega⟩
  let L2 : Fin 135 := ⟨k2.1 / 8, by omega⟩
  let j2 : Fin 8 := ⟨k2.1 % 8, by omega⟩
  -- Same support on Fin 63 implies identical 7-element spans, hence identical canonical triples, hence L1 = L2!
  have hspan_eq : ∀ e : Fin 7, ∃ f : Fin 7,
      tripleProdIdx (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 f.succ =
      tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 e.succ := by
    intro e
    let a := (tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 e.succ).pred (fun h =>
      Fin.succ_ne_zero e (tripleProdIdx_injective_of_valid (lagGens_valid L1) (h.trans (tripleProdIdx_zero _ _ _).symm)))
    have ha_s : a.succ = tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 e.succ := Fin.succ_pred _ _
    by_contra hall
    push Not at hall
    have hv1 : stabVerts k1 a ≠ 0 := by
      change (stabVertInt L1 j1 a : ℝ) ≠ 0
      rw [stabVertInt_at_triple L1 j1 e]
      exact Int.cast_ne_zero.mpr (tripleProdSign_ne_zero _ _ _ _ _ _ _)
    have hv2 : stabVerts k2 a = 0 := by
      change (stabVertInt L2 j2 a : ℝ) = 0
      have hz := stabVertInt_eq_zero_of_not_in_span L2 j2 a (fun f hf => hall f (hf.trans ha_s))
      simp [hz]
    exact hv1 (by rw [heq]; exact hv2)
  have hspan_eq' : ∀ f : Fin 7, ∃ e : Fin 7,
      tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 e.succ =
      tripleProdIdx (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 f.succ := by
    intro f
    let a := (tripleProdIdx (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 f.succ).pred (fun h =>
      Fin.succ_ne_zero f (tripleProdIdx_injective_of_valid (lagGens_valid L2) (h.trans (tripleProdIdx_zero _ _ _).symm)))
    have ha_s : a.succ = tripleProdIdx (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 f.succ := Fin.succ_pred _ _
    by_contra hall
    push Not at hall
    have hv2 : stabVerts k2 a ≠ 0 := by
      change (stabVertInt L2 j2 a : ℝ) ≠ 0
      rw [stabVertInt_at_triple L2 j2 f]
      exact Int.cast_ne_zero.mpr (tripleProdSign_ne_zero _ _ _ _ _ _ _)
    have hv1 : stabVerts k1 a = 0 := by
      change (stabVertInt L1 j1 a : ℝ) = 0
      have hz := stabVertInt_eq_zero_of_not_in_span L1 j1 a (fun e he => hall e (he.trans ha_s))
      simp [hz]
    exact hv2 (by rw [← heq]; exact hv1)
  have hL : L1 = L2 := by
    have ho1 := lagGens_canon_order L1
    have ho2 := lagGens_canon_order L2
    have h1_0 : tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 (0 : Fin 7).succ = (lagGens L1).1 := by
      simp [tripleProdIdx, pauliXor_zero_right]
    have h2_0 : tripleProdIdx (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 (0 : Fin 7).succ = (lagGens L2).1 := by
      simp [tripleProdIdx, pauliXor_zero_right]
    have h1_1 : tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 (1 : Fin 7).succ = (lagGens L1).2.1 := by
      simp [tripleProdIdx, pauliXor_zero_left, pauliXor_zero_right]
    have h2_1 : tripleProdIdx (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 (1 : Fin 7).succ = (lagGens L2).2.1 := by
      simp [tripleProdIdx, pauliXor_zero_left, pauliXor_zero_right]
    have h1_3 : tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 (3 : Fin 7).succ = (lagGens L1).2.2 := by
      simp [tripleProdIdx, pauliXor_self, pauliXor_zero_left]
    have h2_3 : tripleProdIdx (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 (3 : Fin 7).succ = (lagGens L2).2.2 := by
      simp [tripleProdIdx, pauliXor_self, pauliXor_zero_left]
    have hg1 : (lagGens L1).1 = (lagGens L2).1 := by
      obtain ⟨f, hf⟩ := hspan_eq 0; rw [h1_0] at hf
      obtain ⟨e, he⟩ := hspan_eq' 0; rw [h2_0] at he
      have hle1 := ho2.1 f; rw [hf] at hle1
      have hle2 := ho1.1 e; rw [he] at hle2
      exact Fin.ext (le_antisymm hle2 hle1)
    have hv1 := lagGens_valid L1; unfold isValidLagTriple at hv1; simp only [Bool.and_eq_true, bne_iff_ne] at hv1
    have hv2 := lagGens_valid L2; unfold isValidLagTriple at hv2; simp only [Bool.and_eq_true, bne_iff_ne] at hv2
    have hg2 : (lagGens L1).2.1 = (lagGens L2).2.1 := by
      obtain ⟨f, hf⟩ := hspan_eq 1; rw [h1_1] at hf
      obtain ⟨e, he⟩ := hspan_eq' 1; rw [h2_1] at he
      have hle1 := ho2.2.1 f (by rw [hf, ← hg1]; exact fun h => hv1.1.1.1.2 h.symm)
      rw [hf] at hle1
      have hle2 := ho1.2.1 e (by rw [he, hg1]; exact fun h => hv2.1.1.1.2 h.symm)
      rw [he] at hle2
      exact Fin.ext (le_antisymm hle2 hle1)
    have hg3 : (lagGens L1).2.2 = (lagGens L2).2.2 := by
      obtain ⟨f, hf⟩ := hspan_eq 3; rw [h1_3] at hf
      obtain ⟨e, he⟩ := hspan_eq' 3; rw [h2_3] at he
      have hle1 := ho2.2.2 f
        (by rw [hf, ← hg1]; exact fun h => hv1.1.1.2 h.symm)
        (by rw [hf, ← hg2]; exact fun h => hv1.1.2 h.symm)
        (by rw [hf, ← hg1, ← hg2]; exact fun h => hv1.2 h)
      rw [hf] at hle1
      have hle2 := ho1.2.2 e
        (by rw [he, hg1]; exact fun h => hv2.1.1.2 h.symm)
        (by rw [he, hg2]; exact fun h => hv2.1.2 h.symm)
        (by rw [he, hg1, hg2]; exact fun h => hv2.2 h)
      rw [he] at hle2
      exact Fin.ext (le_antisymm hle2 hle1)
    have hkey : tripleKey (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 =
        tripleKey (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 := by rw [hg1, hg2, hg3]
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact absurd hkey (ne_of_lt (lagGens_strictMono L1 L2 hlt))
    · exact absurd hkey.symm (ne_of_lt (lagGens_strictMono L2 L1 hgt))
  have hj : j1 = j2 := by
    have hpt : ∀ e : Fin 7,
        tripleProdSign (j1.1 % 2 == 0) ((j1.1 / 2) % 2 == 0) (j1.1 / 4 == 0) (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 e.succ =
        tripleProdSign (j2.1 % 2 == 0) ((j2.1 / 2) % 2 == 0) (j2.1 / 4 == 0) (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 e.succ := by
      intro e
      let a := (tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 e.succ).pred (fun h =>
        Fin.succ_ne_zero e (tripleProdIdx_injective_of_valid (lagGens_valid L1) (h.trans (tripleProdIdx_zero _ _ _).symm)))
      have hval := congr_fun heq a
      change (stabVertInt L1 j1 a : ℝ) = (stabVertInt L2 j2 a : ℝ) at hval
      rw [← hL, stabVertInt_at_triple L1 j1 e, stabVertInt_at_triple L1 j2 e] at hval
      exact_mod_cast hval
    have hbool_inj : ∀ b1 b2 : Bool, boolSign b1 = boolSign b2 → b1 = b2 := by
      intro b1 b2 h; cases b1 <;> cases b2 <;> simp_all [boolSign]
    have h0 : boolSign (j1.1 % 2 == 0) = boolSign (j2.1 % 2 == 0) := by
      have h := hpt 0; unfold tripleProdSign tripleProdBaseSign commSign at h
      simpa [pauliPhase_zero_left, pauliPhase_zero_right, pauliXor_zero_right] using h
    have h1 : boolSign ((j1.1 / 2) % 2 == 0) = boolSign ((j2.1 / 2) % 2 == 0) := by
      have h := hpt 1; unfold tripleProdSign tripleProdBaseSign commSign at h
      simpa [pauliPhase_zero_left, pauliPhase_zero_right, pauliXor_zero_left] using h
    have h3 : boolSign (j1.1 / 4 == 0) = boolSign (j2.1 / 4 == 0) := by
      have h := hpt 3; unfold tripleProdSign tripleProdBaseSign commSign at h
      simpa [pauliPhase_zero_left, pauliPhase_zero_right, pauliXor_zero_left] using h
    have hb0 := hbool_inj _ _ h0
    have hb1 := hbool_inj _ _ h1
    have hb2 := hbool_inj _ _ h3
    have hq0 : (j1.1 % 2 = 0) ↔ (j2.1 % 2 = 0) := by
      have := congr_arg (· = true) hb0; simpa [beq_iff_eq] using this
    have hq1 : ((j1.1 / 2) % 2 = 0) ↔ ((j2.1 / 2) % 2 = 0) := by
      have := congr_arg (· = true) hb1; simpa [beq_iff_eq] using this
    have hq2 : (j1.1 / 4 = 0) ↔ (j2.1 / 4 = 0) := by
      have := congr_arg (· = true) hb2; simpa [beq_iff_eq] using this
    have hj1 := j1.2; have hj2 := j2.2
    exact Fin.ext (by omega)
  have hLv : k1.1 / 8 = k2.1 / 8 := congr_arg Fin.val hL
  have hjv : k1.1 % 8 = k2.1 % 8 := congr_arg Fin.val hj
  exact Fin.ext (by omega)

lemma genPerm1080_bijective (r : Fin 12) : Function.Bijective (genPerm1080 r) := by
  refine (Finite.injective_iff_bijective).mp fun k1 k2 h => stabVerts_injective ?_
  ext a
  have h1 := genStep_stabVerts r k1 a
  have h2 := genStep_stabVerts r k2 a
  rw [h] at h1
  have h3 : sgnReal (sgnBoolOf (genC3 r).1 a) * stabVerts k1 a =
      sgnReal (sgnBoolOf (genC3 r).1 a) * stabVerts k2 a := h1.trans h2.symm
  have hnz : sgnReal (sgnBoolOf (genC3 r).1 a) ≠ 0 := by cases sgnBoolOf (genC3 r).1 a <;> norm_num [sgnReal]
  exact mul_left_cancel₀ hnz h3

lemma actC3_sum_P8 (g : Clifford3) (x : Fin 63 → ℝ) :
    ∑ k : Fin 1080, P8 (∑ a : Fin 63, actC3 g x a * stabVerts k a) =
      ∑ k : Fin 1080, P8 (∑ a : Fin 63, x a * stabVerts k a) := by
  have hmem : ∀ h (hh : h ∈ Clifford3), ∀ y : Fin 63 → ℝ,
      ∑ k : Fin 1080, P8 (∑ a : Fin 63, actC3 ⟨h, hh⟩ y a * stabVerts k a) =
        ∑ k : Fin 1080, P8 (∑ a : Fin 63, y a * stabVerts k a) := by
    intro h hh
    refine Subgroup.closure_induction (p := fun h hh => ∀ y : Fin 63 → ℝ,
      ∑ k : Fin 1080, P8 (∑ a : Fin 63, actC3 ⟨h, hh⟩ y a * stabVerts k a) =
        ∑ k : Fin 1080, P8 (∑ a : Fin 63, y a * stabVerts k a)) ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨r, rfl⟩ y
      change ∑ k : Fin 1080, P8 (∑ a : Fin 63, actC3 (genC3 r) y a * stabVerts k a) = _
      simp_rw [actC3_gen_dot r y]
      exact Fintype.sum_equiv (Equiv.ofBijective (genPerm1080 r) (genPerm1080_bijective r)) _ _ (fun _ => rfl)
    · intro y
      change ∑ k : Fin 1080, P8 (∑ a : Fin 63, actC3 1 y a * stabVerts k a) = _
      simp_rw [actC3_one]
    · intro g1 g2 hg1 hg2 ih1 ih2 y
      have hmul : actC3 ⟨g1 * g2, Clifford3.mul_mem hg1 hg2⟩ y =
          actC3 ⟨g2, hg2⟩ (actC3 ⟨g1, hg1⟩ y) := actC3_mul ⟨g1, hg1⟩ ⟨g2, hg2⟩ y
      simp_rw [hmul]
      rw [ih2 (actC3 ⟨g1, hg1⟩ y), ih1 y]
    · intro g1 hg1 ih1 y
      have hinv : actC3 ⟨g1, hg1⟩ (actC3 ⟨g1⁻¹, Clifford3.inv_mem hg1⟩ y) = y := by
        rw [← actC3_mul ⟨g1⁻¹, Clifford3.inv_mem hg1⟩ ⟨g1, hg1⟩ y]
        have h1 : (⟨g1⁻¹, Clifford3.inv_mem hg1⟩ : Clifford3) * ⟨g1, hg1⟩ = 1 :=
          inv_mul_cancel (⟨g1, hg1⟩ : Clifford3)
        rw [h1, actC3_one]
      rw [← ih1 (actC3 ⟨g1⁻¹, Clifford3.inv_mem hg1⟩ y), hinv]
  exact hmem g.1 g.2 x

def words1080_0 : Tree8 (List (Fin 12)) := (.node (.node (.node (.leaf []) (.leaf [2, 4, 5]) (.leaf [0, 1]) (.leaf [0, 1, 7, 0]) (.leaf [0, 4, 5, 6]) (.leaf [0, 2, 3]) (.leaf [0, 1, 2, 7]) (.leaf [0, 2, 3, 9])) (.node (.leaf [4]) (.leaf [2, 3, 4]) (.leaf [0, 7]) (.leaf [0, 1, 7, 4]) (.leaf [0, 1, 4, 6]) (.leaf [0, 1, 2]) (.leaf [0, 6, 0, 7]) (.leaf [0, 1, 2, 9])) (.node (.leaf [4, 5]) (.leaf [2, 3, 4, 5]) (.leaf [0, 1, 7]) (.leaf [0, 1, 4, 10]) (.leaf [0, 1, 4, 5, 6]) (.leaf [0, 1, 2, 3]) (.leaf [0, 1, 6, 2, 7]) (.leaf [0, 1, 2, 3, 9])) (.node (.leaf [2]) (.leaf [2, 9, 2]) (.leaf [0, 4]) (.leaf [0, 6]) (.leaf [0, 6, 7, 4]) (.leaf [0, 6, 0]) (.leaf [0, 2, 3, 7]) (.leaf [0, 6, 0, 9])) (.node (.leaf [2, 3]) (.leaf [2, 3, 9, 2]) (.leaf [0, 4, 5]) (.leaf [0, 1, 6]) (.leaf [0, 1, 7, 0, 6]) (.leaf [0, 1, 6, 0]) (.leaf [0, 1, 2, 3, 7]) (.leaf [0, 1, 6, 0, 9])) (.node (.leaf [2, 9]) (.leaf [2, 3, 9, 4]) (.leaf [0, 1, 4]) (.leaf [0, 6, 7]) (.leaf [0, 1, 6, 7, 4]) (.leaf [0, 1, 6, 2]) (.leaf [0, 1, 6, 0, 7]) (.leaf [0, 1, 6, 2, 9])) (.node (.leaf [2, 3, 9]) (.leaf [2, 3, 4, 11]) (.leaf [0, 1, 4, 5]) (.leaf [0, 1, 6, 7]) (.leaf [0, 1, 4, 10, 6]) (.leaf [0, 1, 2, 8]) (.leaf [0, 1, 2, 8, 7]) (.leaf [0, 1, 2, 8, 9])) (.node (.leaf [2, 4]) (.leaf [0]) (.leaf [0, 7, 0]) (.leaf [0, 4, 6]) (.leaf [0, 2]) (.leaf [0, 2, 7]) (.leaf [0, 2, 9]) (.leaf [0, 2, 7, 8]))) (.node (.node (.leaf [0, 1, 1, 0]) (.leaf [0, 1, 1, 0, 2, 4, 5]) (.leaf [0, 1, 2, 3, 3, 2]) (.leaf [0, 1, 2, 3, 3, 2, 7, 0]) (.leaf [0, 4, 5, 6, 0, 6, 0]) (.leaf [0, 2, 3, 4, 5, 5, 4]) (.leaf [0, 1, 2, 4, 5, 10, 4]) (.leaf [0, 2, 3, 4, 5, 11, 4])) (.node (.leaf [0, 1, 1, 0, 4]) (.leaf [0, 1, 1, 0, 2, 3, 4]) (.leaf [0, 2, 3, 3, 2, 7]) (.leaf [0, 1, 2, 3, 3, 2, 7, 4]) (.leaf [0, 1, 2, 3, 4, 8, 2]) (.leaf [0, 1, 2, 4, 5, 5, 4]) (.leaf [0, 2, 7, 0, 7, 8, 0]) (.leaf [0, 1, 2, 9, 2, 9, 2])) (.node (.leaf [0, 1, 1, 0, 4, 5]) (.leaf [0, 1, 1, 0, 2, 3, 4, 5]) (.leaf [0, 1, 2, 3, 3, 2, 7]) (.leaf [0, 1, 2, 3, 3, 2, 4, 10]) (.leaf [0, 1, 2, 3, 4, 5, 8, 2]) (.leaf [0, 1, 2, 3, 4, 5, 5, 4]) (.leaf [0, 1, 4, 5, 10, 4, 6, 2]) (.leaf [0, 1, 2, 3, 4, 5, 11, 4])) (.node (.leaf [0, 1, 1, 0, 2]) (.leaf [0, 1, 1, 0, 2, 9, 2]) (.leaf [0, 2, 3, 3, 2, 4]) (.leaf [0, 6, 0, 6, 0]) (.leaf [0, 2, 9, 2, 11, 7, 0]) (.leaf [0, 4, 5, 5, 4, 6, 0]) (.leaf [0, 2, 3, 7, 0, 7, 0]) (.leaf [0, 2, 7, 0, 7, 8, 2])) (.node (.leaf [0, 1, 1, 0, 2, 3]) (.leaf [0, 1, 1, 0, 2, 3, 9, 2]) (.leaf [0, 2, 3, 3, 2, 4, 5]) (.leaf [0, 1, 2, 3, 8, 2]) (.leaf [0, 2, 9, 2, 11, 7, 0, 5]) (.leaf [0, 1, 4, 5, 5, 4, 6, 0]) (.leaf [0, 1, 2, 3, 4, 5, 10, 4]) (.leaf [0, 1, 4, 5, 10, 4, 6, 0])) (.node (.leaf [0, 1, 1, 0, 2, 9]) (.leaf [0, 1, 1, 0, 2, 3, 9, 4]) (.leaf [0, 1, 2, 3, 3, 2, 4]) (.leaf [0, 6, 0, 6, 0, 7]) (.leaf [0, 1, 2, 3, 8, 2, 7, 4]) (.leaf [0, 1, 4, 5, 5, 4, 6, 2]) (.leaf [0, 2, 3, 7, 0, 7, 8, 0]) (.leaf [0, 1, 2, 9, 2, 9, 6, 2])) (.node (.leaf [0, 1, 1, 0, 2, 3, 9]) (.leaf [0, 1, 1, 0, 2, 3, 4, 11]) (.leaf [0, 1, 2, 3, 3, 2, 4, 5]) (.leaf [0, 1, 2, 3, 8, 2, 7]) (.leaf [0, 4, 5, 6, 0, 6, 0, 7]) (.leaf [0, 1, 2, 4, 5, 5, 4, 8]) (.leaf [0, 2, 3, 7, 0, 7, 0, 6]) (.leaf [0, 1, 2, 9, 2, 9, 2, 8])) (.node (.leaf [0, 1, 1, 0, 2, 4]) (.leaf [0, 2, 3, 3, 2]) (.leaf [0, 2, 3, 3, 2, 7, 0]) (.leaf [0, 4, 6, 0, 6, 0]) (.leaf [0, 2, 4, 5, 5, 4]) (.leaf [0, 2, 7, 0, 7, 0]) (.leaf [0, 2, 9, 2, 9, 2]) (.leaf [0, 2, 7, 0, 7, 0, 8]))) (.node (.node (.leaf [2, 3, 3, 2]) (.leaf [2, 3, 3, 4, 5]) (.leaf [0, 1, 4, 5, 5, 4]) (.leaf [0, 1, 4, 5, 7]) (.leaf [0, 1, 1, 4, 5, 6]) (.leaf [0, 1, 1, 2, 3]) (.leaf [0, 1, 2, 3, 3, 7]) (.leaf [0, 1, 1, 2, 3, 9])) (.node (.leaf [2, 3, 3, 2, 4]) (.leaf [2, 3, 2, 4]) (.leaf [0, 7, 0, 7, 0]) (.leaf [0, 1, 0, 7, 4]) (.leaf [0, 1, 0, 4, 6]) (.leaf [0, 1, 0, 2]) (.leaf [0, 6, 0, 8, 7]) (.leaf [0, 1, 0, 2, 9])) (.node (.leaf [2, 3, 3, 2, 4, 5]) (.leaf [2, 3, 2, 4, 5]) (.leaf [0, 1, 4, 5, 10, 4]) (.leaf [0, 1, 0, 7, 4, 5]) (.leaf [0, 1, 0, 4, 5, 6]) (.leaf [0, 1, 0, 2, 3]) (.leaf [0, 1, 2, 3, 8, 7]) (.leaf [0, 1, 0, 2, 3, 9])) (.node (.leaf [2, 4, 5, 5, 4]) (.leaf [2, 9, 2, 9]) (.leaf [0, 1, 1, 4]) (.leaf [0, 4, 5, 5, 4, 6]) (.leaf [0, 6, 7, 4, 7]) (.leaf [0, 6, 0, 6]) (.leaf [0, 2, 3, 2, 7]) (.leaf [0, 6, 0, 6, 9])) (.node (.leaf [2, 3, 4, 5, 5, 4]) (.leaf [2, 3, 4, 5, 9]) (.leaf [0, 1, 1, 4, 5]) (.leaf [0, 1, 4, 5, 5, 4, 6]) (.leaf [0, 1, 4, 5, 6, 7]) (.leaf [0, 1, 2, 3, 6]) (.leaf [0, 1, 2, 3, 2, 7]) (.leaf [0, 1, 2, 3, 6, 9])) (.node (.leaf [2, 9, 2, 9, 2]) (.leaf [2, 3, 2, 9, 4]) (.leaf [0, 1, 0, 4]) (.leaf [0, 7, 0, 7, 0, 6]) (.leaf [0, 1, 0, 6, 7, 4]) (.leaf [0, 1, 0, 6, 2]) (.leaf [0, 1, 0, 6, 0, 7]) (.leaf [0, 1, 0, 6, 2, 9])) (.node (.leaf [2, 3, 4, 5, 11, 4]) (.leaf [2, 3, 2, 9, 4, 5]) (.leaf [0, 1, 0, 4, 5]) (.leaf [0, 1, 4, 5, 10, 4, 6]) (.leaf [0, 1, 0, 6, 7, 4, 5]) (.leaf [0, 1, 0, 6, 2, 3]) (.leaf [0, 1, 0, 6, 0, 1, 7]) (.leaf [0, 1, 0, 6, 2, 3, 9])) (.node (.leaf [2, 3, 3, 4]) (.leaf [0, 4, 5, 5, 4]) (.leaf [0, 7, 0, 7]) (.leaf [0, 1, 1, 4, 6]) (.leaf [0, 1, 1, 2]) (.leaf [0, 2, 3, 3, 7]) (.leaf [0, 1, 1, 2, 9]) (.leaf [0, 1, 1, 4, 6, 10]))) (.node (.node (.leaf [0, 1, 1, 0, 6]) (.leaf [0, 1, 1, 0, 4, 5, 6, 2]) (.leaf [0, 1, 2, 3, 3, 2, 9]) (.leaf [0, 1, 1, 0, 4, 5, 6, 10, 0]) (.leaf [0, 1, 1, 0, 4, 5, 6, 0, 6]) (.leaf [0, 1, 1, 0, 2, 3, 7, 0]) (.leaf [0, 1, 1, 0, 4, 6, 2, 10, 1]) (.leaf [0, 1, 1, 0, 2, 3, 7, 0, 9])) (.node (.leaf [0, 1, 1, 0, 4, 6]) (.leaf [0, 1, 1, 0, 2, 3, 2, 4]) (.leaf [0, 1, 1, 0, 4, 6, 10]) (.leaf [0, 1, 0, 2, 3, 3, 2, 7, 4]) (.leaf [0, 1, 2, 3, 4, 6, 0]) (.leaf [0, 1, 0, 2, 4, 5, 5, 4]) (.leaf [0, 2, 7, 0, 10, 9, 4]) (.leaf [0, 1, 0, 2, 9, 2, 9, 2])) (.node (.leaf [0, 1, 1, 0, 4, 5, 6]) (.leaf [0, 1, 1, 0, 2, 3, 2, 4, 5]) (.leaf [0, 1, 1, 0, 4, 6, 10, 1]) (.leaf [0, 1, 1, 0, 4, 5, 6, 0, 7]) (.leaf [0, 1, 2, 3, 4, 5, 6, 0]) (.leaf [0, 1, 0, 2, 3, 4, 5, 5, 4]) (.leaf [0, 1, 2, 3, 4, 8, 11, 4]) (.leaf [0, 1, 0, 2, 3, 4, 5, 11, 4])) (.node (.leaf [0, 1, 1, 0, 2, 7]) (.leaf [0, 1, 1, 0, 2, 7, 9, 2]) (.leaf [0, 1, 1, 0, 4, 6, 0]) (.leaf [0, 1, 1, 0, 2, 7, 8]) (.leaf [0, 2, 9, 2, 11, 7, 0, 7]) (.leaf [0, 1, 1, 0, 2, 7, 8, 0]) (.leaf [0, 2, 3, 2, 7, 0, 7, 0]) (.leaf [0, 2, 9, 2, 11, 7, 4])) (.node (.leaf [0, 1, 1, 0, 2, 3, 7]) (.leaf [0, 1, 1, 0, 2, 3, 4, 5, 9]) (.leaf [0, 1, 1, 0, 4, 5, 6, 0]) (.leaf [0, 1, 1, 0, 2, 7, 8, 1]) (.leaf [0, 1, 2, 3, 4, 5, 8, 2, 7]) (.leaf [0, 1, 1, 0, 2, 3, 7, 8, 0]) (.leaf [0, 1, 2, 3, 2, 4, 5, 10, 4]) (.leaf [0, 1, 2, 3, 4, 6, 10, 4])) (.node (.leaf [0, 1, 1, 0, 2, 7, 9]) (.leaf [0, 1, 1, 0, 2, 3, 2, 9, 4]) (.leaf [0, 1, 0, 2, 3, 3, 2, 4]) (.leaf [0, 6, 0, 6, 0, 9]) (.leaf [0, 1, 2, 3, 4, 6, 10, 0]) (.leaf [0, 1, 0, 4, 5, 5, 4, 6, 2]) (.leaf [0, 2, 3, 7, 0, 10, 9, 4]) (.leaf [0, 1, 2, 9, 2, 11, 7, 4])) (.node (.leaf [0, 1, 1, 0, 2, 3, 7, 9]) (.leaf [0, 1, 1, 0, 4, 5, 6, 2, 9]) (.leaf [0, 1, 0, 2, 3, 3, 2, 4, 5]) (.leaf [0, 1, 2, 3, 8, 2, 9]) (.leaf [0, 1, 2, 3, 4, 5, 6, 10, 0]) (.leaf [0, 1, 1, 0, 2, 3, 7, 0, 6]) (.leaf [0, 1, 2, 3, 4, 5, 10, 9, 4]) (.leaf [0, 1, 2, 3, 4, 5, 11, 7, 4])) (.node (.leaf [0, 1, 1, 0, 4, 6, 2]) (.leaf [0, 2, 3, 3, 2, 9]) (.leaf [0, 1, 1, 0, 4, 6, 10, 0]) (.leaf [0, 1, 1, 0, 4, 6, 0, 6]) (.leaf [0, 1, 1, 0, 2, 7, 0]) (.leaf [0, 1, 1, 0, 4, 6, 2, 10]) (.leaf [0, 1, 1, 0, 2, 7, 0, 9]) (.leaf [0, 6, 0, 8, 7, 0, 10, 4]))) (.node (.node (.leaf [4, 5, 5, 4]) (.leaf [2, 4, 5, 4]) (.leaf [0, 1, 0]) (.leaf [0, 1, 0, 7, 0]) (.leaf [0, 4, 5, 4, 6]) (.leaf [0, 2, 3, 2]) (.leaf [0, 1, 0, 2, 7]) (.leaf [0, 2, 3, 2, 9])) (.node (.leaf [4, 5, 5]) (.leaf [2, 3, 4, 5, 5]) (.leaf [0, 1, 1, 7]) (.leaf [0, 1, 4, 5, 10]) (.leaf [0, 1, 4, 5, 5, 6]) (.leaf [0, 1, 2, 3, 3]) (.leaf [0, 6, 0, 6, 7]) (.leaf [0, 1, 2, 3, 3, 9])) (.node (.leaf [4, 5, 4]) (.leaf [2, 3, 4, 5, 4]) (.leaf [0, 1, 0, 7]) (.leaf [0, 1, 0, 7, 0, 1]) (.leaf [0, 1, 4, 5, 4, 6]) (.leaf [0, 1, 2, 3, 2]) (.leaf [0, 1, 0, 6, 2, 7]) (.leaf [0, 1, 2, 3, 2, 9])) (.node (.leaf [2, 3, 3]) (.leaf [2, 9, 2, 11]) (.leaf [0, 4, 5, 5]) (.leaf [0, 1, 1, 6]) (.leaf [0, 7, 0, 10, 6]) (.leaf [0, 6, 0, 8]) (.leaf [0, 1, 1, 2, 3, 7]) (.leaf [0, 6, 0, 8, 9])) (.node (.leaf [2, 3, 2]) (.leaf [2, 3, 2, 9, 2]) (.leaf [0, 4, 5, 4]) (.leaf [0, 1, 0, 6]) (.leaf [0, 1, 0, 7, 0, 6]) (.leaf [0, 1, 0, 6, 0]) (.leaf [0, 1, 0, 2, 3, 7]) (.leaf [0, 1, 0, 6, 0, 9])) (.node (.leaf [2, 3, 3, 9]) (.leaf [2, 3, 4, 5, 11]) (.leaf [0, 1, 4, 5, 5]) (.leaf [0, 1, 1, 6, 7]) (.leaf [0, 1, 4, 5, 10, 6]) (.leaf [0, 1, 2, 3, 8]) (.leaf [0, 1, 2, 3, 6, 7]) (.leaf [0, 1, 2, 3, 8, 9])) (.node (.leaf [2, 3, 2, 9]) (.leaf [2, 3, 2, 9, 2, 3]) (.leaf [0, 1, 4, 5, 4]) (.leaf [0, 1, 0, 6, 7]) (.leaf [0, 1, 0, 7, 0, 1, 6]) (.leaf [0, 1, 0, 6, 0, 1]) (.leaf [0, 1, 0, 6, 2, 3, 7]) (.leaf [0, 1, 0, 6, 0, 1, 9])) (.node (.leaf [2, 4, 5, 5]) (.leaf [0, 1, 1]) (.leaf [0, 7, 0, 10]) (.leaf [0, 4, 5, 5, 6]) (.leaf [0, 2, 3, 3]) (.leaf [0, 1, 1, 2, 7]) (.leaf [0, 2, 3, 3, 9]) (.leaf [0, 1, 1, 2, 7, 8]))) (.node (.node (.leaf [0, 1, 1, 0, 7]) (.leaf [0, 1, 1, 0, 2, 4, 5, 4]) (.leaf [0, 1, 0, 2, 3, 3, 2]) (.leaf [0, 1, 0, 2, 3, 3, 2, 7, 0]) (.leaf [0, 4, 5, 4, 6, 0, 6, 0]) (.leaf [0, 2, 3, 2, 4, 5, 5, 4]) (.leaf [0, 1, 2, 4, 5, 7, 0]) (.leaf [0, 2, 3, 4, 5, 9, 2])) (.node (.leaf [0, 1, 1, 0, 7, 4]) (.leaf [0, 1, 1, 0, 2, 3, 7, 4]) (.leaf [0, 1, 1, 0, 6, 0, 7]) (.leaf [0, 1, 1, 0, 4, 6, 10, 1, 4]) (.leaf [0, 1, 1, 0, 2, 7, 4, 8, 1]) (.leaf [0, 1, 2, 3, 3, 2, 9, 2]) (.leaf [0, 2, 7, 0, 7, 8, 0, 6]) (.leaf [0, 1, 2, 3, 3, 2, 9, 2, 9])) (.node (.leaf [0, 1, 1, 0, 4, 5, 4]) (.leaf [0, 1, 1, 0, 2, 3, 4, 5, 4]) (.leaf [0, 1, 0, 2, 3, 3, 2, 7]) (.leaf [0, 1, 2, 3, 3, 2, 9, 4, 10]) (.leaf [0, 1, 2, 3, 4, 5, 4, 8, 2]) (.leaf [0, 1, 2, 3, 2, 4, 5, 5, 4]) (.leaf [0, 1, 2, 4, 5, 7, 8, 0]) (.leaf [0, 1, 2, 3, 4, 5, 9, 2])) (.node (.leaf [0, 1, 1, 0, 6, 2]) (.leaf [0, 1, 1, 0, 2, 7, 9, 4]) (.leaf [0, 2, 3, 3, 2, 9, 4]) (.leaf [0, 1, 1, 0, 6, 0, 6]) (.leaf [0, 2, 7, 0, 10, 9, 2]) (.leaf [0, 1, 1, 0, 2, 7, 8, 2]) (.leaf [0, 1, 1, 0, 2, 3, 7, 0, 7]) (.leaf [0, 2, 7, 0, 7, 8, 2, 8])) (.node (.leaf [0, 1, 1, 0, 2, 3, 2]) (.leaf [0, 1, 1, 0, 2, 3, 2, 9, 2]) (.leaf [0, 2, 3, 3, 2, 4, 5, 4]) (.leaf [0, 1, 2, 3, 6, 0]) (.leaf [0, 2, 7, 0, 10, 9, 2, 5]) (.leaf [0, 1, 0, 4, 5, 5, 4, 6, 0]) (.leaf [0, 1, 2, 3, 4, 5, 7, 0]) (.leaf [0, 1, 2, 4, 5, 7, 8, 2])) (.node (.leaf [0, 1, 1, 0, 6, 2, 9]) (.leaf [0, 1, 1, 0, 2, 3, 4, 5, 11]) (.leaf [0, 1, 2, 3, 3, 2, 9, 4]) (.leaf [0, 1, 1, 0, 6, 0, 6, 7]) (.leaf [0, 1, 2, 3, 4, 8, 11, 2]) (.leaf [0, 1, 1, 0, 2, 7, 8, 1, 2]) (.leaf [0, 1, 2, 3, 4, 5, 10, 4, 6]) (.leaf [0, 1, 2, 3, 4, 5, 11, 4, 8])) (.node (.leaf [0, 1, 1, 0, 2, 3, 2, 9]) (.leaf [0, 1, 1, 0, 2, 3, 7, 4, 11]) (.leaf [0, 1, 2, 3, 3, 2, 4, 5, 4]) (.leaf [0, 1, 2, 3, 6, 0, 7]) (.leaf [0, 1, 2, 3, 4, 5, 8, 11, 2]) (.leaf [0, 1, 2, 3, 3, 2, 9, 2, 8]) (.leaf [0, 1, 2, 3, 4, 5, 7, 8, 0]) (.leaf [0, 1, 2, 3, 4, 5, 9, 6, 2])) (.node (.leaf [0, 1, 1, 0, 2, 7, 4]) (.leaf [0, 1, 1, 0, 6, 0]) (.leaf [0, 1, 1, 0, 4, 6, 10, 4]) (.leaf [0, 1, 1, 0, 2, 7, 4, 8]) (.leaf [0, 2, 3, 3, 2, 9, 2]) (.leaf [0, 1, 1, 0, 2, 7, 0, 7]) (.leaf [0, 2, 3, 3, 2, 9, 2, 9]) (.leaf [0, 7, 0, 10, 6, 0, 8, 2]))) (.node (.node (.leaf [2, 3, 3, 2, 9]) (.leaf [2, 3, 3, 4, 5, 4]) (.leaf [0, 1, 0, 4, 5, 5, 4]) (.leaf [0, 1, 0, 4, 5, 4, 7]) (.leaf [0, 1, 1, 4, 5, 4, 6]) (.leaf [0, 1, 1, 2, 3, 2]) (.leaf [0, 1, 0, 2, 3, 3, 7]) (.leaf [0, 1, 1, 2, 3, 2, 9])) (.node (.leaf [2, 3, 3, 2, 9, 4]) (.leaf [2, 3, 2, 4, 5, 5]) (.leaf [0, 1, 1, 0, 7, 0, 7]) (.leaf [0, 1, 0, 4, 5, 4, 10]) (.leaf [0, 1, 0, 4, 5, 5, 6]) (.leaf [0, 1, 0, 2, 3, 3]) (.leaf [0, 1, 2, 3, 6, 3, 7]) (.leaf [0, 1, 0, 2, 3, 3, 9])) (.node (.leaf [2, 3, 3, 2, 4, 5, 4]) (.leaf [2, 3, 2, 4, 5, 4]) (.leaf [0, 1, 4, 5, 7, 0]) (.leaf [0, 1, 0, 4, 10]) (.leaf [0, 1, 0, 4, 5, 4, 6]) (.leaf [0, 1, 0, 2, 3, 2]) (.leaf [0, 1, 0, 2, 3, 2, 8, 7]) (.leaf [0, 1, 0, 2, 3, 2, 9])) (.node (.leaf [2, 3, 3, 2, 9, 2]) (.leaf [2, 3, 4, 5, 9, 5]) (.leaf [0, 1, 1, 4, 10]) (.leaf [0, 1, 1, 0, 7, 0, 6]) (.leaf [0, 1, 4, 5, 6, 7, 5]) (.leaf [0, 1, 2, 3, 6, 3]) (.leaf [0, 1, 1, 2, 3, 2, 7]) (.leaf [0, 1, 2, 3, 6, 3, 9])) (.node (.leaf [2, 3, 2, 4, 5, 5, 4]) (.leaf [2, 3, 2, 4, 5, 4, 9]) (.leaf [0, 1, 1, 4, 5, 4]) (.leaf [0, 1, 0, 4, 5, 5, 4, 6]) (.leaf [0, 1, 0, 4, 5, 4, 6, 7]) (.leaf [0, 1, 0, 2, 3, 2, 6]) (.leaf [0, 1, 0, 2, 3, 2, 7]) (.leaf [0, 1, 0, 2, 3, 2, 6, 9])) (.node (.leaf [2, 3, 3, 2, 9, 2, 9]) (.leaf [2, 3, 2, 4, 5, 4, 11]) (.leaf [0, 1, 0, 4, 5, 5]) (.leaf [0, 1, 1, 0, 7, 0, 6, 7]) (.leaf [0, 1, 0, 4, 5, 4, 10, 6]) (.leaf [0, 1, 0, 2, 3, 2, 8]) (.leaf [0, 1, 0, 2, 3, 2, 6, 7]) (.leaf [0, 1, 0, 2, 3, 2, 8, 9])) (.node (.leaf [2, 3, 4, 5, 9, 2]) (.leaf [2, 3, 2, 4, 11]) (.leaf [0, 1, 0, 4, 5, 4]) (.leaf [0, 1, 4, 5, 7, 0, 6]) (.leaf [0, 1, 0, 4, 10, 6]) (.leaf [0, 1, 0, 2, 8]) (.leaf [0, 1, 0, 2, 8, 7]) (.leaf [0, 1, 0, 2, 8, 9])) (.node (.leaf [2, 3, 3, 4, 11]) (.leaf [0, 1, 1, 0, 7, 0]) (.leaf [0, 1, 4, 5, 7, 5]) (.leaf [0, 1, 1, 4, 10, 6]) (.leaf [0, 1, 1, 2, 8]) (.leaf [0, 1, 1, 2, 8, 7]) (.leaf [0, 1, 1, 2, 8, 9]) (.leaf [0, 1, 1, 2, 7, 9]))) (.node (.node (.leaf [0, 1, 1, 0, 6, 7]) (.leaf [0, 1, 1, 0, 2, 7, 4, 9, 5]) (.leaf [0, 1, 0, 2, 3, 3, 2, 9]) (.leaf [0, 1, 1, 0, 4, 6, 10, 1, 0]) (.leaf [0, 1, 1, 0, 2, 7, 4, 8, 7, 5]) (.leaf [0, 1, 1, 0, 2, 3, 2, 7, 0]) (.leaf [0, 1, 1, 0, 4, 5, 6, 2, 10]) (.leaf [0, 1, 1, 0, 2, 3, 9, 6, 0])) (.node (.leaf [0, 1, 1, 0, 6, 7, 4]) (.leaf [0, 1, 1, 0, 2, 3, 2, 7, 4]) (.leaf [0, 1, 1, 0, 6, 0, 7, 8]) (.leaf [0, 1, 1, 0, 4, 5, 6, 10, 4]) (.leaf [0, 1, 1, 0, 2, 3, 7, 4, 8]) (.leaf [0, 1, 0, 2, 3, 3, 2, 9, 2]) (.leaf [0, 2, 7, 0, 10, 9, 4, 11]) (.leaf [0, 1, 0, 2, 3, 3, 2, 9, 2, 9])) (.node (.leaf [0, 1, 1, 0, 4, 5, 4, 6]) (.leaf [0, 1, 1, 0, 2, 3, 2, 4, 5, 4]) (.leaf [0, 1, 1, 0, 4, 5, 6, 10]) (.leaf [0, 1, 0, 2, 3, 3, 2, 4, 10]) (.leaf [0, 1, 2, 3, 4, 5, 4, 6, 0]) (.leaf [0, 1, 0, 2, 3, 2, 4, 5, 5, 4]) (.leaf [0, 1, 2, 3, 6, 0, 9, 2]) (.leaf [0, 1, 0, 2, 3, 4, 5, 9, 2])) (.node (.leaf [0, 1, 1, 0, 6, 2, 7]) (.leaf [0, 1, 1, 0, 2, 7, 9, 2, 6]) (.leaf [0, 1, 1, 0, 4, 6, 0, 10]) (.leaf [0, 1, 1, 0, 6, 0, 9, 6]) (.leaf [0, 2, 7, 0, 10, 9, 2, 9]) (.leaf [0, 1, 1, 0, 2, 7, 8, 0, 10]) (.leaf [0, 1, 1, 0, 2, 3, 2, 7, 0, 7]) (.leaf [0, 2, 9, 2, 11, 7, 4, 10])) (.node (.leaf [0, 1, 1, 0, 2, 3, 2, 7]) (.leaf [0, 1, 1, 0, 2, 3, 7, 9, 2]) (.leaf [0, 1, 1, 0, 4, 5, 4, 6, 0]) (.leaf [0, 1, 1, 0, 2, 3, 7, 8]) (.leaf [0, 1, 2, 3, 4, 5, 6, 0, 9]) (.leaf [0, 1, 1, 0, 2, 7, 8, 1, 0]) (.leaf [0, 1, 2, 3, 2, 4, 5, 7, 0]) (.leaf [0, 1, 2, 3, 8, 2, 7, 0])) (.node (.leaf [0, 1, 1, 0, 6, 2, 7, 9]) (.leaf [0, 1, 1, 0, 2, 3, 9, 4, 6]) (.leaf [0, 1, 0, 2, 3, 3, 2, 9, 4]) (.leaf [0, 1, 1, 0, 6, 0, 6, 9]) (.leaf [0, 1, 2, 3, 6, 0, 9, 4]) (.leaf [0, 1, 1, 0, 2, 3, 7, 8, 2]) (.leaf [0, 1, 2, 3, 4, 5, 7, 0, 11]) (.leaf [0, 1, 2, 3, 4, 5, 9, 2, 10])) (.node (.leaf [0, 1, 1, 0, 2, 3, 9, 6]) (.leaf [0, 1, 1, 0, 2, 3, 2, 4, 11]) (.leaf [0, 1, 0, 2, 3, 3, 2, 4, 5, 4]) (.leaf [0, 1, 2, 3, 6, 0, 9]) (.leaf [0, 4, 5, 6, 0, 6, 0, 9]) (.leaf [0, 1, 0, 2, 4, 5, 5, 4, 8]) (.leaf [0, 2, 3, 7, 0, 7, 0, 11]) (.leaf [0, 1, 2, 9, 2, 9, 2, 10])) (.node (.leaf [0, 1, 1, 0, 2, 7, 4, 9]) (.leaf [0, 1, 1, 0, 6, 0, 9]) (.leaf [0, 1, 1, 0, 4, 6, 10, 0, 8]) (.leaf [0, 1, 1, 0, 2, 7, 4, 8, 7]) (.leaf [0, 1, 1, 0, 2, 7, 0, 8]) (.leaf [0, 1, 1, 0, 2, 7, 0, 8, 7]) (.leaf [0, 1, 1, 0, 2, 7, 0, 8, 9]) (.leaf [0, 6, 0, 6, 9, 2, 11, 4]))))
def words1080_1 : Tree8 (List (Fin 12)) := (.node (.node (.node (.leaf [0, 1, 2, 7, 8]) (.leaf [0, 2, 4, 5]) (.leaf [0, 1, 2, 4, 5]) (.leaf [0, 4, 5, 6, 0]) (.leaf [0, 1, 4, 5, 6, 2]) (.leaf [0, 1, 2, 7, 0]) (.leaf [0, 1, 2, 4, 10]) (.leaf [0, 1, 2, 7, 8, 0])) (.node (.leaf [0, 1, 2, 7, 9]) (.leaf [0, 2, 3, 4]) (.leaf [0, 1, 2, 3, 4]) (.leaf [0, 1, 4, 6, 0]) (.leaf [0, 1, 2, 4, 8]) (.leaf [0, 2, 3, 7, 0]) (.leaf [0, 1, 2, 3, 7, 4]) (.leaf [0, 1, 4, 6, 10, 0])) (.node (.leaf [0, 1, 6, 0, 7, 8]) (.leaf [0, 2, 3, 4, 5]) (.leaf [0, 1, 2, 3, 4, 5]) (.leaf [0, 1, 4, 5, 6, 0]) (.leaf [0, 1, 2, 4, 5, 8]) (.leaf [0, 1, 2, 3, 7, 0]) (.leaf [0, 1, 2, 3, 4, 10]) (.leaf [0, 1, 2, 3, 7, 8, 0])) (.node (.leaf [0, 1, 4, 6, 10]) (.leaf [0, 2, 9, 2]) (.leaf [0, 1, 2, 9, 2]) (.leaf [0, 2, 7, 8, 2]) (.leaf [0, 1, 2, 7, 9, 2]) (.leaf [0, 2, 7, 0, 8]) (.leaf [0, 1, 2, 7, 9, 4]) (.leaf [0, 6, 0, 7, 8, 0])) (.node (.leaf [0, 1, 2, 3, 7, 8]) (.leaf [0, 2, 3, 9, 2]) (.leaf [0, 1, 2, 3, 9, 2]) (.leaf [0, 1, 2, 7, 8, 2]) (.leaf [0, 1, 2, 3, 9, 6, 2]) (.leaf [0, 1, 2, 7, 0, 8]) (.leaf [0, 1, 2, 8, 9, 2]) (.leaf [0, 1, 6, 0, 9, 6, 2])) (.node (.leaf [0, 1, 2, 3, 7, 9]) (.leaf [0, 2, 3, 9, 4]) (.leaf [0, 1, 2, 3, 9, 4]) (.leaf [0, 1, 4, 6, 0, 10]) (.leaf [0, 1, 2, 8, 9, 4]) (.leaf [0, 1, 4, 6, 10, 4]) (.leaf [0, 1, 2, 3, 7, 9, 4]) (.leaf [0, 1, 6, 0, 7, 8, 0])) (.node (.leaf [0, 6, 0, 7, 9]) (.leaf [0, 2, 3, 4, 11]) (.leaf [0, 1, 2, 3, 4, 11]) (.leaf [0, 1, 4, 10, 6, 0]) (.leaf [0, 1, 2, 3, 9, 2, 8]) (.leaf [0, 1, 2, 8, 7, 0]) (.leaf [0, 1, 2, 3, 7, 4, 11]) (.leaf [0, 1, 2, 7, 0, 9])) (.node (.leaf [0, 2, 4]) (.leaf [0, 1, 2, 4]) (.leaf [0, 4, 6, 0]) (.leaf [0, 1, 4, 6, 2]) (.leaf [0, 2, 7, 0]) (.leaf [0, 1, 2, 7, 4]) (.leaf [0, 2, 7, 0, 9]) (.leaf [0, 1, 2, 7, 4, 9]))) (.node (.node (.leaf [0, 1, 2, 4, 5, 8, 10, 4]) (.leaf [0, 1, 1, 2, 4, 5]) (.leaf [0, 1, 0, 2, 4, 5]) (.leaf [0, 4, 5, 6, 0, 6]) (.leaf [0, 1, 0, 4, 5, 6, 2]) (.leaf [0, 1, 2, 4, 5, 7]) (.leaf [0, 1, 0, 2, 7, 4, 5]) (.leaf [0, 1, 2, 7, 8, 0, 6])) (.node (.leaf [0, 1, 2, 3, 4, 8, 2, 11]) (.leaf [0, 1, 1, 2, 3, 4]) (.leaf [0, 1, 0, 2, 3, 4]) (.leaf [0, 1, 2, 3, 4, 6]) (.leaf [0, 1, 0, 4, 6, 2, 3]) (.leaf [0, 2, 3, 7, 0, 7]) (.leaf [0, 1, 0, 2, 3, 7, 4]) (.leaf [0, 1, 2, 3, 6, 7, 4])) (.node (.leaf [0, 1, 2, 3, 4, 11, 8, 2]) (.leaf [0, 1, 1, 2, 3, 4, 5]) (.leaf [0, 1, 0, 2, 3, 4, 5]) (.leaf [0, 1, 2, 3, 4, 5, 6]) (.leaf [0, 1, 0, 4, 5, 6, 2, 3]) (.leaf [0, 1, 2, 3, 4, 5, 7]) (.leaf [0, 1, 0, 2, 3, 7, 4, 5]) (.leaf [0, 1, 2, 3, 4, 10, 6])) (.node (.leaf [0, 1, 2, 3, 4, 6, 0, 10]) (.leaf [0, 1, 1, 2, 9, 2]) (.leaf [0, 1, 0, 2, 9, 2]) (.leaf [0, 6, 0, 6, 9, 4]) (.leaf [0, 1, 0, 2, 7, 9, 2]) (.leaf [0, 6, 0, 6, 9, 2]) (.leaf [0, 1, 0, 2, 7, 9, 4]) (.leaf [0, 2, 7, 0, 8, 7])) (.node (.leaf [0, 1, 2, 3, 4, 5, 8, 10, 4]) (.leaf [0, 1, 1, 2, 3, 9, 2]) (.leaf [0, 1, 0, 2, 3, 9, 2]) (.leaf [0, 6, 0, 6, 9, 4, 5]) (.leaf [0, 1, 2, 7, 0, 8, 7]) (.leaf [0, 1, 2, 3, 6, 9, 2]) (.leaf [0, 1, 0, 2, 3, 9, 2, 6]) (.leaf [0, 1, 2, 3, 7, 9, 2])) (.node (.leaf [0, 1, 2, 3, 4, 10, 11, 4]) (.leaf [0, 1, 1, 2, 3, 9, 4]) (.leaf [0, 1, 0, 2, 3, 9, 4]) (.leaf [0, 1, 2, 3, 6, 9, 4]) (.leaf [0, 1, 0, 2, 3, 9, 4, 7]) (.leaf [0, 6, 0, 6, 9, 2, 3]) (.leaf [0, 1, 2, 7, 4, 8, 7]) (.leaf [0, 1, 2, 3, 9, 4, 6])) (.node (.leaf [0, 2, 7, 0, 8, 7, 0]) (.leaf [0, 1, 1, 2, 3, 4, 11]) (.leaf [0, 1, 0, 2, 3, 4, 11]) (.leaf [0, 4, 5, 6, 0, 6, 9]) (.leaf [0, 1, 2, 8, 7, 0, 7]) (.leaf [0, 2, 3, 7, 0, 7, 11]) (.leaf [0, 1, 4, 10, 6, 0, 6]) (.leaf [0, 1, 2, 3, 4, 6, 11])) (.node (.leaf [0, 1, 1, 2, 4]) (.leaf [0, 1, 0, 2, 4]) (.leaf [0, 4, 6, 0, 6]) (.leaf [0, 1, 0, 4, 6, 2]) (.leaf [0, 2, 7, 0, 7]) (.leaf [0, 1, 0, 2, 7, 4]) (.leaf [0, 2, 7, 0, 7, 9]) (.leaf [0, 1, 0, 2, 7, 4, 9]))) (.node (.node (.leaf [0, 1, 1, 4, 5, 6, 10]) (.leaf [0, 2, 3, 3, 4, 5]) (.leaf [0, 1, 2, 3, 3, 4, 5]) (.leaf [0, 4, 5, 6, 0, 8]) (.leaf [0, 1, 2, 3, 4, 5, 8]) (.leaf [0, 1, 2, 3, 3, 7, 0]) (.leaf [0, 1, 2, 3, 3, 4, 10]) (.leaf [0, 6, 0, 8, 7, 4, 5])) (.node (.leaf [0, 1, 1, 4, 6, 10, 1]) (.leaf [0, 2, 3, 2, 4]) (.leaf [0, 1, 2, 3, 2, 4]) (.leaf [0, 1, 0, 4, 6, 0]) (.leaf [0, 1, 0, 4, 6, 0, 1]) (.leaf [0, 2, 3, 2, 7, 0]) (.leaf [0, 1, 2, 3, 2, 7, 4]) (.leaf [0, 1, 0, 4, 6, 10, 0])) (.node (.leaf [0, 1, 6, 0, 7, 9]) (.leaf [0, 2, 3, 2, 4, 5]) (.leaf [0, 1, 2, 3, 2, 4, 5]) (.leaf [0, 1, 0, 4, 5, 6, 0]) (.leaf [0, 1, 0, 4, 5, 6, 0, 1]) (.leaf [0, 1, 2, 3, 2, 7, 0]) (.leaf [0, 1, 2, 3, 2, 4, 10]) (.leaf [0, 1, 2, 7, 0, 8, 9])) (.node (.leaf [0, 1, 0, 4, 6, 10]) (.leaf [0, 2, 9, 2, 9]) (.leaf [0, 1, 2, 9, 2, 9]) (.leaf [0, 2, 7, 8, 2, 8]) (.leaf [0, 1, 2, 3, 8, 9, 4]) (.leaf [0, 6, 0, 8, 7, 0]) (.leaf [0, 6, 0, 8, 7, 0, 1]) (.leaf [0, 2, 7, 0, 8, 9])) (.node (.leaf [0, 1, 6, 2, 7, 9]) (.leaf [0, 2, 3, 4, 5, 9]) (.leaf [0, 1, 2, 3, 4, 5, 9]) (.leaf [0, 1, 2, 7, 8, 2, 8]) (.leaf [0, 1, 2, 3, 4, 11, 8]) (.leaf [0, 1, 2, 3, 8, 7, 0]) (.leaf [0, 1, 2, 9, 2, 9, 10]) (.leaf [0, 1, 2, 3, 7, 0, 9])) (.node (.leaf [0, 1, 6, 2, 7, 8]) (.leaf [0, 2, 3, 2, 9, 4]) (.leaf [0, 1, 2, 3, 2, 9, 4]) (.leaf [0, 1, 0, 4, 6, 0, 10]) (.leaf [0, 1, 2, 8, 9, 4, 9]) (.leaf [0, 1, 0, 4, 6, 10, 4]) (.leaf [0, 1, 2, 7, 4, 8, 9]) (.leaf [0, 1, 4, 6, 10, 0, 8])) (.node (.leaf [0, 6, 0, 7, 8]) (.leaf [0, 2, 3, 2, 9, 4, 5]) (.leaf [0, 1, 2, 3, 2, 9, 4, 5]) (.leaf [0, 1, 4, 10, 6, 0, 8]) (.leaf [0, 1, 2, 3, 4, 5, 8, 9]) (.leaf [0, 1, 0, 2, 8, 7, 0, 10]) (.leaf [0, 1, 4, 10, 6, 2, 8]) (.leaf [0, 1, 1, 4, 6, 10, 1, 0])) (.node (.leaf [0, 2, 3, 3, 4]) (.leaf [0, 1, 2, 3, 3, 4]) (.leaf [0, 4, 6, 0, 8]) (.leaf [0, 1, 2, 3, 4, 8]) (.leaf [0, 2, 3, 3, 7, 0]) (.leaf [0, 1, 2, 3, 3, 7, 4]) (.leaf [0, 6, 0, 8, 7, 4]) (.leaf [0, 1, 2, 3, 8, 7, 4]))) (.node (.node (.leaf [0, 1, 2, 3, 4, 5, 6, 9, 2]) (.leaf [0, 1, 1, 2, 4, 5, 8]) (.leaf [0, 1, 0, 2, 3, 3, 4, 5]) (.leaf [0, 1, 2, 3, 4, 5, 6, 3]) (.leaf [0, 6, 0, 8, 7, 4, 5, 7]) (.leaf [0, 1, 1, 2, 8, 7, 4, 5]) (.leaf [0, 1, 1, 2, 4, 5, 8, 7]) (.leaf [0, 1, 2, 3, 4, 5, 8, 7])) (.node (.leaf [0, 1, 2, 3, 4, 5, 9, 10, 4]) (.leaf [0, 1, 1, 2, 3, 2, 4]) (.leaf [0, 1, 0, 2, 3, 2, 4]) (.leaf [0, 1, 0, 2, 3, 2, 4, 6]) (.leaf [0, 1, 0, 2, 4, 8]) (.leaf [0, 2, 3, 2, 7, 0, 7]) (.leaf [0, 1, 0, 2, 3, 2, 7, 4]) (.leaf [0, 1, 0, 4, 6, 10, 0, 7])) (.node (.leaf [0, 1, 2, 3, 9, 4, 6, 0]) (.leaf [0, 1, 1, 2, 3, 2, 4, 5]) (.leaf [0, 1, 0, 2, 3, 2, 4, 5]) (.leaf [0, 6, 0, 6, 9, 4, 5, 9]) (.leaf [0, 1, 0, 2, 4, 5, 8]) (.leaf [0, 1, 2, 3, 2, 4, 5, 7]) (.leaf [0, 1, 0, 2, 3, 2, 7, 4, 5]) (.leaf [0, 1, 2, 3, 6, 9, 2, 9])) (.node (.leaf [0, 1, 2, 3, 4, 8, 2, 10]) (.leaf [0, 1, 1, 2, 8, 9, 4]) (.leaf [0, 1, 0, 2, 9, 2, 9]) (.leaf [0, 6, 0, 6, 9, 4, 9]) (.leaf [0, 1, 0, 2, 7, 9, 2, 9]) (.leaf [0, 2, 7, 0, 7, 8]) (.leaf [0, 1, 2, 9, 2, 9, 6]) (.leaf [0, 6, 0, 6, 9, 2, 9])) (.node (.leaf [0, 1, 2, 3, 7, 4, 8, 2]) (.leaf [0, 1, 1, 2, 3, 4, 5, 9]) (.leaf [0, 1, 0, 2, 3, 4, 5, 9]) (.leaf [0, 1, 2, 3, 4, 5, 6, 9]) (.leaf [0, 1, 2, 3, 8, 7, 0, 7]) (.leaf [0, 1, 2, 4, 5, 7, 8]) (.leaf [0, 1, 2, 3, 4, 5, 9, 6]) (.leaf [0, 1, 2, 3, 4, 5, 7, 9])) (.node (.leaf [0, 1, 2, 3, 4, 5, 7, 9, 2]) (.leaf [0, 1, 1, 2, 3, 2, 9, 4]) (.leaf [0, 1, 0, 2, 3, 2, 9, 4]) (.leaf [0, 1, 2, 3, 6, 9, 4, 9]) (.leaf [0, 1, 0, 2, 8, 9, 4]) (.leaf [0, 2, 3, 7, 0, 7, 8]) (.leaf [0, 1, 2, 9, 2, 9, 6, 3]) (.leaf [0, 1, 0, 4, 6, 10, 4, 7])) (.node (.leaf [0, 2, 7, 0, 7, 8, 0, 8]) (.leaf [0, 1, 1, 2, 3, 4, 11, 8]) (.leaf [0, 1, 0, 2, 3, 2, 9, 4, 5]) (.leaf [0, 1, 2, 3, 4, 5, 6, 3, 9]) (.leaf [0, 1, 0, 2, 3, 9, 2, 8]) (.leaf [0, 1, 2, 3, 4, 5, 7, 8]) (.leaf [0, 1, 2, 3, 4, 5, 7, 8, 1]) (.leaf [0, 1, 0, 4, 6, 0, 1, 10, 1])) (.node (.leaf [0, 1, 1, 2, 4, 8]) (.leaf [0, 1, 0, 2, 3, 3, 4]) (.leaf [0, 1, 2, 3, 4, 6, 3]) (.leaf [0, 1, 0, 2, 3, 2, 4, 8]) (.leaf [0, 1, 1, 2, 8, 7, 4]) (.leaf [0, 1, 0, 2, 3, 3, 7, 4]) (.leaf [0, 6, 0, 8, 7, 4, 7]) (.leaf [0, 1, 2, 3, 8, 7, 4, 7]))) (.node (.node (.leaf [0, 1, 0, 2, 7, 8]) (.leaf [0, 2, 4, 5, 4]) (.leaf [0, 1, 2, 4, 5, 4]) (.leaf [0, 4, 5, 4, 6, 0]) (.leaf [0, 1, 4, 5, 4, 6, 2]) (.leaf [0, 1, 0, 2, 7, 0]) (.leaf [0, 1, 0, 2, 7, 0, 1]) (.leaf [0, 1, 0, 2, 7, 8, 0])) (.node (.leaf [0, 1, 1, 2, 7, 8, 1]) (.leaf [0, 2, 3, 4, 5, 5]) (.leaf [0, 1, 2, 3, 4, 5, 5]) (.leaf [0, 1, 4, 5, 5, 6, 0]) (.leaf [0, 1, 2, 4, 5, 5, 8]) (.leaf [0, 2, 3, 7, 0, 10]) (.leaf [0, 1, 2, 3, 4, 5, 10]) (.leaf [0, 7, 0, 10, 6, 2, 3])) (.node (.leaf [0, 1, 2, 3, 9, 6]) (.leaf [0, 2, 3, 4, 5, 4]) (.leaf [0, 1, 2, 3, 4, 5, 4]) (.leaf [0, 1, 4, 5, 4, 6, 0]) (.leaf [0, 1, 2, 4, 5, 4, 8]) (.leaf [0, 1, 0, 2, 3, 7, 0]) (.leaf [0, 1, 0, 2, 3, 7, 0, 1]) (.leaf [0, 1, 2, 7, 0, 9, 10])) (.node (.leaf [0, 1, 1, 2, 3, 7, 8]) (.leaf [0, 2, 9, 2, 11]) (.leaf [0, 1, 2, 9, 2, 11]) (.leaf [0, 7, 0, 10, 6, 0]) (.leaf [0, 7, 0, 10, 6, 0, 1]) (.leaf [0, 2, 7, 0, 8, 10]) (.leaf [0, 1, 2, 3, 8, 9, 2]) (.leaf [0, 2, 7, 0, 9, 10])) (.node (.leaf [0, 1, 6, 2, 9, 6]) (.leaf [0, 2, 3, 2, 9, 2]) (.leaf [0, 1, 2, 3, 2, 9, 2]) (.leaf [0, 1, 0, 2, 7, 8, 2]) (.leaf [0, 1, 2, 7, 4, 9, 10]) (.leaf [0, 1, 0, 2, 7, 0, 8]) (.leaf [0, 1, 2, 8, 9, 2, 11]) (.leaf [0, 1, 2, 7, 8, 0, 10])) (.node (.leaf [0, 1, 0, 2, 3, 2, 7, 9]) (.leaf [0, 2, 3, 4, 5, 11]) (.leaf [0, 1, 2, 3, 4, 5, 11]) (.leaf [0, 1, 4, 5, 10, 6, 0]) (.leaf [0, 1, 2, 9, 2, 11, 8]) (.leaf [0, 1, 2, 3, 6, 7, 0]) (.leaf [0, 1, 2, 3, 4, 10, 11]) (.leaf [0, 1, 2, 3, 9, 6, 0])) (.node (.leaf [0, 1, 2, 3, 7, 8, 1]) (.leaf [0, 2, 3, 2, 9, 2, 3]) (.leaf [0, 1, 2, 3, 2, 9, 2, 3]) (.leaf [0, 1, 0, 2, 7, 8, 2, 3]) (.leaf [0, 1, 2, 8, 7, 4, 10]) (.leaf [0, 1, 2, 8, 7, 0, 10]) (.leaf [0, 1, 2, 3, 4, 5, 10, 11]) (.leaf [0, 1, 1, 2, 7, 8, 1, 0])) (.node (.leaf [0, 2, 4, 5, 5]) (.leaf [0, 1, 2, 4, 5, 5]) (.leaf [0, 4, 5, 5, 6, 0]) (.leaf [0, 1, 4, 5, 5, 6, 2]) (.leaf [0, 2, 7, 0, 10]) (.leaf [0, 1, 2, 4, 5, 10]) (.leaf [0, 7, 0, 10, 6, 2]) (.leaf [0, 1, 4, 5, 10, 6, 2]))) (.node (.node (.leaf [0, 1, 2, 4, 5, 7, 0, 8]) (.leaf [0, 1, 1, 2, 4, 5, 4]) (.leaf [0, 1, 0, 2, 4, 5, 4]) (.leaf [0, 4, 5, 4, 6, 0, 6]) (.leaf [0, 1, 0, 4, 5, 4, 6, 2]) (.leaf [0, 1, 0, 2, 4, 5, 4, 7]) (.leaf [0, 1, 0, 2, 4, 10]) (.leaf [0, 1, 0, 2, 7, 8, 0, 6])) (.node (.leaf [0, 1, 2, 3, 4, 5, 11, 8, 2]) (.leaf [0, 1, 1, 2, 3, 4, 10]) (.leaf [0, 1, 0, 2, 3, 4, 5, 5]) (.leaf [0, 1, 1, 4, 10, 6, 2, 3]) (.leaf [0, 1, 1, 2, 3, 4, 10, 6]) (.leaf [0, 1, 2, 3, 4, 5, 7, 5]) (.leaf [0, 7, 0, 10, 6, 2, 3, 6]) (.leaf [0, 1, 2, 3, 4, 5, 10, 6])) (.node (.leaf [0, 1, 2, 3, 4, 5, 6, 11, 4]) (.leaf [0, 1, 1, 2, 3, 4, 5, 4]) (.leaf [0, 1, 0, 2, 3, 4, 5, 4]) (.leaf [0, 1, 2, 3, 4, 5, 4, 6]) (.leaf [0, 1, 0, 4, 5, 4, 6, 2, 3]) (.leaf [0, 6, 0, 6, 9, 2, 3, 11]) (.leaf [0, 1, 0, 2, 3, 4, 10]) (.leaf [0, 1, 2, 3, 6, 9, 4, 11])) (.node (.leaf [0, 1, 2, 3, 4, 5, 10, 6, 0]) (.leaf [0, 1, 1, 2, 8, 9, 2]) (.leaf [0, 1, 0, 2, 9, 2, 11]) (.leaf [0, 2, 9, 2, 11, 7]) (.leaf [0, 1, 2, 9, 2, 11, 7]) (.leaf [0, 6, 0, 6, 9, 2, 11]) (.leaf [0, 1, 0, 2, 7, 9, 4, 11]) (.leaf [0, 6, 0, 6, 9, 4, 11])) (.node (.leaf [0, 1, 2, 3, 4, 10, 6, 0]) (.leaf [0, 1, 1, 2, 3, 2, 9, 2]) (.leaf [0, 1, 0, 2, 3, 2, 9, 2]) (.leaf [0, 2, 9, 2, 11, 7, 5]) (.leaf [0, 1, 2, 8, 7, 0, 7, 4]) (.leaf [0, 1, 2, 3, 6, 9, 2, 11]) (.leaf [0, 1, 0, 2, 8, 9, 2]) (.leaf [0, 1, 0, 2, 7, 8, 2, 6])) (.node (.leaf [0, 1, 2, 3, 7, 0, 9, 2]) (.leaf [0, 1, 1, 2, 3, 4, 5, 11]) (.leaf [0, 1, 0, 2, 3, 4, 5, 11]) (.leaf [0, 1, 2, 3, 4, 6, 10]) (.leaf [0, 1, 2, 3, 4, 5, 11, 7]) (.leaf [0, 1, 2, 3, 4, 5, 7, 11]) (.leaf [0, 1, 4, 5, 10, 6, 0, 6]) (.leaf [0, 1, 2, 3, 4, 5, 6, 11])) (.node (.leaf [0, 2, 7, 0, 10, 9, 2, 11]) (.leaf [0, 1, 1, 2, 3, 4, 10, 11]) (.leaf [0, 1, 0, 2, 3, 2, 9, 2, 3]) (.leaf [0, 1, 2, 3, 4, 5, 6, 10]) (.leaf [0, 1, 2, 3, 4, 5, 6, 10, 1]) (.leaf [0, 1, 2, 3, 4, 5, 7, 5, 11]) (.leaf [0, 1, 0, 2, 3, 9, 4, 10]) (.leaf [0, 1, 0, 2, 7, 0, 1, 8, 1])) (.node (.leaf [0, 1, 1, 2, 4, 10]) (.leaf [0, 1, 0, 2, 4, 5, 5]) (.leaf [0, 1, 1, 4, 10, 6, 2]) (.leaf [0, 1, 0, 4, 5, 5, 6, 2]) (.leaf [0, 1, 2, 4, 5, 7, 5]) (.leaf [0, 1, 0, 2, 4, 5, 4, 10]) (.leaf [0, 7, 0, 10, 6, 2, 6]) (.leaf [0, 1, 4, 5, 10, 6, 2, 6]))) (.node (.node (.leaf [0, 1, 1, 2, 3, 9, 6]) (.leaf [0, 2, 3, 3, 4, 5, 4]) (.leaf [0, 1, 2, 3, 3, 4, 5, 4]) (.leaf [0, 4, 5, 4, 6, 0, 8]) (.leaf [0, 1, 2, 3, 4, 5, 4, 8]) (.leaf [0, 1, 0, 2, 3, 3, 7, 0]) (.leaf [0, 1, 2, 3, 3, 4, 10, 11]) (.leaf [0, 2, 7, 0, 10, 9, 5])) (.node (.leaf [0, 1, 0, 2, 7, 9]) (.leaf [0, 2, 3, 2, 4, 5, 5]) (.leaf [0, 1, 2, 3, 2, 4, 5, 5]) (.leaf [0, 1, 0, 4, 5, 5, 6, 0]) (.leaf [0, 1, 2, 3, 3, 4, 11, 8]) (.leaf [0, 2, 3, 2, 7, 0, 10]) (.leaf [0, 1, 2, 3, 2, 4, 5, 10]) (.leaf [0, 2, 3, 7, 0, 10, 9])) (.node (.leaf [0, 1, 0, 2, 3, 2, 9, 6]) (.leaf [0, 2, 3, 2, 4, 5, 4]) (.leaf [0, 1, 2, 3, 2, 4, 5, 4]) (.leaf [0, 1, 0, 4, 5, 4, 6, 0]) (.leaf [0, 1, 0, 4, 5, 4, 6, 0, 1]) (.leaf [0, 1, 0, 2, 3, 2, 7, 0]) (.leaf [0, 1, 0, 2, 3, 2, 7, 0, 1]) (.leaf [0, 1, 2, 8, 9, 2, 9, 4])) (.node (.leaf [0, 1, 1, 2, 3, 7, 9]) (.leaf [0, 2, 3, 4, 5, 9, 5]) (.leaf [0, 1, 2, 3, 4, 5, 9, 5]) (.leaf [0, 7, 0, 10, 6, 0, 8]) (.leaf [0, 1, 2, 3, 4, 5, 11, 8]) (.leaf [0, 6, 0, 8, 7, 0, 10]) (.leaf [0, 1, 2, 3, 4, 5, 9, 10]) (.leaf [0, 6, 0, 8, 7, 4, 10])) (.node (.leaf [0, 1, 0, 2, 3, 2, 7, 8]) (.leaf [0, 2, 3, 2, 4, 5, 4, 9]) (.leaf [0, 6, 0, 8, 7, 0, 1, 10]) (.leaf [0, 1, 0, 2, 7, 8, 2, 8]) (.leaf [0, 1, 2, 3, 8, 7, 4, 10]) (.leaf [0, 1, 2, 3, 8, 7, 0, 10]) (.leaf [0, 1, 2, 3, 4, 5, 9, 5, 10]) (.leaf [0, 1, 0, 2, 7, 8, 0, 8])) (.node (.leaf [0, 1, 6, 0, 9, 6]) (.leaf [0, 2, 3, 2, 4, 5, 4, 11]) (.leaf [0, 7, 0, 10, 6, 0, 1, 8]) (.leaf [0, 1, 4, 5, 10, 6, 0, 8]) (.leaf [0, 1, 2, 3, 4, 5, 8, 9, 5]) (.leaf [0, 1, 0, 4, 6, 10, 4, 10]) (.leaf [0, 1, 4, 5, 10, 6, 2, 8]) (.leaf [0, 1, 0, 4, 6, 10, 0, 10])) (.node (.leaf [0, 6, 0, 9, 6]) (.leaf [0, 2, 3, 2, 4, 11]) (.leaf [0, 1, 2, 3, 2, 4, 11]) (.leaf [0, 1, 0, 4, 10, 6, 0]) (.leaf [0, 1, 0, 2, 8, 7, 0, 7]) (.leaf [0, 1, 0, 2, 8, 7, 0]) (.leaf [0, 1, 0, 2, 8, 7, 0, 1]) (.leaf [0, 1, 0, 2, 7, 0, 9])) (.node (.leaf [0, 2, 3, 3, 4, 11]) (.leaf [0, 1, 2, 3, 3, 4, 11]) (.leaf [0, 1, 1, 4, 10, 6, 0]) (.leaf [0, 1, 1, 4, 10, 6, 0, 1]) (.leaf [0, 1, 1, 2, 8, 7, 0]) (.leaf [0, 1, 1, 2, 8, 7, 0, 1]) (.leaf [0, 2, 7, 0, 10, 9]) (.leaf [0, 1, 2, 3, 4, 8, 11]))) (.node (.node (.leaf [0, 1, 2, 3, 4, 5, 8, 7, 0]) (.leaf [0, 1, 1, 2, 4, 5, 4, 8]) (.leaf [0, 1, 0, 2, 3, 3, 4, 5, 4]) (.leaf [0, 1, 1, 4, 10, 6, 0, 7, 5]) (.leaf [0, 6, 0, 8, 7, 4, 5, 7, 4]) (.leaf [0, 1, 0, 2, 3, 3, 7, 0, 6]) (.leaf [0, 1, 0, 2, 3, 3, 4, 10]) (.leaf [0, 1, 2, 3, 4, 5, 6, 3, 11])) (.node (.leaf [0, 1, 2, 3, 4, 6, 0, 11]) (.leaf [0, 1, 1, 2, 3, 2, 4, 10]) (.leaf [0, 1, 0, 2, 3, 2, 4, 5, 5]) (.leaf [0, 1, 0, 4, 5, 5, 6, 0, 7]) (.leaf [0, 1, 0, 2, 4, 5, 5, 8]) (.leaf [0, 1, 1, 2, 8, 7, 0, 6, 3]) (.leaf [0, 7, 0, 10, 6, 2, 3, 6, 2]) (.leaf [0, 1, 2, 3, 4, 5, 7, 5, 9])) (.node (.leaf [0, 1, 2, 3, 4, 5, 6, 0, 11]) (.leaf [0, 1, 1, 2, 3, 2, 4, 5, 4]) (.leaf [0, 1, 0, 2, 3, 2, 4, 5, 4]) (.leaf [0, 6, 0, 6, 9, 4, 5, 9, 4]) (.leaf [0, 1, 0, 2, 4, 5, 4, 8]) (.leaf [0, 6, 0, 6, 9, 2, 3, 11, 2]) (.leaf [0, 1, 0, 2, 3, 2, 4, 10]) (.leaf [0, 1, 0, 2, 3, 2, 4, 10, 6])) (.node (.leaf [0, 1, 2, 3, 4, 5, 7, 11, 4]) (.leaf [0, 1, 1, 2, 8, 9, 2, 8]) (.leaf [0, 1, 0, 2, 3, 4, 5, 9, 5]) (.leaf [0, 1, 2, 3, 4, 6, 3, 10]) (.leaf [0, 1, 2, 3, 4, 5, 9, 5, 7]) (.leaf [0, 1, 2, 4, 5, 7, 5, 8]) (.leaf [0, 1, 2, 3, 4, 5, 9, 5, 6]) (.leaf [0, 1, 2, 3, 4, 5, 6, 11, 3])) (.node (.leaf [0, 1, 2, 3, 4, 5, 8, 2, 10]) (.leaf [0, 1, 1, 2, 3, 2, 9, 2, 8]) (.leaf [0, 6, 0, 8, 7, 0, 1, 10, 0]) (.leaf [0, 1, 2, 3, 4, 5, 6, 3, 10]) (.leaf [0, 1, 0, 2, 3, 2, 4, 11, 8]) (.leaf [0, 1, 0, 2, 4, 5, 4, 7, 8]) (.leaf [0, 1, 0, 2, 9, 2, 9, 10]) (.leaf [0, 1, 0, 2, 3, 7, 0, 1, 8, 1])) (.node (.leaf [0, 1, 2, 3, 4, 5, 7, 0, 9]) (.leaf [0, 1, 1, 2, 3, 2, 9, 4, 10]) (.leaf [0, 7, 0, 10, 6, 0, 1, 8, 0]) (.leaf [0, 1, 0, 2, 3, 2, 4, 6, 10]) (.leaf [0, 1, 0, 2, 9, 2, 11, 8]) (.leaf [0, 1, 2, 3, 4, 5, 7, 5, 8]) (.leaf [0, 1, 0, 2, 3, 2, 4, 10, 11]) (.leaf [0, 1, 0, 4, 5, 6, 0, 1, 10, 1])) (.node (.leaf [0, 2, 7, 0, 7, 8, 2, 6]) (.leaf [0, 1, 1, 2, 3, 2, 4, 11]) (.leaf [0, 1, 0, 2, 3, 2, 4, 11]) (.leaf [0, 4, 5, 4, 6, 0, 6, 9]) (.leaf [0, 1, 0, 2, 8, 7, 0, 6]) (.leaf [0, 2, 3, 2, 7, 0, 7, 11]) (.leaf [0, 1, 0, 4, 10, 6, 0, 7]) (.leaf [0, 1, 0, 2, 3, 2, 4, 6, 11])) (.node (.leaf [0, 1, 1, 2, 4, 8, 10]) (.leaf [0, 1, 0, 2, 3, 3, 4, 11]) (.leaf [0, 1, 1, 4, 10, 6, 0, 7]) (.leaf [0, 1, 0, 4, 5, 5, 6, 2, 9]) (.leaf [0, 1, 1, 2, 8, 7, 0, 6]) (.leaf [0, 1, 0, 2, 3, 3, 7, 4, 11]) (.leaf [0, 1, 2, 3, 4, 6, 3, 11]) (.leaf [0, 1, 0, 2, 3, 2, 4, 8, 11]))))
def words1080_2 : Tree8 (List (Fin 12)) := (.node (.node (.node (.leaf [0, 1, 4, 10, 6, 2]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 8, 7, 4]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 7, 0, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 6, 2, 7, 9, 4]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 4, 6, 2, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 7, 4, 8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 4, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf [0, 1, 4, 10, 6, 2, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 8, 7, 4, 7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 4, 5, 6, 7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 7, 9, 2, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 1, 2, 3, 7, 9, 2]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 1, 2, 3, 9, 4, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 4, 5, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf [0, 4, 5, 6, 0, 8, 7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 8, 7, 4, 7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 8, 9, 2, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 7, 4, 8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 4, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 1, 4, 5, 6, 10, 4]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 4, 6, 0, 1, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf [0, 1, 2, 3, 4, 5, 6, 3, 7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 8, 7, 4]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 8, 7, 4, 5]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 9, 4, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 3, 7, 4, 5, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 4, 8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 4, 5, 8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf [0, 1, 0, 2, 7, 8, 0, 1]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 2, 3, 7, 0, 10, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 8, 9, 4, 11]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 7, 8, 2]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 1, 2, 3, 7, 8, 2]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 4, 5, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 0, 1, 8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf [0, 1, 0, 4, 10, 6, 2]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 4, 5, 6, 7, 5]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 8, 9, 2, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 9, 2, 11]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 4, 6, 2, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 4, 5, 9, 5]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 4, 6, 2, 3, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf [0, 1, 2, 3, 4, 5, 8, 11]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 4, 5, 10, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 4, 5, 8, 11, 3]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 4, 5, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 3, 7, 0, 1, 8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 4, 5, 6, 0, 1, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 0, 1, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf [0, 4, 5, 4, 6, 0, 8, 7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 2, 3, 2, 7, 0, 10, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 8, 9, 2, 8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 3, 7, 4, 5, 9, 5]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 3, 2, 4, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 4, 5, 4, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 4, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])))

def word1080 (k : Fin 1080) : List (Fin 12) :=
  if k.1 < 512 then words1080_0.get k.1
  else if k.1 < 1024 then words1080_1.get (k.1 - 512)
  else words1080_2.get (k.1 - 1024)

def applyWord1080 : List (Fin 12) → Fin 1080 → Fin 1080
  | [], k => k
  | r :: rs, k => applyWord1080 rs (genPerm1080 r k)

def checkWords1080 : Bool :=
  allRangePow2 11 0 1080 fun k =>
    if hk : k < 1080 then
      (applyWord1080 (word1080 ⟨k, hk⟩) 0).1 == k
    else true

lemma checkWords1080_true : checkWords1080 = true := by rfl

lemma actC3_word_dot (w : List (Fin 12)) (x : Fin 63 → ℝ) (k : Fin 1080) :
    ∑ a : Fin 63, actC3 (wordToC3 w) x a * stabVerts k a =
      ∑ a : Fin 63, x a * stabVerts (applyWord1080 w k) a := by
  induction w generalizing x k with
  | nil => simp [wordToC3, actC3_one, applyWord1080]
  | cons r rs ih =>
    simp only [wordToC3, actC3_mul, applyWord1080]
    rw [actC3_gen_dot r (actC3 (wordToC3 rs) x) k]
    exact ih x (genPerm1080 r k)

lemma actC3_word1080_dot (x : Fin 63 → ℝ) (k : Fin 1080) :
    ∑ a : Fin 63, actC3 (wordToC3 (word1080 k)) x a * stabVerts 0 a =
      ∑ a : Fin 63, x a * stabVerts k a := by
  rw [actC3_word_dot]
  have h1 := allRangePow2_spec 11 0 1080 _ checkWords1080_true k.1 (Nat.zero_le _) k.2 (by omega)
  simp only [k.2, ↓reduceDIte, beq_iff_eq] at h1
  have h2 : applyWord1080 (word1080 k) 0 = k := Fin.ext h1
  rw [h2]

end Stab3Purity
