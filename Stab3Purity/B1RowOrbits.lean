module

public import Stab3Purity.B1RowChecksB
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity.B1

lemma checkRowBFS_at (a : Fin K) (j : Fin N) :
    (if rowIsZero a.1 j.1 then
       decide (rowId a.1 j.1 < nZComp) && (zcompOrbNat (rowId a.1 j.1) == a.1) &&
       if rowDepth a.1 j.1 == 0 then j.1 == zcompRootUNat (rowId a.1 j.1)
       else decide (rowParent a.1 j.1 < N) && rowIsZero a.1 (rowParent a.1 j.1) && (rowId a.1 (rowParent a.1 j.1) == rowId a.1 j.1) &&
            (rowDepth a.1 (rowParent a.1 j.1) + 1 == rowDepth a.1 j.1) &&
            decide (rowSGen a.1 j.1 < stabGenNum a.1) && ((applyWordNode (stabGenWord a.1 (rowSGen a.1 j.1)) (rowParent a.1 j.1) false).1 == j.1)
     else
       decide (rowId a.1 j.1 < M_raw) && (rawOrbNat (rowId a.1 j.1) == a.1) &&
       if rowDepth a.1 j.1 == 0 then (j.1 == rawRootUNat (rowId a.1 j.1)) && (rowSgn a.1 j.1 == false)
       else decide (rowParent a.1 j.1 < N) && (!rowIsZero a.1 (rowParent a.1 j.1)) && (rowId a.1 (rowParent a.1 j.1) == rowId a.1 j.1) &&
            (rowDepth a.1 (rowParent a.1 j.1) + 1 == rowDepth a.1 j.1) &&
            decide (rowSGen a.1 j.1 < stabGenNum a.1) &&
            match applyWordNode (stabGenWord a.1 (rowSGen a.1 j.1)) (rowParent a.1 j.1) false with
            | (j', su) => (j' == j.1) && (xor (rowSgn a.1 (rowParent a.1 j.1)) (xor (stabGenRepSgn a.1 (rowSGen a.1 j.1)) su) == rowSgn a.1 j.1)) = true := by
  have hj := j.2; dsimp [N] at hj
  have hc : checkRowBFSRange a.1 (512 * (j.1 / 512)) (min N (512 * (j.1 / 512 + 1))) = true := by
    fin_cases a
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_0_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_0_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_0_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_0_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_0_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_1_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_1_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_1_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_1_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_1_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_2_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_2_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_2_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_2_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_2_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_3_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_3_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_3_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_3_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_3_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_4_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_4_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_4_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_4_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_4_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_5_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_5_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_5_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_5_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_5_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_6_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_6_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_6_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_6_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_6_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_7_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_7_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_7_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_7_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_7_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_8_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_8_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_8_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_8_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_8_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_9_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_9_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_9_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_9_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_9_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_10_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_10_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_10_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_10_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_10_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_11_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_11_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_11_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_11_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_11_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_12_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_12_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_12_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_12_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_12_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_13_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_13_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_13_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_13_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_13_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_14_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_14_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_14_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_14_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_14_4
    · dsimp only [Fin.val_mk]
      by_cases h0 : j.1 < 512
      · have hd : j.1 / 512 = 0 := by omega
        rw [hd]; exact checkRowBFS_15_0
      by_cases h1 : j.1 < 1024
      · have hd : j.1 / 512 = 1 := by omega
        rw [hd]; exact checkRowBFS_15_1
      by_cases h2 : j.1 < 1536
      · have hd : j.1 / 512 = 2 := by omega
        rw [hd]; exact checkRowBFS_15_2
      by_cases h3 : j.1 < 2048
      · have hd : j.1 / 512 = 3 := by omega
        rw [hd]; exact checkRowBFS_15_3
      have hd : j.1 / 512 = 4 := by omega
      rw [hd]; exact checkRowBFS_15_4
  have h1 := allRangePow2_spec 9 (512 * (j.1 / 512)) (min N (512 * (j.1 / 512 + 1))) _ hc j.1 (by omega) (by dsimp [N]; omega) (by omega)
  unfold checkRowBFSPred at h1; simp only [forceNatCE_eq] at h1; exact h1

lemma rowBFS_nz_reach (a : Fin K) : ∀ (d : ℕ) (j : Fin N),
    rowIsZero a.1 j.1 = false → rowDepth a.1 j.1 = d →
    ∃ (hk : rowId a.1 j.1 < M_raw) (g : G),
      rawOrb ⟨rowId a.1 j.1, hk⟩ = a ∧
      act.perm g (orbRep a) = orbRep a ∧
      act.perm g (rawU ⟨rowId a.1 j.1, hk⟩) = j ∧
      xor (act.sgn g (orbRep a)) (act.sgn g (rawU ⟨rowId a.1 j.1, hk⟩)) = rowSgn a.1 j.1 := by
  intro d
  induction d with
  | zero =>
    intro j hiz hd
    have hc := checkRowBFS_at a j
    simp only [hiz, hd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
               Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨hk, horb⟩, hj, hsg⟩ := hc
    refine ⟨hk, 1, Fin.ext horb, act.perm_one _, ?_, ?_⟩
    · rw [act.perm_one]; exact Fin.ext hj.symm
    · rw [act.sgn_one, act.sgn_one, hsg]; rfl
  | succ d ih =>
    intro j hiz hd
    have hc := checkRowBFS_at a j
    have hne : (rowDepth a.1 j.1 == 0) = false := beq_false_of_ne (by omega)
    simp only [hiz, hne, Bool.false_eq_true, ↓reduceIte,
               Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨hk, horb⟩, ⟨⟨⟨⟨⟨hplt, hpiz⟩, hpid⟩, hpdp⟩, hgi⟩, hjstep, hsgstep⟩⟩ := hc
    have hpiz_f : rowIsZero a.1 (rowParent a.1 j.1) = false := by cases hc2 : rowIsZero a.1 (rowParent a.1 j.1) <;> simp_all
    let p : Fin N := ⟨rowParent a.1 j.1, hplt⟩
    obtain ⟨hkp, g0, _, hgr, hgu, hgs⟩ := ih p hpiz_f (by dsimp only [p]; omega)
    obtain ⟨g1, hg1r, hg1sr, hg1j⟩ := stabGen_exists a (rowSGen a.1 j.1) hgi
    have hid_fin : (⟨rowId a.1 p.1, hkp⟩ : Fin M_raw) = ⟨rowId a.1 j.1, hk⟩ := Fin.ext hpid
    rw [hid_fin] at hgu hgs
    refine ⟨hk, g1 * g0, Fin.ext horb, ?_, ?_, ?_⟩
    · rw [act.perm_mul, hgr, hg1r]
    · rw [act.perm_mul, hgu]; exact Fin.ext ((hg1j p).1.trans hjstep)
    · rw [act.sgn_mul, act.sgn_mul, hgr, hgu, hg1sr, (hg1j p).2]
      have hb : ∀ x y z w : Bool, xor (xor x y) (xor z w) = xor (xor x z) (xor y w) := by
        intro x y z w; cases x <;> cases y <;> cases z <;> cases w <;> rfl
      rw [hb, hgs, hsgstep]

lemma rowBFS_zero_selfNeg (a : Fin K) : ∀ (d : ℕ) (j : Fin N),
    rowIsZero a.1 j.1 = true → rowDepth a.1 j.1 = d →
    ∃ h : G, act.perm h (orbRep a) = orbRep a ∧ act.perm h j = j ∧
      act.sgn h (orbRep a) ≠ act.sgn h j := by
  intro d
  induction d with
  | zero =>
    intro j hiz hd
    have hc := checkRowBFS_at a j
    simp only [hiz, hd, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨hz, horb⟩, hj⟩ := hc
    exact zcomp_selfNeg (rowId a.1 j.1) hz a j horb hj.symm
  | succ d ih =>
    intro j hiz hd
    have hc := checkRowBFS_at a j
    have hne : (rowDepth a.1 j.1 == 0) = false := beq_false_of_ne (by omega)
    simp only [hiz, hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨_, _⟩, ⟨⟨⟨⟨⟨hplt, hpiz⟩, _⟩, hpdp⟩, hgi⟩, hjstep⟩⟩ := hc
    let p : Fin N := ⟨rowParent a.1 j.1, hplt⟩
    obtain ⟨h0, h0r, h0p, h0s⟩ := ih p hpiz (by dsimp only [p]; omega)
    obtain ⟨g1, hg1r, _, hg1j⟩ := stabGen_exists a (rowSGen a.1 j.1) hgi
    have hconj := selfNeg_conj g1 h0r h0p h0s
    have hgp : act.perm g1 p = j := Fin.ext ((hg1j p).1.trans hjstep)
    rw [hg1r, hgp] at hconj
    exact ⟨g1 * h0 * g1⁻¹, hconj⟩

def checkRowCountsOrb (a : ℕ) : Bool :=
  let s := rawStartNat a; let e := rawEndNat a
  let lhs := sumNatPow2 (fun j =>
    forceNatCE (rowRawVal a j) fun rv =>
      if (rv >>> 32) == 1 then 0 else pow4096Tree.get (((rv >>> 21) &&& 2047) - s)) 12 0 N
  let rhs := sumNatPow2 (fun t => rawRowCountNat (s + t) * pow4096Tree.get t) 8 0 (e - s)
  lhs == rhs

lemma checkRowCountsOrb_0 : checkRowCountsOrb 0 = true := by rfl
lemma checkRowCountsOrb_1 : checkRowCountsOrb 1 = true := by rfl
lemma checkRowCountsOrb_2 : checkRowCountsOrb 2 = true := by rfl
lemma checkRowCountsOrb_3 : checkRowCountsOrb 3 = true := by rfl
lemma checkRowCountsOrb_4 : checkRowCountsOrb 4 = true := by rfl
lemma checkRowCountsOrb_5 : checkRowCountsOrb 5 = true := by rfl
lemma checkRowCountsOrb_6 : checkRowCountsOrb 6 = true := by rfl
lemma checkRowCountsOrb_7 : checkRowCountsOrb 7 = true := by rfl
lemma checkRowCountsOrb_8 : checkRowCountsOrb 8 = true := by rfl
lemma checkRowCountsOrb_9 : checkRowCountsOrb 9 = true := by rfl
lemma checkRowCountsOrb_10 : checkRowCountsOrb 10 = true := by rfl
lemma checkRowCountsOrb_11 : checkRowCountsOrb 11 = true := by rfl
lemma checkRowCountsOrb_12 : checkRowCountsOrb 12 = true := by rfl
lemma checkRowCountsOrb_13 : checkRowCountsOrb 13 = true := by rfl
lemma checkRowCountsOrb_14 : checkRowCountsOrb 14 = true := by rfl
lemma checkRowCountsOrb_15 : checkRowCountsOrb 15 = true := by rfl

lemma checkRowCountsOrb_all (a : Fin K) : checkRowCountsOrb a.1 = true := by
  fin_cases a
  · exact checkRowCountsOrb_0
  · exact checkRowCountsOrb_1
  · exact checkRowCountsOrb_2
  · exact checkRowCountsOrb_3
  · exact checkRowCountsOrb_4
  · exact checkRowCountsOrb_5
  · exact checkRowCountsOrb_6
  · exact checkRowCountsOrb_7
  · exact checkRowCountsOrb_8
  · exact checkRowCountsOrb_9
  · exact checkRowCountsOrb_10
  · exact checkRowCountsOrb_11
  · exact checkRowCountsOrb_12
  · exact checkRowCountsOrb_13
  · exact checkRowCountsOrb_14
  · exact checkRowCountsOrb_15

lemma rowCount_eq (k : Fin M_raw) :
    (Finset.univ.filter fun j : Fin N => rowIsZero (rawOrb k).1 j.1 = false ∧ rowId (rawOrb k).1 j.1 = k.1).card =
      rawRowCountNat k.1 := by
  set a := rawOrb k
  have hri := rawInfo_props k
  have ha_val : rawOrbNat k.1 = a.1 := rfl
  rw [ha_val] at hri
  have hka := allRangePow2_spec 4 0 K _ (Bool.and_eq_true _ _ |>.mp checkRawInfo_true).2 a.1 (Nat.zero_le _) a.2 (lt_of_lt_of_le a.2 (by decide))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hka
  set s := rawStartNat a.1 with hs; set e := rawEndNat a.1 with he; set m := e - s with hm
  have hrc := beq_iff_eq.mp (checkRowCountsOrb_all a)
  change sumNatPow2 (fun j => forceNatCE (rowRawVal a.1 j) fun rv => if (rv >>> 32) == 1 then 0 else pow4096Tree.get (((rv >>> 21) &&& 2047) - s)) 12 0 N =
         sumNatPow2 (fun t => rawRowCountNat (s + t) * pow4096Tree.get t) 8 0 m at hrc
  have hmax_lt : maxPow4096 < 256 := by decide
  rw [sumNatPow2_spec _ 12 0 N (Nat.zero_le _) (by decide),
      sumNatPow2_spec _ 8 0 m (Nat.zero_le _) (by omega)] at hrc
  simp only [forceNatCE_eq] at hrc
  have hicoN : Finset.Ico 0 N = Finset.range N := by ext x; simp
  have hicom : Finset.Ico 0 m = Finset.range m := by ext x; simp
  rw [hicoN, hicom] at hrc
  let cnt : ℕ → ℕ := fun t => (Finset.univ.filter fun j : Fin N => rowIsZero a.1 j.1 = false ∧ rowId a.1 j.1 = s + t).card
  have hlhs : (∑ j ∈ Finset.range N, if rowIsZero a.1 j = true then 0 else pow4096Tree.get (rowId a.1 j - s)) =
      ∑ t ∈ Finset.range m, cnt t * 4096 ^ t := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if rowIsZero a.1 j = true then 0 else pow4096Tree.get (rowId a.1 j - s)) N]
    have hfilt : (∑ j : Fin N, if rowIsZero a.1 j.1 = true then 0 else pow4096Tree.get (rowId a.1 j.1 - s)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => rowIsZero a.1 j.1 = false), pow4096Tree.get (rowId a.1 j.1 - s) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
      cases rowIsZero a.1 j.1 <;> simp
    rw [hfilt]
    have hmaps : ∀ j ∈ Finset.univ.filter (fun j : Fin N => rowIsZero a.1 j.1 = false), rowId a.1 j.1 - s ∈ Finset.range m := by
      intro j hj
      have hiz := (Finset.mem_filter.mp hj).2
      obtain ⟨hkj, _, horbj, _, _, _⟩ := rowBFS_nz_reach a (rowDepth a.1 j.1) j hiz rfl
      have hrij := rawInfo_props ⟨rowId a.1 j.1, hkj⟩
      dsimp only [Fin.val_mk] at hrij
      have hEq : rawOrbNat (rowId a.1 j.1) = a.1 := congr_arg Fin.val horbj
      rw [hEq] at hrij
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    have hfeq : (Finset.univ.filter (fun j : Fin N => rowIsZero a.1 j.1 = false)).filter (fun j => rowId a.1 j.1 - s = t) =
        Finset.univ.filter (fun j : Fin N => rowIsZero a.1 j.1 = false ∧ rowId a.1 j.1 = s + t) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hiz, hsub⟩
        obtain ⟨hkj, _, horbj, _, _, _⟩ := rowBFS_nz_reach a (rowDepth a.1 j.1) j hiz rfl
        have hrij := rawInfo_props ⟨rowId a.1 j.1, hkj⟩
        dsimp only [Fin.val_mk] at hrij
        have hEq : rawOrbNat (rowId a.1 j.1) = a.1 := congr_arg Fin.val horbj
        rw [hEq] at hrij; exact ⟨hiz, by omega⟩
      · rintro ⟨hiz, heq⟩; exact ⟨hiz, by omega⟩
    rw [hfeq]
    have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin N => rowIsZero a.1 j.1 = false ∧ rowId a.1 j.1 = s + t),
        pow4096Tree.get (rowId a.1 j.1 - s) = 4096 ^ t := by
      intro j hj; have heq := (Finset.mem_filter.mp hj).2.2
      have hsub : rowId a.1 j.1 - s = t := by omega
      rw [hsub]; exact pow4096Tree_eq t (by omega)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hrhs : (∑ t ∈ Finset.range m, rawRowCountNat (s + t) * pow4096Tree.get t) =
      ∑ t ∈ Finset.range m, rawRowCountNat (s + t) * 4096 ^ t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    rw [pow4096Tree_eq t (by omega)]
  change (∑ j ∈ Finset.range N, if rowIsZero a.1 j = true then 0 else pow4096Tree.get (rowId a.1 j - s)) = _ at hrc
  rw [hlhs, hrhs] at hrc
  have hdig := radix_digits_eq 4096 (by decide) m cnt (fun t => rawRowCountNat (s + t))
    (fun t _ => lt_of_le_of_lt (Finset.card_le_univ _) (by rw [Fintype.card_fin]; decide))
    (fun t ht => (rawInfo_props ⟨s + t, by omega⟩).2.2.1)
    hrc (k.1 - s) (by omega)
  have hsk : s + (k.1 - s) = k.1 := by omega
  dsimp only [cnt] at hdig; rw [hsk] at hdig; exact hdig

end Stab3Purity.B1
