module

public import Stab3Purity.B1RawSigA
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity.B1

lemma checkRawSig_40 : checkRawSigChunk 40 = true := by rfl
lemma checkRawSig_41 : checkRawSigChunk 41 = true := by rfl
lemma checkRawSig_42 : checkRawSigChunk 42 = true := by rfl
lemma checkRawSig_43 : checkRawSigChunk 43 = true := by rfl
lemma checkRawSig_44 : checkRawSigChunk 44 = true := by rfl
lemma checkRawSig_45 : checkRawSigChunk 45 = true := by rfl
lemma checkRawSig_46 : checkRawSigChunk 46 = true := by rfl
lemma checkRawSig_47 : checkRawSigChunk 47 = true := by rfl
lemma checkRawSig_48 : checkRawSigChunk 48 = true := by rfl
lemma checkRawSig_49 : checkRawSigChunk 49 = true := by rfl
lemma checkRawSig_50 : checkRawSigChunk 50 = true := by rfl
lemma checkRawSig_51 : checkRawSigChunk 51 = true := by rfl
lemma checkRawSig_52 : checkRawSigChunk 52 = true := by rfl
lemma checkRawSig_53 : checkRawSigChunk 53 = true := by rfl
lemma checkRawSig_54 : checkRawSigChunk 54 = true := by rfl
lemma checkRawSig_55 : checkRawSigChunk 55 = true := by rfl
lemma checkRawSig_56 : checkRawSigChunk 56 = true := by rfl
lemma checkRawSig_57 : checkRawSigChunk 57 = true := by rfl
lemma checkRawSig_58 : checkRawSigChunk 58 = true := by rfl
lemma checkRawSig_59 : checkRawSigChunk 59 = true := by rfl
lemma checkRawSig_60 : checkRawSigChunk 60 = true := by rfl
lemma checkRawSig_61 : checkRawSigChunk 61 = true := by rfl
lemma checkRawSig_62 : checkRawSigChunk 62 = true := by rfl
lemma checkRawSig_63 : checkRawSigChunk 63 = true := by rfl
lemma checkRawSig_64 : checkRawSigChunk 64 = true := by rfl
lemma checkRawSig_65 : checkRawSigChunk 65 = true := by rfl
lemma checkRawSig_66 : checkRawSigChunk 66 = true := by rfl
lemma checkRawSig_67 : checkRawSigChunk 67 = true := by rfl
lemma checkRawSig_68 : checkRawSigChunk 68 = true := by rfl
lemma checkRawSig_69 : checkRawSigChunk 69 = true := by rfl
lemma checkRawSig_70 : checkRawSigChunk 70 = true := by rfl
lemma checkRawSig_71 : checkRawSigChunk 71 = true := by rfl
lemma checkRawSig_72 : checkRawSigChunk 72 = true := by rfl
lemma checkRawSig_73 : checkRawSigChunk 73 = true := by rfl
lemma checkRawSig_74 : checkRawSigChunk 74 = true := by rfl
lemma checkRawSig_75 : checkRawSigChunk 75 = true := by rfl
lemma checkRawSig_76 : checkRawSigChunk 76 = true := by rfl
lemma checkRawSig_77 : checkRawSigChunk 77 = true := by rfl
lemma checkRawSig_78 : checkRawSigChunk 78 = true := by rfl
lemma checkRawSig_79 : checkRawSigChunk 79 = true := by rfl

lemma rawSig_eq (k : Fin M_raw) :
    rawSigTree.get k.1 = pairSigNat fz (basisMonNat (rawR k).1) (basisMonNat (rawU k).1) := by
  have hk := k.2; dsimp [M_raw] at hk
  have hall : ∀ q : Fin 80, checkRawSigChunk q.1 = true := by
    intro q; fin_cases q
    · dsimp only [Fin.val_mk]; exact checkRawSig_0
    · dsimp only [Fin.val_mk]; exact checkRawSig_1
    · dsimp only [Fin.val_mk]; exact checkRawSig_2
    · dsimp only [Fin.val_mk]; exact checkRawSig_3
    · dsimp only [Fin.val_mk]; exact checkRawSig_4
    · dsimp only [Fin.val_mk]; exact checkRawSig_5
    · dsimp only [Fin.val_mk]; exact checkRawSig_6
    · dsimp only [Fin.val_mk]; exact checkRawSig_7
    · dsimp only [Fin.val_mk]; exact checkRawSig_8
    · dsimp only [Fin.val_mk]; exact checkRawSig_9
    · dsimp only [Fin.val_mk]; exact checkRawSig_10
    · dsimp only [Fin.val_mk]; exact checkRawSig_11
    · dsimp only [Fin.val_mk]; exact checkRawSig_12
    · dsimp only [Fin.val_mk]; exact checkRawSig_13
    · dsimp only [Fin.val_mk]; exact checkRawSig_14
    · dsimp only [Fin.val_mk]; exact checkRawSig_15
    · dsimp only [Fin.val_mk]; exact checkRawSig_16
    · dsimp only [Fin.val_mk]; exact checkRawSig_17
    · dsimp only [Fin.val_mk]; exact checkRawSig_18
    · dsimp only [Fin.val_mk]; exact checkRawSig_19
    · dsimp only [Fin.val_mk]; exact checkRawSig_20
    · dsimp only [Fin.val_mk]; exact checkRawSig_21
    · dsimp only [Fin.val_mk]; exact checkRawSig_22
    · dsimp only [Fin.val_mk]; exact checkRawSig_23
    · dsimp only [Fin.val_mk]; exact checkRawSig_24
    · dsimp only [Fin.val_mk]; exact checkRawSig_25
    · dsimp only [Fin.val_mk]; exact checkRawSig_26
    · dsimp only [Fin.val_mk]; exact checkRawSig_27
    · dsimp only [Fin.val_mk]; exact checkRawSig_28
    · dsimp only [Fin.val_mk]; exact checkRawSig_29
    · dsimp only [Fin.val_mk]; exact checkRawSig_30
    · dsimp only [Fin.val_mk]; exact checkRawSig_31
    · dsimp only [Fin.val_mk]; exact checkRawSig_32
    · dsimp only [Fin.val_mk]; exact checkRawSig_33
    · dsimp only [Fin.val_mk]; exact checkRawSig_34
    · dsimp only [Fin.val_mk]; exact checkRawSig_35
    · dsimp only [Fin.val_mk]; exact checkRawSig_36
    · dsimp only [Fin.val_mk]; exact checkRawSig_37
    · dsimp only [Fin.val_mk]; exact checkRawSig_38
    · dsimp only [Fin.val_mk]; exact checkRawSig_39
    · dsimp only [Fin.val_mk]; exact checkRawSig_40
    · dsimp only [Fin.val_mk]; exact checkRawSig_41
    · dsimp only [Fin.val_mk]; exact checkRawSig_42
    · dsimp only [Fin.val_mk]; exact checkRawSig_43
    · dsimp only [Fin.val_mk]; exact checkRawSig_44
    · dsimp only [Fin.val_mk]; exact checkRawSig_45
    · dsimp only [Fin.val_mk]; exact checkRawSig_46
    · dsimp only [Fin.val_mk]; exact checkRawSig_47
    · dsimp only [Fin.val_mk]; exact checkRawSig_48
    · dsimp only [Fin.val_mk]; exact checkRawSig_49
    · dsimp only [Fin.val_mk]; exact checkRawSig_50
    · dsimp only [Fin.val_mk]; exact checkRawSig_51
    · dsimp only [Fin.val_mk]; exact checkRawSig_52
    · dsimp only [Fin.val_mk]; exact checkRawSig_53
    · dsimp only [Fin.val_mk]; exact checkRawSig_54
    · dsimp only [Fin.val_mk]; exact checkRawSig_55
    · dsimp only [Fin.val_mk]; exact checkRawSig_56
    · dsimp only [Fin.val_mk]; exact checkRawSig_57
    · dsimp only [Fin.val_mk]; exact checkRawSig_58
    · dsimp only [Fin.val_mk]; exact checkRawSig_59
    · dsimp only [Fin.val_mk]; exact checkRawSig_60
    · dsimp only [Fin.val_mk]; exact checkRawSig_61
    · dsimp only [Fin.val_mk]; exact checkRawSig_62
    · dsimp only [Fin.val_mk]; exact checkRawSig_63
    · dsimp only [Fin.val_mk]; exact checkRawSig_64
    · dsimp only [Fin.val_mk]; exact checkRawSig_65
    · dsimp only [Fin.val_mk]; exact checkRawSig_66
    · dsimp only [Fin.val_mk]; exact checkRawSig_67
    · dsimp only [Fin.val_mk]; exact checkRawSig_68
    · dsimp only [Fin.val_mk]; exact checkRawSig_69
    · dsimp only [Fin.val_mk]; exact checkRawSig_70
    · dsimp only [Fin.val_mk]; exact checkRawSig_71
    · dsimp only [Fin.val_mk]; exact checkRawSig_72
    · dsimp only [Fin.val_mk]; exact checkRawSig_73
    · dsimp only [Fin.val_mk]; exact checkRawSig_74
    · dsimp only [Fin.val_mk]; exact checkRawSig_75
    · dsimp only [Fin.val_mk]; exact checkRawSig_76
    · dsimp only [Fin.val_mk]; exact checkRawSig_77
    · dsimp only [Fin.val_mk]; exact checkRawSig_78
    · dsimp only [Fin.val_mk]; exact checkRawSig_79
  have hchk : checkRawSigChunk (k.1 / 16) = true := hall ⟨k.1 / 16, by omega⟩
  have h1 := allRangePow2_spec 4 (16 * (k.1 / 16)) (min M_raw (16 * (k.1 / 16 + 1))) _ hchk k.1 (by omega) (by dsimp [M_raw]; omega) (by omega)
  simp only [forceNatCE_eq, forceListNatCE_eq, pairSigNatFast_eq] at h1
  exact beq_iff_eq.mp h1

def checkSigSorted : Bool :=
  allRangePow2 11 0 M_raw fun p =>
    let k := sigOrdTree.get p
    decide (k < M_raw) && (sigInvTree.get k == p) &&
    (if p == 0 then true else decide (rawSigTree.get (sigOrdTree.get (p - 1)) < rawSigTree.get k))

lemma checkSigSorted_true : checkSigSorted = true := by rfl

def checkSigInv : Bool :=
  allRangePow2 11 0 M_raw fun k =>
    let p := sigInvTree.get k
    decide (p < M_raw) && (sigOrdTree.get p == k)

lemma checkSigInv_true : checkSigInv = true := by rfl

lemma rawSig_strictMono {p q : Fin M_raw} (h : p.1 < q.1) :
    rawSigTree.get (sigOrdTree.get p.1) < rawSigTree.get (sigOrdTree.get q.1) := by
  obtain ⟨qv, hqv⟩ := q
  dsimp only at h ⊢
  induction qv with
  | zero => omega
  | succ t ih =>
    have hc := allRangePow2_spec 11 0 M_raw _ checkSigSorted_true (t + 1) (Nat.zero_le _) hqv (lt_of_lt_of_le hqv (by decide))
    dsimp only at hc
    have hne : (t + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero t)
    rw [hne] at hc; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_cancel] at hc
    by_cases hpt : p.1 = t
    · rw [hpt]; exact hc.2
    · exact lt_trans (ih (by omega) (by omega)) hc.2

lemma rawSig_inj {k₁ k₂ : Fin M_raw} (h : rawSigTree.get k₁.1 = rawSigTree.get k₂.1) : k₁ = k₂ := by
  have h1 := allRangePow2_spec 11 0 M_raw _ checkSigInv_true k₁.1 (Nat.zero_le _) k₁.2 (lt_of_lt_of_le k₁.2 (by decide))
  have h2 := allRangePow2_spec 11 0 M_raw _ checkSigInv_true k₂.1 (Nat.zero_le _) k₂.2 (lt_of_lt_of_le k₂.2 (by decide))
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
  let p1 : Fin M_raw := ⟨sigInvTree.get k₁.1, h1.1⟩
  let p2 : Fin M_raw := ⟨sigInvTree.get k₂.1, h2.1⟩
  have heq : rawSigTree.get (sigOrdTree.get p1.1) = rawSigTree.get (sigOrdTree.get p2.1) := by
    dsimp only [p1, p2]; rw [h1.2, h2.2, h]
  have hp : p1 = p2 := by
    apply Fin.ext
    rcases lt_trichotomy p1.1 p2.1 with hlt | he | hgt
    · exact absurd heq (ne_of_lt (rawSig_strictMono hlt))
    · exact he
    · exact absurd heq.symm (ne_of_lt (rawSig_strictMono hgt))
  have hval := congr_arg (fun p : Fin M_raw => sigOrdTree.get p.1) hp
  dsimp only [p1, p2] at hval; rw [h1.2, h2.2] at hval
  exact Fin.ext hval

lemma raw_disjoint {k₁ k₂ : Fin M_raw} (hne : k₁ ≠ k₂) (g : G) :
    ¬(act.perm g (rawR k₁) = rawR k₂ ∧ act.perm g (rawU k₁) = rawU k₂) := by
  rintro ⟨h1, h2⟩
  have hp1 : (basisMon (rawR k₂)).Perm ((basisMon (rawR k₁)).map (permEquiv (toC3 g))) := by
    rw [← h1]; exact (act_perm_spec g (rawR k₁)).symm
  have hp2 : (basisMon (rawU k₂)).Perm ((basisMon (rawU k₁)).map (permEquiv (toC3 g))) := by
    rw [← h2]; exact (act_perm_spec g (rawU k₁)).symm
  have hsig := pairSigNat_act fz (toC3 g) (toC3_fz g) hp1 hp2
  rw [basisMon_map_succ, basisMon_map_succ, basisMon_map_succ, basisMon_map_succ, ← rawSig_eq k₂, ← rawSig_eq k₁] at hsig
  exact hne (rawSig_inj hsig.symm)

lemma row_mem_rawOrb_iff (a : Fin K) (j : Fin N) (k : Fin M_raw) :
    (∃ g : G, act.perm g (rawR k) = orbRep a ∧ act.perm g (rawU k) = j) ↔
    (rowIsZero a.1 j.1 = false ∧ rowId a.1 j.1 = k.1) := by
  constructor
  · rintro ⟨g, hgr, hgu⟩
    cases hiz : rowIsZero a.1 j.1
    · obtain ⟨hk', g', horb', hg'r, hg'u, _⟩ := rowBFS_nz_reach a (rowDepth a.1 j.1) j hiz rfl
      refine ⟨rfl, ?_⟩
      have hsame : k = ⟨rowId a.1 j.1, hk'⟩ := by
        by_contra hne
        refine raw_disjoint hne (g'⁻¹ * g) ⟨?_, ?_⟩
        · rw [act.perm_mul, hgr]; change act.perm g'⁻¹ (orbRep a) = orbRep (rawOrb ⟨rowId a.1 j.1, hk'⟩)
          rw [horb']; conv_lhs => rw [← hg'r]
          exact act.perm_inv g' (orbRep a)
        · rw [act.perm_mul, hgu]; conv_lhs => rw [← hg'u]
          exact act.perm_inv g' (rawU ⟨rowId a.1 j.1, hk'⟩)
      exact (congr_arg Fin.val hsame).symm
    · exfalso
      obtain ⟨h, hhr, hhj, hhs⟩ := rowBFS_zero_selfNeg a (rowDepth a.1 j.1) j hiz rfl
      exact not_mem_orb_of_selfNeg (raw_hcons k) h hhr hhj hhs ⟨g, hgr, hgu⟩
  · rintro ⟨hiz, hid⟩
    obtain ⟨hk', g', horb', hg'r, hg'u, _⟩ := rowBFS_nz_reach a (rowDepth a.1 j.1) j hiz rfl
    have hkf : (⟨rowId a.1 j.1, hk'⟩ : Fin M_raw) = k := Fin.ext hid
    rw [hkf] at horb' hg'u
    refine ⟨g', ?_, hg'u⟩
    change act.perm g' (orbRep (rawOrb k)) = orbRep a
    rw [horb', hg'r]

lemma raw_orb_card_aux {G' : Type*} [Group G'] [Fintype G'] {N' K' : ℕ}
    (act' : SignedPermAction G' N') (orbOf' : Fin N' → Fin K') (orbRep' : Fin K' → Fin N')
    (a : Fin K') (u : Fin N') (rowPred : Fin N' → Prop) [DecidablePred rowPred] (osz rcnt : ℕ)
    (horb_act : ∀ g i, orbOf' (act'.perm g i) = orbOf' i)
    (horb_rep : orbOf' (orbRep' a) = a)
    (hreach : ∀ i : Fin N', orbOf' i = a → ∃ g : G', act'.perm g (orbRep' a) = i)
    (hrow_iff : ∀ j : Fin N', (∃ g : G', act'.perm g (orbRep' a) = orbRep' a ∧ act'.perm g u = j) ↔ rowPred j)
    (hosz : (Finset.univ.filter fun i : Fin N' => orbOf' i = a).card = osz)
    (hrcnt : (Finset.univ.filter rowPred).card = rcnt) :
    (Finset.univ.filter fun p : Fin N' × Fin N' => ∃ g : G', act'.perm g (orbRep' a) = p.1 ∧ act'.perm g u = p.2).card =
      osz * rcnt := by
  let S := Finset.univ.filter fun p : Fin N' × Fin N' => ∃ g : G', act'.perm g (orbRep' a) = p.1 ∧ act'.perm g u = p.2
  let Ia := Finset.univ.filter fun i : Fin N' => orbOf' i = a
  have hmaps : ∀ p ∈ S, p.1 ∈ Ia := by
    intro p hp; obtain ⟨g, hg1, _⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hg1, horb_act]; exact horb_rep
  have hcard : S.card = ∑ i ∈ Ia, (S.filter fun p => p.1 = i).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.card_eq_sum_ones]
  have hrow : ∀ i ∈ Ia, (S.filter fun p => p.1 = i).card = rcnt := by
    intro i hi
    have horbi : orbOf' i = a := (Finset.mem_filter.mp hi).2
    obtain ⟨gi, hgi⟩ := hreach i horbi
    rw [← hrcnt]
    refine Finset.card_bij (fun p _ => act'.perm gi⁻¹ p.2) ?_ ?_ ?_
    · intro p hp
      have ⟨hpS, hp1⟩ := Finset.mem_filter.mp hp
      obtain ⟨g, hgr, hgu⟩ := (Finset.mem_filter.mp hpS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrow_iff (act'.perm gi⁻¹ p.2)).mp ?_⟩
      refine ⟨gi⁻¹ * g, ?_, ?_⟩
      · rw [act'.perm_mul, hgr, hp1, ← hgi, act'.perm_inv]
      · rw [act'.perm_mul, hgu]
    · intro p1 hp1 p2 hp2 heq
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      exact Prod.ext (h1.trans h2.symm) ((act'.perm gi⁻¹).injective heq)
    · intro j hj
      obtain ⟨g, hgr, hgu⟩ := (hrow_iff j).mpr (Finset.mem_filter.mp hj).2
      refine ⟨(i, act'.perm gi j), ?_, act'.perm_inv gi j⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨gi * g, ?_, ?_⟩⟩, rfl⟩
      · rw [act'.perm_mul, hgr, hgi]
      · rw [act'.perm_mul, hgu]
  rw [hcard, Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, hosz]

lemma raw_orb_card (k : Fin M_raw) :
    (Finset.univ.filter fun p : Fin N × Fin N => ∃ g : G, act.perm g (rawR k) = p.1 ∧ act.perm g (rawU k) = p.2).card =
      rawCardNat k.1 :=
  raw_orb_card_aux act orbOf orbRep (rawOrb k) (rawU k)
    (fun j => rowIsZero (rawOrb k).1 j.1 = false ∧ rowId (rawOrb k).1 j.1 = k.1)
    (orbSizeNat (rawOrb k).1) (rawRowCountNat k.1)
    orbOf_act (orbOf_orbRep (rawOrb k))
    (fun i hi => by obtain ⟨g, hg⟩ := vertex_reach (vDepth i.1) i rfl; rw [hi] at hg; exact ⟨g, hg⟩)
    (fun j => row_mem_rawOrb_iff (rawOrb k) j k)
    (orb_card_eq (rawOrb k)) (rowCount_eq k)

lemma E_raw_rep_eval (k : Fin M_raw) (a : Fin K) (j : Fin N) :
    E_raw act (rawR k) (rawU k) (rawCardNat k.1) (orbRep a) j =
      if rowIsZero a.1 j.1 = false ∧ rowId a.1 j.1 = k.1 then sgnReal (rowSgn a.1 j.1) else 0 := by
  split_ifs with hc
  · obtain ⟨hk', g, horb', hgr, hgu, hgs⟩ := rowBFS_nz_reach a (rowDepth a.1 j.1) j hc.1 rfl
    have hkf : (⟨rowId a.1 j.1, hk'⟩ : Fin M_raw) = k := Fin.ext hc.2
    rw [hkf] at horb' hgu hgs
    have hgr' : act.perm g (rawR k) = orbRep a := by change act.perm g (orbRep (rawOrb k)) = orbRep a; rw [horb', hgr]
    have he := E_raw_eval_of_mem act (rawR k) (rawU k) (rawCardNat k.1) (raw_hcons k) (raw_orb_card k) g
    rw [hgr', hgu] at he
    rw [he]; change sgnReal (act.sgn g (orbRep (rawOrb k))) * sgnReal (act.sgn g (rawU k)) = _
    rw [horb', ← sgnReal_xor, hgs]
  · apply E_raw_eval_of_not_mem
    intro hex; exact hc ((row_mem_rawOrb_iff a j k).mp hex)

end Stab3Purity.B1
