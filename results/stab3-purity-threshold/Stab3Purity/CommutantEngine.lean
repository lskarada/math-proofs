module

public import Stab3Purity.CliffordOrbits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity

/-! # Unified Pure-Kernel Commutant Algebra Engine (`Stab1`, `pauliPhaseNat`, `pairSigNat`, `E_raw`, `kronPackList`) -/

/-! ## Part 1: `Stab1 ≤ Clifford3`, `perm64` / `sgn64`, `sympNat`, and `pauliPhaseNat` Homomorphism -/

def stab1Gens : List (Fin 12) := [1, 2, 3, 4, 5, 6, 7, 9, 11]

def Stab1 : Subgroup Clifford3 :=
  Subgroup.closure {g | ∃ r ∈ stab1Gens, g = genC3 r}

noncomputable instance : Fintype Stab1 := by
  classical exact Subtype.fintype _

def genStab1 (r : Fin 12) (hr : r ∈ stab1Gens) : Stab1 :=
  ⟨genC3 r, Subgroup.subset_closure ⟨r, hr, rfl⟩⟩

def wordToStab1 : (w : List (Fin 12)) → (∀ r ∈ w, r ∈ stab1Gens) → Stab1
  | [], _ => 1
  | r :: rs, hw =>
    wordToStab1 rs (fun x hx => hw x (List.mem_cons_of_mem r hx)) *
      genStab1 r (hw r (List.mem_cons_self))

lemma wordToStab1_val (w : List (Fin 12)) (hw : ∀ r ∈ w, r ∈ stab1Gens) :
    (wordToStab1 w hw).1 = wordToC3 w := by
  induction w with
  | nil => rfl
  | cons r rs ih =>
    simp only [wordToStab1, wordToC3, Subgroup.coe_mul, genStab1]
    rw [ih]

lemma stab1_gen_fixes_zero (r : Fin 12) (hr : r ∈ stab1Gens) :
    permOf (genC3 r).1 0 = 0 ∧ sgnBoolOf (genC3 r).1 0 = false := by
  have hmem : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by
    simpa [stab1Gens] using hr
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

lemma stab1_fixes_zero (g : Stab1) :
    permOf g.1.1 0 = 0 ∧ sgnBoolOf g.1.1 0 = false := by
  have hmem : ∀ h (hh : h ∈ Stab1), permOf h.1 0 = 0 ∧ sgnBoolOf h.1 0 = false := by
    intro h hh
    refine Subgroup.closure_induction
      (p := fun h _ => permOf h.1 0 = 0 ∧ sgnBoolOf h.1 0 = false) ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨r, hr, rfl⟩
      exact stab1_gen_fixes_zero r hr
    · exact ⟨rfl, rfl⟩
    · intro g1 g2 _ _ ih1 ih2
      rw [permOf_mul, sgnBoolOf_mul, ih2.1, ih2.2, ih1.1, ih1.2]
      exact ⟨rfl, rfl⟩
    · intro g1 _ ih1
      have h1 := permOf_mul g1 g1⁻¹ 0
      have h2 := sgnBoolOf_mul g1 g1⁻¹ 0
      rw [mul_inv_cancel] at h1 h2
      have hp0 : permOf (1 : Clifford3).1 0 = 0 := rfl
      have hs0 : sgnBoolOf (1 : Clifford3).1 0 = false := rfl
      rw [hp0] at h1; rw [hs0] at h2
      have hpinv : permOf g1⁻¹.1 0 = 0 := by
        apply (permEquiv g1).injective
        change permOf g1.1 (permOf g1⁻¹.1 0) = permOf g1.1 0
        rw [← h1, ih1.1]
      rw [hpinv, ih1.2, Bool.xor_false] at h2
      exact ⟨hpinv, h2.symm⟩
  exact hmem g.1 g.2

def perm64 (g : Clifford3) (a : Fin 64) : Fin 64 :=
  if h : a.1 = 0 then 0 else (permOf g.1 ⟨a.1 - 1, by omega⟩).succ

def sgn64 (g : Clifford3) (a : Fin 64) : Bool :=
  if h : a.1 = 0 then false else sgnBoolOf g.1 ⟨a.1 - 1, by omega⟩

lemma perm64_zero (g : Clifford3) : perm64 g 0 = 0 := rfl
lemma sgn64_zero (g : Clifford3) : sgn64 g 0 = false := rfl

lemma perm64_succ (g : Clifford3) (a : Fin 63) : perm64 g a.succ = (permOf g.1 a).succ := by
  unfold perm64
  have hne : a.succ.1 ≠ 0 := by simp
  simp only [hne, ↓reduceDIte]
  have heq : (⟨a.succ.1 - 1, by omega⟩ : Fin 63) = a := Fin.ext (by simp)
  rw [heq]

lemma sgn64_succ (g : Clifford3) (a : Fin 63) : sgn64 g a.succ = sgnBoolOf g.1 a := by
  unfold sgn64
  have hne : a.succ.1 ≠ 0 := by simp
  simp only [hne, ↓reduceDIte]
  have heq : (⟨a.succ.1 - 1, by omega⟩ : Fin 63) = a := Fin.ext (by simp)
  rw [heq]

lemma perm64_one (a : Fin 64) : perm64 1 a = a := by
  by_cases h : a.1 = 0
  · exact Fin.ext (by simp [perm64, h])
  · have ha : a = (⟨a.1 - 1, by omega⟩ : Fin 63).succ := Fin.ext (by simp; omega)
    rw [ha, perm64_succ]; rfl

lemma sgn64_one (a : Fin 64) : sgn64 1 a = false := by
  by_cases h : a.1 = 0
  · simp [sgn64, h]
  · have ha : a = (⟨a.1 - 1, by omega⟩ : Fin 63).succ := Fin.ext (by simp; omega)
    rw [ha, sgn64_succ]; rfl

lemma perm64_mul (g h : Clifford3) (a : Fin 64) :
    perm64 (g * h) a = perm64 g (perm64 h a) := by
  by_cases hz : a.1 = 0
  · have : a = 0 := Fin.ext hz; subst this; rfl
  · have ha : a = (⟨a.1 - 1, by omega⟩ : Fin 63).succ := Fin.ext (by simp; omega)
    rw [ha, perm64_succ, perm64_succ, perm64_succ, permOf_mul]

lemma sgn64_mul (g h : Clifford3) (a : Fin 64) :
    sgn64 (g * h) a = xor (sgn64 h a) (sgn64 g (perm64 h a)) := by
  by_cases hz : a.1 = 0
  · have : a = 0 := Fin.ext hz; subst this; rfl
  · have ha : a = (⟨a.1 - 1, by omega⟩ : Fin 63).succ := Fin.ext (by simp; omega)
    rw [ha, sgn64_succ, sgn64_succ, perm64_succ, sgn64_succ, sgnBoolOf_mul]

lemma perm64_apply_inv (g : Clifford3) (a : Fin 64) : perm64 g (perm64 g⁻¹ a) = a := by
  rw [← perm64_mul, mul_inv_cancel, perm64_one]

lemma perm64_inv_apply (g : Clifford3) (a : Fin 64) : perm64 g⁻¹ (perm64 g a) = a := by
  rw [← perm64_mul, inv_mul_cancel, perm64_one]

lemma perm64_injective (g : Clifford3) : Function.Injective (perm64 g) := by
  intro a b h
  have := congr_arg (perm64 g⁻¹) h
  simpa [perm64_inv_apply] using this

lemma sgn64_inv_eq (g : Clifford3) (a : Fin 64) :
    sgn64 g (perm64 g⁻¹ a) = sgn64 g⁻¹ a := by
  have h := sgn64_mul g g⁻¹ a
  rw [mul_inv_cancel, sgn64_one] at h
  cases h1 : sgn64 g⁻¹ a <;> cases h2 : sgn64 g (perm64 g⁻¹ a) <;> simp_all

lemma perm64_genC3 (r : Fin 12) (a : Fin 64) :
    (perm64 (genC3 r) a).1 = (genStepNat r.1 a.1).1 := by
  by_cases hz : a.1 = 0
  · have : a = 0 := Fin.ext hz; subst this; simp [perm64, genStepNat]
  · have ha : a = (⟨a.1 - 1, by omega⟩ : Fin 63).succ := Fin.ext (by simp; omega)
    rw [ha, perm64_succ]
    simp only [Fin.val_succ, genC3, genPermBool, permOf, Equiv.coe_fn_mk, genStep63, genStep, Fin.val_pred]
    have hne := genStepNat_ne_zero r ⟨a.1 - 1, by omega⟩
    simp only [Fin.val_succ] at hne
    omega

lemma sgn64_genC3 (r : Fin 12) (a : Fin 64) :
    sgn64 (genC3 r) a = (genStepNat r.1 a.1).2 := by
  by_cases hz : a.1 = 0
  · have : a = 0 := Fin.ext hz; subst this; simp [sgn64, genStepNat]
  · have ha : a = (⟨a.1 - 1, by omega⟩ : Fin 63).succ := Fin.ext (by simp; omega)
    rw [ha, sgn64_succ]
    simp only [genC3, genPermBool, sgnBoolOf, Equiv.coe_fn_mk, genStep63, genStep, Fin.val_succ]
    exact Bool.false_xor _

lemma stab1_perm64_one (g : Stab1) : perm64 g.1 ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  have h1 : (⟨1, by decide⟩ : Fin 64) = (0 : Fin 63).succ := rfl
  rw [h1, perm64_succ, (stab1_fixes_zero g).1]

def sympNat (a b : ℕ) : ℕ :=
  let v := ((a / 8) &&& (b % 8)) ^^^ ((a % 8) &&& (b / 8))
  ((v % 2) + ((v / 2) % 2) + (v / 4)) % 2

lemma checkSympNat_true :
    allRangePow2 6 0 64 (fun a => allRangePow2 6 0 64 (fun b =>
      if ha : a < 64 then if hb : b < 64 then
        (sympNat a b == 1) == sympIP ⟨a, ha⟩ ⟨b, hb⟩
      else true else true)) = true := by rfl

lemma sympNat_eq_bool (a b : Fin 64) : (sympNat a.1 b.1 == 1) = sympIP a b := by
  have h1 := allRangePow2_spec 6 0 64 _ checkSympNat_true a.1 (Nat.zero_le _) a.2 (by omega)
  have h2 := allRangePow2_spec 6 0 64 _ h1 b.1 (Nat.zero_le _) b.2 (by omega)
  simp only [a.2, b.2, ↓reduceDIte, beq_iff_eq] at h2
  exact h2

lemma sympNat_eq_ite (a b : Fin 64) : sympNat a.1 b.1 = if sympIP a b then 1 else 0 := by
  have hb := sympNat_eq_bool a b
  have hlt : sympNat a.1 b.1 < 2 := Nat.mod_lt _ (by decide)
  cases hs : sympIP a b
  · rw [hs] at hb; simp only [Bool.false_eq_true, ↓reduceIte]
    have : sympNat a.1 b.1 ≠ 1 := fun h => by rw [h] at hb; simp at hb
    omega
  · rw [hs] at hb; simp only [↓reduceIte]
    exact beq_iff_eq.mp hb

def pauliPhaseNat1 (x1 z1 x2 z2 : ℕ) : ℕ :=
  (x1 * z1 + x2 * z2 + 2 * z1 * x2 + 3 * ((x1 ^^^ x2) * (z1 ^^^ z2))) % 4

def pauliPhaseNat (a b : ℕ) : ℕ :=
  (pauliPhaseNat1 ((a / 8) % 2) (a % 2) ((b / 8) % 2) (b % 2) +
   pauliPhaseNat1 ((a / 16) % 2) ((a / 2) % 2) ((b / 16) % 2) ((b / 2) % 2) +
   pauliPhaseNat1 ((a / 32) % 2) ((a / 4) % 2) ((b / 32) % 2) ((b / 4) % 2)) % 4

def checkGenPhaseHom (r : ℕ) : Bool :=
  allRangePow2 6 0 64 fun a =>
    allRangePow2 6 0 64 fun b =>
      match genStepTab r a, genStepTab r b, genStepTab r (a ^^^ b) with
      | (pa, sa), (pb, sb), (_, sab) =>
        (pauliPhaseNat pa pb + (if xor sa sb then 2 else 0)) % 4 ==
        (pauliPhaseNat a b + (if sab then 2 else 0)) % 4

lemma checkGenPhaseHom_0 : checkGenPhaseHom 0 = true := by rfl
lemma checkGenPhaseHom_1 : checkGenPhaseHom 1 = true := by rfl
lemma checkGenPhaseHom_2 : checkGenPhaseHom 2 = true := by rfl
lemma checkGenPhaseHom_3 : checkGenPhaseHom 3 = true := by rfl
lemma checkGenPhaseHom_4 : checkGenPhaseHom 4 = true := by rfl
lemma checkGenPhaseHom_5 : checkGenPhaseHom 5 = true := by rfl
lemma checkGenPhaseHom_6 : checkGenPhaseHom 6 = true := by rfl
lemma checkGenPhaseHom_7 : checkGenPhaseHom 7 = true := by rfl
lemma checkGenPhaseHom_8 : checkGenPhaseHom 8 = true := by rfl
lemma checkGenPhaseHom_9 : checkGenPhaseHom 9 = true := by rfl
lemma checkGenPhaseHom_10 : checkGenPhaseHom 10 = true := by rfl
lemma checkGenPhaseHom_11 : checkGenPhaseHom 11 = true := by rfl

lemma checkGenPhaseHom_all (r : Fin 12) : checkGenPhaseHom r.1 = true := by
  fin_cases r
  · exact checkGenPhaseHom_0
  · exact checkGenPhaseHom_1
  · exact checkGenPhaseHom_2
  · exact checkGenPhaseHom_3
  · exact checkGenPhaseHom_4
  · exact checkGenPhaseHom_5
  · exact checkGenPhaseHom_6
  · exact checkGenPhaseHom_7
  · exact checkGenPhaseHom_8
  · exact checkGenPhaseHom_9
  · exact checkGenPhaseHom_10
  · exact checkGenPhaseHom_11

lemma mod4_add2_trans {a b c : ℕ} {s1 s2 t1 t2 : Bool}
    (h1 : (a + (if s1 then 2 else 0)) % 4 = (b + (if t1 then 2 else 0)) % 4)
    (h2 : (b + (if s2 then 2 else 0)) % 4 = (c + (if t2 then 2 else 0)) % 4) :
    (a + (if xor s1 s2 then 2 else 0)) % 4 = (c + (if xor t1 t2 then 2 else 0)) % 4 := by
  cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
    omega

lemma mod4_add2_symm {a b : ℕ} {s t : Bool}
    (h : (a + (if s then 2 else 0)) % 4 = (b + (if t then 2 else 0)) % 4) :
    (b + (if s then 2 else 0)) % 4 = (a + (if t then 2 else 0)) % 4 := by
  cases s <;> cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

lemma mod4_add2_sum {p1 p0 q1 q0 : ℕ} {sa sx sax sq : Bool}
    (h1 : (p1 + (if xor sa sx then 2 else 0)) % 4 = (p0 + (if sax then 2 else 0)) % 4)
    (h2 : (q1 + (if sq then 2 else 0)) % 4 = (q0 + (if sx then 2 else 0)) % 4) :
    ((p1 + q1) % 4 + (if xor sa sq then 2 else 0)) % 4 = ((p0 + q0) % 4 + (if sax then 2 else 0)) % 4 := by
  cases sa <;> cases sx <;> cases sax <;> cases sq <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
    omega

lemma perm64_aut (g : Clifford3) :
    (∀ a b : Fin 64, perm64 g (pauliXor a b) = pauliXor (perm64 g a) (perm64 g b)) ∧
    (∀ a b : Fin 64, sympIP (perm64 g a) (perm64 g b) = sympIP a b) ∧
    (∀ a b : Fin 64,
      (pauliPhaseNat (perm64 g a).1 (perm64 g b).1 + (if xor (sgn64 g a) (sgn64 g b) then 2 else 0)) % 4 =
      (pauliPhaseNat a.1 b.1 + (if sgn64 g (pauliXor a b) then 2 else 0)) % 4) := by
  have hmem : ∀ h (hh : h ∈ Clifford3),
      let g : Clifford3 := ⟨h, hh⟩
      (∀ a b : Fin 64, perm64 g (pauliXor a b) = pauliXor (perm64 g a) (perm64 g b)) ∧
      (∀ a b : Fin 64, sympIP (perm64 g a) (perm64 g b) = sympIP a b) ∧
      (∀ a b : Fin 64,
        (pauliPhaseNat (perm64 g a).1 (perm64 g b).1 + (if xor (sgn64 g a) (sgn64 g b) then 2 else 0)) % 4 =
        (pauliPhaseNat a.1 b.1 + (if sgn64 g (pauliXor a b) then 2 else 0)) % 4) := by
    intro h hh
    refine Subgroup.closure_induction
      (p := fun h hh =>
        let g : Clifford3 := ⟨h, hh⟩
        (∀ a b : Fin 64, perm64 g (pauliXor a b) = pauliXor (perm64 g a) (perm64 g b)) ∧
        (∀ a b : Fin 64, sympIP (perm64 g a) (perm64 g b) = sympIP a b) ∧
        (∀ a b : Fin 64,
          (pauliPhaseNat (perm64 g a).1 (perm64 g b).1 + (if xor (sgn64 g a) (sgn64 g b) then 2 else 0)) % 4 =
          (pauliPhaseNat a.1 b.1 + (if sgn64 g (pauliXor a b) then 2 else 0)) % 4))
      ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨r, rfl⟩
      have hpa := checkGenPauliAut_all r
      have hph := checkGenPhaseHom_all r
      refine ⟨?_, ?_, ?_⟩
      · intro a b
        have h1 := allRangePow2_spec 6 0 64 _ hpa a.1 (Nat.zero_le _) a.2 (by omega)
        have h2 := allRangePow2_spec 6 0 64 _ h1 b.1 (Nat.zero_le _) b.2 (by omega)
        have hlta := genStepNat_lt r a
        have hltb := genStepNat_lt r b
        simp only [a.2, b.2, hlta, hltb, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h2
        apply Fin.ext
        change (perm64 (genC3 r) (pauliXor a b)).1 = (pauliXor (perm64 (genC3 r) a) (perm64 (genC3 r) b)).1
        have hrhs : (pauliXor (perm64 (genC3 r) a) (perm64 (genC3 r) b)).1 =
            (pauliXor ⟨(genStepNat r.1 a.1).1, hlta⟩ ⟨(genStepNat r.1 b.1).1, hltb⟩).1 := by
          rw [pauliXor_val, pauliXor_val, perm64_genC3, perm64_genC3]
        rw [perm64_genC3, hrhs, h2.1]
      · intro a b
        have h1 := allRangePow2_spec 6 0 64 _ hpa a.1 (Nat.zero_le _) a.2 (by omega)
        have h2 := allRangePow2_spec 6 0 64 _ h1 b.1 (Nat.zero_le _) b.2 (by omega)
        have hlta := genStepNat_lt r a
        have hltb := genStepNat_lt r b
        simp only [a.2, b.2, hlta, hltb, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h2
        have hfa : perm64 (genC3 r) a = ⟨(genStepNat r.1 a.1).1, hlta⟩ := Fin.ext (perm64_genC3 r a)
        have hfb : perm64 (genC3 r) b = ⟨(genStepNat r.1 b.1).1, hltb⟩ := Fin.ext (perm64_genC3 r b)
        change sympIP (perm64 (genC3 r) a) (perm64 (genC3 r) b) = sympIP a b
        rw [hfa, hfb]; exact h2.2
      · intro a b
        have h1 := allRangePow2_spec 6 0 64 _ hph a.1 (Nat.zero_le _) a.2 (by omega)
        have h2 := allRangePow2_spec 6 0 64 _ h1 b.1 (Nat.zero_le _) b.2 (by omega)
        have hta := genStepTab_eq r a
        have htb := genStepTab_eq r b
        have htab := genStepTab_eq r (pauliXor a b)
        rw [pauliXor_val] at htab
        dsimp only at h2
        rw [hta, htb, htab] at h2
        simp only [beq_iff_eq] at h2
        change (pauliPhaseNat (perm64 (genC3 r) a).1 (perm64 (genC3 r) b).1 +
          (if xor (sgn64 (genC3 r) a) (sgn64 (genC3 r) b) then 2 else 0)) % 4 =
          (pauliPhaseNat a.1 b.1 + (if sgn64 (genC3 r) (pauliXor a b) then 2 else 0)) % 4
        rw [perm64_genC3, perm64_genC3, sgn64_genC3, sgn64_genC3, sgn64_genC3, pauliXor_val]
        exact h2
    · refine ⟨?_, ?_, ?_⟩
      · intro a b; change perm64 1 (pauliXor a b) = pauliXor (perm64 1 a) (perm64 1 b); simp [perm64_one]
      · intro a b; change sympIP (perm64 1 a) (perm64 1 b) = sympIP a b; simp [perm64_one]
      · intro a b
        change (pauliPhaseNat (perm64 1 a).1 (perm64 1 b).1 + (if xor (sgn64 1 a) (sgn64 1 b) then 2 else 0)) % 4 =
          (pauliPhaseNat a.1 b.1 + (if sgn64 1 (pauliXor a b) then 2 else 0)) % 4
        simp [perm64_one, sgn64_one]
    · intro g1 g2 hg1 hg2 ih1 ih2
      let u1 : Clifford3 := ⟨g1, hg1⟩
      let u2 : Clifford3 := ⟨g2, hg2⟩
      refine ⟨?_, ?_, ?_⟩
      · intro a b
        change perm64 (u1 * u2) (pauliXor a b) = pauliXor (perm64 (u1 * u2) a) (perm64 (u1 * u2) b)
        rw [perm64_mul, perm64_mul, perm64_mul, ih2.1 a b, ih1.1]
      · intro a b
        change sympIP (perm64 (u1 * u2) a) (perm64 (u1 * u2) b) = sympIP a b
        rw [perm64_mul, perm64_mul, ih1.2.1, ih2.2.1]
      · intro a b
        change (pauliPhaseNat (perm64 (u1 * u2) a).1 (perm64 (u1 * u2) b).1 +
          (if xor (sgn64 (u1 * u2) a) (sgn64 (u1 * u2) b) then 2 else 0)) % 4 =
          (pauliPhaseNat a.1 b.1 + (if sgn64 (u1 * u2) (pauliXor a b) then 2 else 0)) % 4
        rw [perm64_mul, perm64_mul, sgn64_mul, sgn64_mul, sgn64_mul]
        have h1 := ih1.2.2 (perm64 u2 a) (perm64 u2 b)
        have h2 := ih2.2.2 a b
        rw [← ih2.1 a b] at h1
        have ht := mod4_add2_trans h1 h2
        have hx1 : xor (xor (sgn64 u2 a) (sgn64 u1 (perm64 u2 a))) (xor (sgn64 u2 b) (sgn64 u1 (perm64 u2 b))) =
            xor (xor (sgn64 u1 (perm64 u2 a)) (sgn64 u1 (perm64 u2 b))) (xor (sgn64 u2 a) (sgn64 u2 b)) := by
          cases sgn64 u2 a <;> cases sgn64 u1 (perm64 u2 a) <;> cases sgn64 u2 b <;> cases sgn64 u1 (perm64 u2 b) <;> rfl
        have hx2 : xor (sgn64 u2 (pauliXor a b)) (sgn64 u1 (perm64 u2 (pauliXor a b))) =
            xor (sgn64 u1 (perm64 u2 (pauliXor a b))) (sgn64 u2 (pauliXor a b)) :=
          Bool.xor_comm _ _
        rw [hx1, hx2]; exact ht
    · intro g1 hg1 ih1
      let u1 : Clifford3 := ⟨g1, hg1⟩
      refine ⟨?_, ?_, ?_⟩
      · intro a b
        change perm64 u1⁻¹ (pauliXor a b) = pauliXor (perm64 u1⁻¹ a) (perm64 u1⁻¹ b)
        apply perm64_injective u1
        rw [perm64_apply_inv, ih1.1, perm64_apply_inv, perm64_apply_inv]
      · intro a b
        change sympIP (perm64 u1⁻¹ a) (perm64 u1⁻¹ b) = sympIP a b
        rw [← ih1.2.1 (perm64 u1⁻¹ a) (perm64 u1⁻¹ b), perm64_apply_inv, perm64_apply_inv]
      · intro a b
        change (pauliPhaseNat (perm64 u1⁻¹ a).1 (perm64 u1⁻¹ b).1 +
          (if xor (sgn64 u1⁻¹ a) (sgn64 u1⁻¹ b) then 2 else 0)) % 4 =
          (pauliPhaseNat a.1 b.1 + (if sgn64 u1⁻¹ (pauliXor a b) then 2 else 0)) % 4
        have hxor : pauliXor (perm64 u1⁻¹ a) (perm64 u1⁻¹ b) = perm64 u1⁻¹ (pauliXor a b) := by
          apply perm64_injective u1
          rw [ih1.1, perm64_apply_inv, perm64_apply_inv, perm64_apply_inv]
        have h1 := ih1.2.2 (perm64 u1⁻¹ a) (perm64 u1⁻¹ b)
        rw [perm64_apply_inv, perm64_apply_inv, hxor, sgn64_inv_eq, sgn64_inv_eq, sgn64_inv_eq] at h1
        exact mod4_add2_symm h1
  exact hmem g.1 g.2

lemma perm64_xor (g : Clifford3) (a b : Fin 64) :
    perm64 g (pauliXor a b) = pauliXor (perm64 g a) (perm64 g b) :=
  (perm64_aut g).1 a b

lemma perm64_sympIP (g : Clifford3) (a b : Fin 64) :
    sympIP (perm64 g a) (perm64 g b) = sympIP a b :=
  (perm64_aut g).2.1 a b

lemma perm64_pauliPhaseNat (g : Clifford3) (a b : Fin 64) :
    (pauliPhaseNat (perm64 g a).1 (perm64 g b).1 + (if xor (sgn64 g a) (sgn64 g b) then 2 else 0)) % 4 =
    (pauliPhaseNat a.1 b.1 + (if sgn64 g (pauliXor a b) then 2 else 0)) % 4 :=
  (perm64_aut g).2.2 a b

/-! ## Part 2: `listSgn`, `listPhaseNat`, & Local Phase Sign-Consistency -/

def listSgn (g : Clifford3) : List (Fin 63) → Bool
  | [] => false
  | a :: as => xor (sgnBoolOf g.1 a) (listSgn g as)

lemma listSgn_perm (g : Clifford3) {l₁ l₂ : List (Fin 63)} (h : l₁.Perm l₂) :
    listSgn g l₁ = listSgn g l₂ := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [listSgn, ih]
  | swap a b l =>
    simp only [listSgn]
    cases sgnBoolOf g.1 a <;> cases sgnBoolOf g.1 b <;> cases listSgn g l <;> rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma listSgn_append (g : Clifford3) (l₁ l₂ : List (Fin 63)) :
    listSgn g (l₁ ++ l₂) = xor (listSgn g l₁) (listSgn g l₂) := by
  induction l₁ with
  | nil => simp [listSgn]
  | cons a as ih => simp only [List.cons_append, listSgn, ih, Bool.xor_assoc]

lemma listSgn_one (l : List (Fin 63)) : listSgn 1 l = false := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [listSgn, sgnBoolOf, ih]

lemma listSgn_mul (g h : Clifford3) (l : List (Fin 63)) :
    listSgn (g * h) l = xor (listSgn h l) (listSgn g (l.map (permEquiv h))) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [listSgn, List.map_cons, sgnBoolOf_mul, ih]
    have hp : permEquiv h a = permOf h.1 a := rfl
    rw [hp]
    cases sgnBoolOf h.1 a <;> cases sgnBoolOf g.1 (permOf h.1 a) <;>
      cases listSgn h as <;> cases listSgn g (as.map (permEquiv h)) <;> rfl

lemma evalMon_actC3 (g : Clifford3) (m : List (Fin 63)) (x : Fin 63 → ℝ) :
    evalMon m (actC3 g x) = sgnReal (listSgn g m) * evalMon (m.map (permEquiv g)) x := by
  induction m with
  | nil => simp [evalMon, listSgn, sgnReal]
  | cons a as ih =>
    simp only [evalMon_cons, List.map_cons, listSgn, sgnReal_xor, actC3]
    have hp : permEquiv g a = permOf g.1 a := rfl
    rw [ih, hp]; ring

lemma applyWordMon_eq_listSgn (w : List (Fin 12)) (m : List (Fin 63)) :
    (applyWordMon w m).1 = listSgn (wordToC3 w) m ∧
    (applyWordMon w m).2.Perm (m.map (permEquiv (wordToC3 w))) := by
  have hraw : ∀ l : List (Fin 63),
      (applyWordMonRaw w l).1 = listSgn (wordToC3 w) l ∧
      (applyWordMonRaw w l).2 = l.map (permEquiv (wordToC3 w)) := by
    intro l
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons a as ih =>
      simp only [applyWordMonRaw, listSgn, List.map_cons]
      have hp := permOf_wordToC3 w a
      have hp1 : (applyWord63 w a).1 = permEquiv (wordToC3 w) a := (congr_arg Prod.fst hp).symm
      have hp2 : (applyWord63 w a).2 = sgnBoolOf (wordToC3 w).1 a := (congr_arg Prod.snd hp).symm
      exact ⟨by rw [hp2, ih.1], by rw [hp1, ih.2]⟩
  have h0 := hraw m
  exact ⟨h0.1, by simp only [applyWordMon]; rw [← h0.2]; exact sortFin63_perm _⟩

def listPhaseNat : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | a :: as =>
    match listPhaseNat as with
    | (ph, tx) => ((pauliPhaseNat a tx + ph) % 4, a ^^^ tx)

lemma monXor_cons_val (a : Fin 63) (as : List (Fin 63)) :
    (monXor (a :: as)).1 = (a.1 + 1) ^^^ (monXor as).1 := by
  have h := monXor_append [a] as
  have h1 : (monXor [a]).1 = a.1 + 1 := by
    unfold monXor; simp only [List.foldl_cons, List.foldl_nil, pauliXor_val]
    change 0 ^^^ (a.1 + 1) = a.1 + 1; exact Nat.zero_xor _
  simpa [h1] using h

lemma listPhaseNat_xor (l : List (Fin 63)) :
    (listPhaseNat (l.map fun a => a.1 + 1)).2 = (monXor l).1 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, listPhaseNat, monXor_cons_val]
    rw [← ih]

lemma monXor_map (g : Clifford3) (l : List (Fin 63)) :
    monXor (l.map (permEquiv g)) = perm64 g (monXor l) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    apply Fin.ext
    rw [List.map_cons, monXor_cons_val, ih]
    have h1 : (monXor (a :: as)) = pauliXor a.succ (monXor as) := by
      apply Fin.ext; rw [monXor_cons_val, pauliXor_val]; rfl
    rw [h1, perm64_xor, pauliXor_val, perm64_succ]
    rfl

lemma listPhaseNat_map (g : Clifford3) (l : List (Fin 63)) :
    ((listPhaseNat ((l.map (permEquiv g)).map fun a => a.1 + 1)).1 + (if listSgn g l then 2 else 0)) % 4 =
    ((listPhaseNat (l.map fun a => a.1 + 1)).1 + (if sgn64 g (monXor l) then 2 else 0)) % 4 := by
  induction l with
  | nil => simp [listPhaseNat, listSgn, monXor, sgn64]
  | cons a as ih =>
    simp only [List.map_cons, listPhaseNat, listSgn]
    have htx1 : (listPhaseNat ((as.map (permEquiv g)).map fun b => b.1 + 1)).2 = (perm64 g (monXor as)).1 := by
      rw [listPhaseNat_xor, monXor_map]
    have htx2 : (listPhaseNat (as.map fun b => b.1 + 1)).2 = (monXor as).1 := listPhaseNat_xor as
    rw [htx1, htx2]
    have hpa : (permEquiv g a).1 + 1 = (perm64 g a.succ).1 := by
      rw [perm64_succ]; rfl
    have hxor : monXor (a :: as) = pauliXor a.succ (monXor as) := by
      apply Fin.ext; rw [monXor_cons_val, pauliXor_val]; rfl
    rw [hpa, hxor]
    have hph := perm64_pauliPhaseNat g a.succ (monXor as)
    rw [sgn64_succ] at hph
    have h_a : a.1 + 1 = a.succ.1 := rfl
    rw [h_a]
    exact mod4_add2_sum hph ih

def insertEverywhere (a : ℕ) : List ℕ → List (List ℕ)
  | [] => [[a]]
  | b :: bs => (a :: b :: bs) :: (insertEverywhere a bs).map (b :: ·)

def allPerms : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: as => (allPerms as).flatMap (insertEverywhere a)

def dedupListNat : List (List ℕ) → List (List ℕ)
  | [] => []
  | x :: xs => if xs.contains x then dedupListNat xs else x :: dedupListNat xs

lemma mem_insertEverywhere_append (a : ℕ) : ∀ (p1 p2 : List ℕ),
    p1 ++ a :: p2 ∈ insertEverywhere a (p1 ++ p2) := by
  intro p1
  induction p1 with
  | nil =>
    intro p2
    cases p2 <;> simp [insertEverywhere]
  | cons b bs ih =>
    intro p2
    simp only [List.cons_append, insertEverywhere, List.mem_cons, List.mem_map]
    right
    exact ⟨bs ++ a :: p2, ih p2, rfl⟩

lemma mem_allPerms_of_perm : ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → l₁ ∈ allPerms l₂ := by
  intro l₁ l₂
  induction l₂ generalizing l₁ with
  | nil =>
    intro h
    rw [List.perm_nil.mp h]; simp [allPerms]
  | cons a as ih =>
    intro h
    have ha : a ∈ l₁ := h.mem_iff.mpr List.mem_cons_self
    obtain ⟨p1, p2, rfl⟩ := List.append_of_mem ha
    have hperm : (p1 ++ p2).Perm as := by
      have h1 : (a :: (p1 ++ p2)).Perm (p1 ++ a :: p2) := List.perm_middle.symm
      exact (List.perm_cons a).mp (h1.trans h)
    have hmem := ih hperm
    simp only [allPerms, List.mem_flatMap]
    exact ⟨p1 ++ p2, hmem, mem_insertEverywhere_append a p1 p2⟩

lemma mem_dedupListNat_of_mem {x : List ℕ} {l : List (List ℕ)} (h : x ∈ l) :
    x ∈ dedupListNat l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [dedupListNat]
    rcases List.mem_cons.mp h with rfl | hmem
    · by_cases hc : ys.contains x = true
      · simp only [hc, ↓reduceIte]
        exact ih (List.contains_iff_mem.mp hc)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, true_or]
    · split_ifs
      · exact ih hmem
      · exact List.mem_cons_of_mem y (ih hmem)

def localRelMatch (fz : Bool) : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    (if fz then (a == 1) == (b == 1) && (sympNat a 1 == sympNat b 1) else true) &&
    ((as.zip bs).all fun p => (a == p.1) == (b == p.2) && (sympNat a p.1 == sympNat b p.2)) &&
    localRelMatch fz as bs
  | _, _ => false

def localXorMatch (fz : Bool) : List ℕ → List ℕ → ℕ → ℕ → Bool
  | [], [], xa, xb => (xa == 0) == (xb == 0) && (if fz then (xa == 1) == (xb == 1) else true)
  | a :: as, b :: bs, xa, xb =>
    localXorMatch fz as bs xa xb && localXorMatch fz as bs (xa ^^^ a) (xb ^^^ b)
  | _, _, _, _ => false

def forceNatCE {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with | 0 => k 0 | m + 1 => k (m + 1)

lemma forceNatCE_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNatCE n k = k n := by
  cases n <;> rfl

def forceListNatCE {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: xs, k => forceNatCE x fun x' => forceListNatCE xs fun xs' => k (x' :: xs')

lemma forceListNatCE_eq {α : Type} (l : List ℕ) (k : List ℕ → α) :
    forceListNatCE l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forceListNatCE, forceNatCE_eq, ih]

def forcePairListCE {α : Type} : List (ℕ × ℕ) → (List (ℕ × ℕ) → α) → α
  | [], k => k []
  | (a, b) :: xs, k => forceNatCE a fun a' => forceNatCE b fun b' => forcePairListCE xs fun xs' => k ((a', b') :: xs')

lemma forcePairListCE_eq {α : Type} (l : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → α) :
    forcePairListCE l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a, b⟩
    simp only [forcePairListCE, forceNatCE_eq, ih]

def checkLocalPhase (fz : Bool) (m1 m2 : List ℕ) : Bool :=
  let L := m1 ++ m2
  match listPhaseNat L with
  | (b1, b2) =>
    (b2 == 0) &&
    forceNatCE b1 fun b1' =>
    let ps1 := (dedupListNat (allPerms m1)).filter (fun p1 => localRelMatch fz m1 p1 && localXorMatch fz m1 p1 0 0)
    let ps2 := (dedupListNat (allPerms m2)).filter (fun p2 => localRelMatch fz m2 p2 && localXorMatch fz m2 p2 0 0)
    ps1.all fun p1 =>
      ps2.all fun p2 =>
        let P := p1 ++ p2
        if (listPhaseNat P).1 == b1' then true
        else !(localRelMatch fz L P && localXorMatch fz L P 0 0)

lemma list_zip_map_perm (g : Clifford3) (l : List (Fin 63)) :
    (l.map (fun b => b.1 + 1)).zip ((l.map (permEquiv g)).map (fun b => b.1 + 1)) =
      l.map (fun b => (b.1 + 1, (permEquiv g b).1 + 1)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.zip_cons_cons, ih]

lemma localRelMatch_map (fz : Bool) (g : Clifford3)
    (hfz : fz = true → perm64 g ⟨1, by decide⟩ = ⟨1, by decide⟩) (l : List (Fin 63)) :
    localRelMatch fz (l.map fun a => a.1 + 1) ((l.map (permEquiv g)).map fun a => a.1 + 1) = true := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, localRelMatch, Bool.and_eq_true, ih, and_true]
    constructor
    · cases fz
      · rfl
      · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq]
        have hg1 := hfz rfl
        have ha1 : (a.1 + 1 == 1) = ((permEquiv g a).1 + 1 == 1) := by
          have heq : (a.succ = ⟨1, by decide⟩) ↔ (perm64 g a.succ = ⟨1, by decide⟩) := by
            constructor
            · intro h; rw [h, hg1]
            · intro h; apply perm64_injective g; rw [h, hg1]
          have h1 : (a.1 + 1 == 1) = true ↔ a.succ = ⟨1, by decide⟩ := by
            simp only [beq_iff_eq, Fin.ext_iff, Fin.val_succ]
          have h2 : ((permEquiv g a).1 + 1 == 1) = true ↔ perm64 g a.succ = ⟨1, by decide⟩ := by
            simp only [beq_iff_eq, Fin.ext_iff, perm64_succ, Fin.val_succ, permEquiv, Equiv.coe_fn_mk]
          cases c1 : (a.1 + 1 == 1) <;> cases c2 : ((permEquiv g a).1 + 1 == 1) <;> simp_all
        have hs1 : sympNat (a.1 + 1) 1 = sympNat ((permEquiv g a).1 + 1) 1 := by
          have h1 := sympNat_eq_ite a.succ ⟨1, by decide⟩
          have h2 := sympNat_eq_ite (perm64 g a.succ) (perm64 g ⟨1, by decide⟩)
          rw [perm64_sympIP, hg1, perm64_succ] at h2
          simpa [permEquiv] using h1.trans h2.symm
        exact ⟨ha1, hs1⟩
    · rw [List.all_eq_true]
      intro p hp
      rw [list_zip_map_perm g as, List.mem_map] at hp
      rcases hp with ⟨b, _, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · have heq : (a.1 + 1 = b.1 + 1) ↔ ((permEquiv g a).1 + 1 = (permEquiv g b).1 + 1) := by
          constructor
          · intro h; have : a = b := Fin.ext (by omega); rw [this]
          · intro h
            have : permEquiv g a = permEquiv g b := Fin.ext (by omega)
            have := (permEquiv g).injective this; rw [this]
        cases c1 : (a.1 + 1 == b.1 + 1) <;> cases c2 : ((permEquiv g a).1 + 1 == (permEquiv g b).1 + 1) <;> simp_all
      · have h1 := sympNat_eq_ite a.succ b.succ
        have h2 := sympNat_eq_ite (perm64 g a.succ) (perm64 g b.succ)
        rw [perm64_sympIP, perm64_succ, perm64_succ] at h2
        simpa [permEquiv] using h1.trans h2.symm

lemma localXorMatch_map (fz : Bool) (g : Clifford3)
    (hfz : fz = true → perm64 g ⟨1, by decide⟩ = ⟨1, by decide⟩) :
    ∀ (l : List (Fin 63)) (xa : Fin 64),
      localXorMatch fz (l.map fun a => a.1 + 1) ((l.map (permEquiv g)).map fun a => a.1 + 1)
        xa.1 (perm64 g xa).1 = true := by
  intro l
  induction l with
  | nil =>
    intro xa
    simp only [List.map_nil, localXorMatch, Bool.and_eq_true, beq_iff_eq]
    constructor
    · have hz : (xa.1 = 0) ↔ ((perm64 g xa).1 = 0) := by
        constructor
        · intro h; have : xa = 0 := Fin.ext h; rw [this, perm64_zero]; rfl
        · intro h
          have : perm64 g xa = perm64 g 0 := Fin.ext h
          exact congr_arg Fin.val (perm64_injective g this)
      cases c1 : (xa.1 == 0) <;> cases c2 : ((perm64 g xa).1 == 0) <;> simp_all
    · cases fz
      · rfl
      · simp only [↓reduceIte, beq_iff_eq]
        have hg1 := hfz rfl
        have ho : (xa.1 = 1) ↔ ((perm64 g xa).1 = 1) := by
          constructor
          · intro h; have : xa = ⟨1, by decide⟩ := Fin.ext h; rw [this, hg1]
          · intro h
            have : perm64 g xa = perm64 g ⟨1, by decide⟩ := Fin.ext (by rw [hg1]; exact h)
            exact congr_arg Fin.val (perm64_injective g this)
        cases c1 : (xa.1 == 1) <;> cases c2 : ((perm64 g xa).1 == 1) <;> simp_all
  | cons a as ih =>
    intro xa
    simp only [List.map_cons, localXorMatch, Bool.and_eq_true]
    refine ⟨ih xa, ?_⟩
    have hx := ih (pauliXor xa a.succ)
    have h1 : (pauliXor xa a.succ).1 = xa.1 ^^^ (a.1 + 1) := pauliXor_val xa a.succ
    have h2 : (perm64 g (pauliXor xa a.succ)).1 = (perm64 g xa).1 ^^^ ((permEquiv g a).1 + 1) := by
      rw [perm64_xor, pauliXor_val, perm64_succ]; rfl
    rw [h1, h2] at hx
    exact hx

theorem listSgn_eq_of_checkLocalPhase (fz : Bool) (m1 m2 : List (Fin 63))
    (hchk : checkLocalPhase fz (m1.map fun a => a.1 + 1) (m2.map fun a => a.1 + 1) = true)
    (g : Clifford3) (hfz : fz = true → perm64 g ⟨1, by decide⟩ = ⟨1, by decide⟩)
    (hp1 : (m1.map (permEquiv g)).Perm m1) (hp2 : (m2.map (permEquiv g)).Perm m2) :
    listSgn g m1 = listSgn g m2 := by
  unfold checkLocalPhase at hchk
  dsimp only at hchk
  cases hbase : listPhaseNat ((m1.map fun a => a.1 + 1) ++ (m2.map fun a => a.1 + 1)) with
  | mk b1 b2 =>
    rw [hbase] at hchk
    simp only [forceNatCE_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
    rcases hchk with ⟨hxor0, hall⟩
    let q1 := (m1.map (permEquiv g)).map (fun a => a.1 + 1)
    let q2 := (m2.map (permEquiv g)).map (fun a => a.1 + 1)
    have hq1_mem : q1 ∈ (dedupListNat (allPerms (m1.map fun a => a.1 + 1))).filter
        (fun p1 => localRelMatch fz (m1.map fun a => a.1 + 1) p1 && localXorMatch fz (m1.map fun a => a.1 + 1) p1 0 0) := by
      rw [List.mem_filter]
      refine ⟨mem_dedupListNat_of_mem (mem_allPerms_of_perm (hp1.map _)), ?_⟩
      rw [Bool.and_eq_true]
      have hx := localXorMatch_map fz g hfz m1 0
      rw [perm64_zero] at hx
      exact ⟨localRelMatch_map fz g hfz m1, hx⟩
    have hq2_mem : q2 ∈ (dedupListNat (allPerms (m2.map fun a => a.1 + 1))).filter
        (fun p2 => localRelMatch fz (m2.map fun a => a.1 + 1) p2 && localXorMatch fz (m2.map fun a => a.1 + 1) p2 0 0) := by
      rw [List.mem_filter]
      refine ⟨mem_dedupListNat_of_mem (mem_allPerms_of_perm (hp2.map _)), ?_⟩
      rw [Bool.and_eq_true]
      have hx := localXorMatch_map fz g hfz m2 0
      rw [perm64_zero] at hx
      exact ⟨localRelMatch_map fz g hfz m2, hx⟩
    have hmatch := hall q1 hq1_mem q2 hq2_mem
    have hrel : localRelMatch fz ((m1.map fun a => a.1 + 1) ++ (m2.map fun a => a.1 + 1)) (q1 ++ q2) = true := by
      have := localRelMatch_map fz g hfz (m1 ++ m2)
      simpa [q1, q2, List.map_append] using this
    have hxm : localXorMatch fz ((m1.map fun a => a.1 + 1) ++ (m2.map fun a => a.1 + 1)) (q1 ++ q2) 0 0 = true := by
      have := localXorMatch_map fz g hfz (m1 ++ m2) 0
      rw [perm64_zero] at this
      simpa [q1, q2, List.map_append] using this
    have hmatch' : (listPhaseNat (q1 ++ q2)).1 = b1 := by
      simpa [hrel, hxm] using hmatch
    have hph := listPhaseNat_map g (m1 ++ m2)
    have hmon0 : monXor (m1 ++ m2) = 0 := by
      apply Fin.ext
      rw [← listPhaseNat_xor (m1 ++ m2), List.map_append, hbase]
      exact hxor0
    rw [hmon0, sgn64_zero, listSgn_append] at hph
    simp only [List.map_append] at hph
    change ((listPhaseNat (q1 ++ q2)).1 + (if xor (listSgn g m1) (listSgn g m2) then 2 else 0)) % 4 =
      ((listPhaseNat ((m1.map fun a => a.1 + 1) ++ (m2.map fun a => a.1 + 1))).1 + 0) % 4 at hph
    rw [hbase, hmatch', Nat.add_zero] at hph
    cases h1 : listSgn g m1 <;> cases h2 : listSgn g m2 <;> simp_all <;> omega

/-! ## Part 3: Sort-Free `pairSigNat` & `Clifford3`/`Stab1` Invariance -/

def eprofNat (fz : Bool) (m1 m2 : List ℕ) (x : ℕ) : ℕ :=
  let c1 := m1.countP (fun y => y == x)
  let c2 := m2.countP (fun y => y == x)
  let ac1 := m1.countP (fun y => sympNat x y == 1)
  let ac2 := m2.countP (fun y => sympNat x y == 1)
  let x1 := (m1.map fun y => m1.countP (fun z => (y ^^^ z) == x)).sum
  let x2 := (m2.map fun y => m2.countP (fun z => (y ^^^ z) == x)).sum
  let x12 := (m1.map fun y => m2.countP (fun z => (y ^^^ z) == x)).sum
  let f1 := if fz && (x == 1) then 1 else 0
  let f2 := if fz && (sympNat x 1 == 1) then 1 else 0
  let p1 := if fz then m1.countP (fun y => (x ^^^ y) == 1) else 0
  let p2 := if fz then m2.countP (fun y => (x ^^^ y) == 1) else 0
  let y1 := if fz then (m1.map fun y => m1.countP (fun z => (y ^^^ z) == (x ^^^ 1))).sum else 0
  let y2 := if fz then (m2.map fun y => m2.countP (fun z => (y ^^^ z) == (x ^^^ 1))).sum else 0
  let y12 := if fz then (m1.map fun y => m2.countP (fun z => (y ^^^ z) == (x ^^^ 1))).sum else 0
  c1 + 5 * c2 + 25 * ac1 + 125 * ac2 + 625 * x1 + 10000 * x2 + 160000 * x12
    + 2560000 * f1 + 5120000 * f2 + 10240000 * p1 + 51200000 * p2
    + 256000000 * y1 + 4096000000 * y2 + 65536000000 * y12

def esumNat (fz : Bool) (m1 m2 la lb : List ℕ) : ℕ :=
  (la.map fun a =>
    let ea := eprofNat fz m1 m2 a % 1000003
    (lb.map fun b =>
      let eb := eprofNat fz m1 m2 b % 1000003
      let tag :=
        (if a == b then 1 else 0)
        + 2 * sympNat a b
        + 4 * (if m1.any (fun c => c == (a ^^^ b)) then 1 else 0)
        + 8 * (if m2.any (fun c => c == (a ^^^ b)) then 1 else 0)
        + 16 * (if fz && ((a ^^^ b) == 1) then 1 else 0)
        + 32 * (if fz && m1.any (fun c => c == (a ^^^ b ^^^ 1)) then 1 else 0)
        + 64 * (if fz && m2.any (fun c => c == (a ^^^ b ^^^ 1)) then 1 else 0)
      (tag + 1) * (ea * eb + ea * 131 + eb * 17 + 3)).sum).sum

def subsXorNat : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | a :: as =>
    let rest := subsXorNat as
    rest ++ rest.map (fun p => (p.1 ^^^ a, p.2 + 1))

def pairSigNat (fz : Bool) (m1 m2 : List ℕ) : ℕ :=
  let s1 := (m1.map (eprofNat fz m1 m2)).sum
  let s1q := (m1.map fun x => let e := eprofNat fz m1 m2 x % 1000003; e * e).sum
  let s2 := (m2.map (eprofNat fz m1 m2)).sum
  let s2q := (m2.map fun x => let e := eprofNat fz m1 m2 x % 1000003; e * e).sum
  let s1s := subsXorNat m1
  let s2s := subsXorNat m2
  let z0 := (s1s.map fun p1 => (s2s.map fun p2 => if (p1.1 ^^^ p2.1) == 0 then 2 ^ (3 * p1.2 + 15 * p2.2) else 0).sum).sum
  let z1 := if fz then (s1s.map fun p1 => (s2s.map fun p2 => if (p1.1 ^^^ p2.1) == 1 then 2 ^ (3 * p1.2 + 15 * p2.2) else 0).sum).sum else 0
  m1.length + 8 * m2.length
    + 64 * s1 + 1000000007 * s1q
    + 1000000009 * s2 + 1000000021 * s2q
    + 1000000033 * esumNat fz m1 m2 m1 m1
    + 1000000087 * esumNat fz m1 m2 m2 m2
    + 1000000093 * esumNat fz m1 m2 m1 m2
    + 1000000097 * z0
    + 1000000103 * z1

def mapEprof (fz : Bool) (m1 m2 : List ℕ) : List ℕ → List (ℕ × ℕ × ℕ)
  | [] => []
  | x :: xs =>
    forceNatCE (eprofNat fz m1 m2 x) fun e =>
    forceNatCE (e % 1000003) fun em =>
    (x, e, em) :: mapEprof fz m1 m2 xs

lemma mapEprof_eq (fz : Bool) (m1 m2 : List ℕ) (l : List ℕ) :
    mapEprof fz m1 m2 l = l.map (fun x => (x, eprofNat fz m1 m2 x, eprofNat fz m1 m2 x % 1000003)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [mapEprof, forceNatCE_eq, List.map_cons, ih]

def forceTripleList {α : Type} : List (ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → α) → α
  | [], k => k []
  | (a, e, em) :: xs, k =>
    forceNatCE a fun a' => forceNatCE e fun e' => forceNatCE em fun em' =>
    forceTripleList xs fun xs' => k ((a', e', em') :: xs')

lemma forceTripleList_eq {α : Type} (l : List (ℕ × ℕ × ℕ)) (k : List (ℕ × ℕ × ℕ) → α) :
    forceTripleList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a, e, em⟩
    simp only [forceTripleList, forceNatCE_eq, ih]

def esumNatFast (fz : Bool) (m1 m2 : List ℕ) (la lb : List (ℕ × ℕ × ℕ)) : ℕ :=
  (la.map fun pa =>
    let a := pa.1; let ea := pa.2.2
    (lb.map fun pb =>
      let b := pb.1; let eb := pb.2.2
      forceNatCE (a ^^^ b) fun ab =>
      let tag :=
        (if a == b then 1 else 0)
        + 2 * sympNat a b
        + 4 * (if m1.any (fun c => c == ab) then 1 else 0)
        + 8 * (if m2.any (fun c => c == ab) then 1 else 0)
        + 16 * (if fz && (ab == 1) then 1 else 0)
        + 32 * (if fz && m1.any (fun c => c == (ab ^^^ 1)) then 1 else 0)
        + 64 * (if fz && m2.any (fun c => c == (ab ^^^ 1)) then 1 else 0)
      (tag + 1) * (ea * eb + ea * 131 + eb * 17 + 3)).sum).sum

lemma esumNatFast_eq (fz : Bool) (m1 m2 la lb : List ℕ) :
    esumNatFast fz m1 m2 (mapEprof fz m1 m2 la) (mapEprof fz m1 m2 lb) = esumNat fz m1 m2 la lb := by
  rw [mapEprof_eq, mapEprof_eq]
  unfold esumNatFast esumNat
  simp only [List.map_map, Function.comp_def, forceNatCE_eq]

def pairSigNatFast (fz : Bool) (m1 m2 : List ℕ) : ℕ :=
  forceTripleList (mapEprof fz m1 m2 m1) fun ep1 =>
  forceTripleList (mapEprof fz m1 m2 m2) fun ep2 =>
  forcePairListCE (subsXorNat m1) fun s1s =>
  forcePairListCE (subsXorNat m2) fun s2s =>
  let s1 := (ep1.map fun p => p.2.1).sum
  let s1q := (ep1.map fun p => p.2.2 * p.2.2).sum
  let s2 := (ep2.map fun p => p.2.1).sum
  let s2q := (ep2.map fun p => p.2.2 * p.2.2).sum
  let z0 := (s1s.map fun p1 => (s2s.map fun p2 => if (p1.1 ^^^ p2.1) == 0 then 2 ^ (3 * p1.2 + 15 * p2.2) else 0).sum).sum
  let z1 := if fz then (s1s.map fun p1 => (s2s.map fun p2 => if (p1.1 ^^^ p2.1) == 1 then 2 ^ (3 * p1.2 + 15 * p2.2) else 0).sum).sum else 0
  m1.length + 8 * m2.length
    + 64 * s1 + 1000000007 * s1q
    + 1000000009 * s2 + 1000000021 * s2q
    + 1000000033 * esumNatFast fz m1 m2 ep1 ep1
    + 1000000087 * esumNatFast fz m1 m2 ep2 ep2
    + 1000000093 * esumNatFast fz m1 m2 ep1 ep2
    + 1000000097 * z0
    + 1000000103 * z1

lemma pairSigNatFast_eq (fz : Bool) (m1 m2 : List ℕ) :
    pairSigNatFast fz m1 m2 = pairSigNat fz m1 m2 := by
  unfold pairSigNatFast
  simp only [forceTripleList_eq, forcePairListCE_eq, esumNatFast_eq]
  rw [mapEprof_eq, mapEprof_eq]
  unfold pairSigNat
  simp only [List.map_map, Function.comp_def]

lemma subsXorNat_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    (subsXorNat l₁).Perm (subsXorNat l₂) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons a _ ih =>
    simp only [subsXorNat]
    exact ih.append (ih.map _)
  | swap a b l =>
    simp only [subsXorNat, List.map_append, List.map_map, List.append_assoc]
    have hf : ((fun p : ℕ × ℕ => (p.1 ^^^ a, p.2 + 1)) ∘ (fun p : ℕ × ℕ => (p.1 ^^^ b, p.2 + 1))) =
              ((fun p : ℕ × ℕ => (p.1 ^^^ b, p.2 + 1)) ∘ (fun p : ℕ × ℕ => (p.1 ^^^ a, p.2 + 1))) := by
      funext ⟨x, k⟩; simp only [Function.comp_apply, Prod.mk.injEq, and_true]
      rw [Nat.xor_assoc, Nat.xor_comm b a, ← Nat.xor_assoc]
    rw [hf]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma eprofNat_perm (fz : Bool) {m1 m1' m2 m2' : List ℕ} (h1 : m1.Perm m1') (h2 : m2.Perm m2') (x : ℕ) :
    eprofNat fz m1 m2 x = eprofNat fz m1' m2' x := by
  unfold eprofNat
  have hc1 : ∀ p, m1.countP p = m1'.countP p := fun p => h1.countP_eq p
  have hc2 : ∀ p, m2.countP p = m2'.countP p := fun p => h2.countP_eq p
  have hs1 : ∀ f : ℕ → ℕ, (m1.map f).sum = (m1'.map f).sum := fun f => (h1.map f).sum_eq
  have hs2 : ∀ f : ℕ → ℕ, (m2.map f).sum = (m2'.map f).sum := fun f => (h2.map f).sum_eq
  simp only [hc1, hc2, hs1, hs2]

lemma esumNat_perm (fz : Bool) {m1 m1' m2 m2' la la' lb lb' : List ℕ}
    (h1 : m1.Perm m1') (h2 : m2.Perm m2') (ha : la.Perm la') (hb : lb.Perm lb') :
    esumNat fz m1 m2 la lb = esumNat fz m1' m2' la' lb' := by
  unfold esumNat
  have he : ∀ x, eprofNat fz m1 m2 x = eprofNat fz m1' m2' x := eprofNat_perm fz h1 h2
  have ha1 : ∀ p, m1.any p = m1'.any p := fun p => h1.any_eq
  have ha2 : ∀ p, m2.any p = m2'.any p := fun p => h2.any_eq
  simp_rw [he, ha1, ha2]
  have hinner : ∀ a, (lb.map fun b =>
      let eb := eprofNat fz m1' m2' b % 1000003
      let tag := (if a == b then 1 else 0) + 2 * sympNat a b +
        4 * (if m1'.any (fun c => c == (a ^^^ b)) then 1 else 0) +
        8 * (if m2'.any (fun c => c == (a ^^^ b)) then 1 else 0) +
        16 * (if fz && ((a ^^^ b) == 1) then 1 else 0) +
        32 * (if fz && m1'.any (fun c => c == (a ^^^ b ^^^ 1)) then 1 else 0) +
        64 * (if fz && m2'.any (fun c => c == (a ^^^ b ^^^ 1)) then 1 else 0)
      (tag + 1) * (eprofNat fz m1' m2' a % 1000003 * eb + eprofNat fz m1' m2' a % 1000003 * 131 + eb * 17 + 3)).sum =
    (lb'.map fun b =>
      let eb := eprofNat fz m1' m2' b % 1000003
      let tag := (if a == b then 1 else 0) + 2 * sympNat a b +
        4 * (if m1'.any (fun c => c == (a ^^^ b)) then 1 else 0) +
        8 * (if m2'.any (fun c => c == (a ^^^ b)) then 1 else 0) +
        16 * (if fz && ((a ^^^ b) == 1) then 1 else 0) +
        32 * (if fz && m1'.any (fun c => c == (a ^^^ b ^^^ 1)) then 1 else 0) +
        64 * (if fz && m2'.any (fun c => c == (a ^^^ b ^^^ 1)) then 1 else 0)
      (tag + 1) * (eprofNat fz m1' m2' a % 1000003 * eb + eprofNat fz m1' m2' a % 1000003 * 131 + eb * 17 + 3)).sum :=
    fun a => (hb.map _).sum_eq
  simp_rw [hinner]
  exact (ha.map _).sum_eq

lemma pairSigNat_perm (fz : Bool) {m1 m1' m2 m2' : List ℕ} (h1 : m1.Perm m1') (h2 : m2.Perm m2') :
    pairSigNat fz m1 m2 = pairSigNat fz m1' m2' := by
  unfold pairSigNat
  have he : eprofNat fz m1 m2 = eprofNat fz m1' m2' := funext (eprofNat_perm fz h1 h2)
  have hs1 := subsXorNat_perm h1
  have hs2 := subsXorNat_perm h2
  have hsum2 : ∀ (c : ℕ),
      ((subsXorNat m1).map fun p1 => ((subsXorNat m2).map fun p2 => if (p1.1 ^^^ p2.1) == c then 2 ^ (3 * p1.2 + 15 * p2.2) else 0).sum).sum =
      ((subsXorNat m1').map fun p1 => ((subsXorNat m2').map fun p2 => if (p1.1 ^^^ p2.1) == c then 2 ^ (3 * p1.2 + 15 * p2.2) else 0).sum).sum := by
    intro c
    have hin : ∀ p1 : ℕ × ℕ,
        ((subsXorNat m2).map fun p2 => if (p1.1 ^^^ p2.1) == c then 2 ^ (3 * p1.2 + 15 * p2.2) else 0).sum =
        ((subsXorNat m2').map fun p2 => if (p1.1 ^^^ p2.1) == c then 2 ^ (3 * p1.2 + 15 * p2.2) else 0).sum :=
      fun _ => (hs2.map _).sum_eq
    simp_rw [hin]
    exact (hs1.map _).sum_eq
  dsimp only
  rw [he, h1.length_eq, h2.length_eq,
      (h1.map (eprofNat fz m1' m2')).sum_eq,
      (h2.map (eprofNat fz m1' m2')).sum_eq,
      (h1.map (fun x => let e := eprofNat fz m1' m2' x % 1000003; e * e)).sum_eq,
      (h2.map (fun x => let e := eprofNat fz m1' m2' x % 1000003; e * e)).sum_eq,
      esumNat_perm fz h1 h2 h1 h1, esumNat_perm fz h1 h2 h2 h2, esumNat_perm fz h1 h2 h1 h2,
      hsum2 0, hsum2 1]

lemma perm64_val_eq_iff (g : Clifford3) (a b : Fin 64) :
    ((perm64 g a).1 == (perm64 g b).1) = (a.1 == b.1) := by
  cases h1 : (a.1 == b.1) <;> cases h2 : ((perm64 g a).1 == (perm64 g b).1)
  · rfl
  · exfalso
    have heq := Fin.ext (beq_iff_eq.mp h2)
    have hab := perm64_injective g heq
    rw [hab] at h1; simp at h1
  · exfalso
    have hab := Fin.ext (beq_iff_eq.mp h1)
    rw [hab] at h2; simp at h2
  · rfl

lemma perm64_val_xor (g : Clifford3) (a b : Fin 64) :
    (perm64 g a).1 ^^^ (perm64 g b).1 = (perm64 g (pauliXor a b)).1 := by
  rw [perm64_xor, pauliXor_val]

lemma perm64_sympNat (g : Clifford3) (a b : Fin 64) :
    sympNat (perm64 g a).1 (perm64 g b).1 = sympNat a.1 b.1 := by
  rw [sympNat_eq_ite, sympNat_eq_ite, perm64_sympIP]

def subsXorFin64 : List (Fin 64) → List (Fin 64 × ℕ)
  | [] => [(0, 0)]
  | a :: as =>
    let rest := subsXorFin64 as
    rest ++ rest.map (fun p => (pauliXor p.1 a, p.2 + 1))

lemma subsXorNat_map_val (l : List (Fin 64)) :
    subsXorNat (l.map Fin.val) = (subsXorFin64 l).map (fun p => (p.1.1, p.2)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, subsXorNat, subsXorFin64, List.map_append, List.map_map, ih]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, pauliXor_val]

lemma subsXorFin64_map (g : Clifford3) (l : List (Fin 64)) :
    subsXorFin64 (l.map (perm64 g)) = (subsXorFin64 l).map (fun p => (perm64 g p.1, p.2)) := by
  induction l with
  | nil => simp [subsXorFin64, perm64_zero]
  | cons a as ih =>
    simp only [List.map_cons, subsXorFin64, List.map_append, List.map_map, ih]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, perm64_xor]

lemma list_map_perm64_sum (g : Clifford3) (l : List (Fin 64)) (F G : ℕ → ℕ)
    (h : ∀ x : Fin 64, F (perm64 g x).1 = G x.1) :
    (((l.map (perm64 g)).map Fin.val).map F).sum = ((l.map Fin.val).map G).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.sum_cons, h a, ih]

lemma list_any_perm64 (g : Clifford3) (l : List (Fin 64)) (p q : ℕ → Bool)
    (h : ∀ x : Fin 64, p (perm64 g x).1 = q x.1) :
    ((l.map (perm64 g)).map Fin.val).any p = (l.map Fin.val).any q := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.any_cons, h a, ih]

lemma list_countP_perm64 (g : Clifford3) (l : List (Fin 64)) (p q : ℕ → Bool)
    (h : ∀ x : Fin 64, p (perm64 g x).1 = q x.1) :
    ((l.map (perm64 g)).map Fin.val).countP p = (l.map Fin.val).countP q := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.countP_cons, h a, ih]

lemma eprofNat_act64 (fz : Bool) (g : Clifford3)
    (hfz : fz = true → perm64 g ⟨1, by decide⟩ = ⟨1, by decide⟩)
    (m1 m2 : List (Fin 64)) (x : Fin 64) :
    eprofNat fz ((m1.map (perm64 g)).map Fin.val) ((m2.map (perm64 g)).map Fin.val) (perm64 g x).1 =
    eprofNat fz (m1.map Fin.val) (m2.map Fin.val) x.1 := by
  unfold eprofNat
  have hcp_eq : ∀ (l : List (Fin 64)) (u : Fin 64),
      ((l.map (perm64 g)).map Fin.val).countP (fun y => y == (perm64 g u).1) =
      (l.map Fin.val).countP (fun y => y == u.1) :=
    fun l u => list_countP_perm64 g l _ _ (fun y => perm64_val_eq_iff g y u)
  have hcp_ac : ∀ (l : List (Fin 64)) (u : Fin 64),
      ((l.map (perm64 g)).map Fin.val).countP (fun y => sympNat (perm64 g u).1 y == 1) =
      (l.map Fin.val).countP (fun y => sympNat u.1 y == 1) :=
    fun l u => list_countP_perm64 g l _ _ (fun y => by rw [perm64_sympNat])
  have hsum_x : ∀ (la lb : List (Fin 64)) (u : Fin 64),
      (((la.map (perm64 g)).map Fin.val).map fun y => ((lb.map (perm64 g)).map Fin.val).countP (fun z => (y ^^^ z) == (perm64 g u).1)).sum =
      ((la.map Fin.val).map fun y => (lb.map Fin.val).countP (fun z => (y ^^^ z) == u.1)).sum := by
    intro la lb u
    refine list_map_perm64_sum g la _ _ fun y => list_countP_perm64 g lb _ _ fun z => ?_
    rw [perm64_val_xor, ← pauliXor_val]
    exact perm64_val_eq_iff g (pauliXor y z) u
  have hf1 : (fz && ((perm64 g x).1 == 1)) = (fz && (x.1 == 1)) := by
    cases fz
    · rfl
    · simp only [Bool.true_and]
      have hg1 := hfz rfl
      have := perm64_val_eq_iff g x ⟨1, by decide⟩
      rw [hg1] at this; exact this
  have hf2 : (fz && (sympNat (perm64 g x).1 1 == 1)) = (fz && (sympNat x.1 1 == 1)) := by
    cases fz
    · rfl
    · simp only [Bool.true_and]
      have hg1 := hfz rfl
      have := perm64_sympNat g x ⟨1, by decide⟩
      rw [hg1] at this; exact congr_arg (· == 1) this
  have hp12 : ∀ (l : List (Fin 64)),
      (if fz then ((l.map (perm64 g)).map Fin.val).countP (fun y => ((perm64 g x).1 ^^^ y) == 1) else 0) =
      (if fz then (l.map Fin.val).countP (fun y => (x.1 ^^^ y) == 1) else 0) := by
    intro l; cases fz
    · rfl
    · simp only [↓reduceIte]
      have hg1 := hfz rfl
      refine list_countP_perm64 g l _ _ fun y => ?_
      rw [perm64_val_xor, ← pauliXor_val]
      have := perm64_val_eq_iff g (pauliXor x y) ⟨1, by decide⟩
      rw [hg1] at this; exact this
  have hy12 : ∀ (la lb : List (Fin 64)),
      (if fz then (((la.map (perm64 g)).map Fin.val).map fun y => ((lb.map (perm64 g)).map Fin.val).countP (fun z => (y ^^^ z) == ((perm64 g x).1 ^^^ 1))).sum else 0) =
      (if fz then ((la.map Fin.val).map fun y => (lb.map Fin.val).countP (fun z => (y ^^^ z) == (x.1 ^^^ 1))).sum else 0) := by
    intro la lb; cases fz
    · rfl
    · simp only [↓reduceIte]
      have hg1 := hfz rfl
      refine list_map_perm64_sum g la _ _ fun y => list_countP_perm64 g lb _ _ fun z => ?_
      have hrhs : (perm64 g x).1 ^^^ 1 = (perm64 g (pauliXor x ⟨1, by decide⟩)).1 := by
        rw [perm64_xor, pauliXor_val, hg1]
      have hrhs2 : x.1 ^^^ 1 = (pauliXor x ⟨1, by decide⟩).1 := (pauliXor_val x ⟨1, by decide⟩).symm
      rw [perm64_val_xor, hrhs, hrhs2, ← pauliXor_val]
      exact perm64_val_eq_iff g (pauliXor y z) (pauliXor x ⟨1, by decide⟩)
  simp only [hcp_eq, hcp_ac, hsum_x, hf1, hf2, hp12, hy12]

lemma esumNat_act64 (fz : Bool) (g : Clifford3)
    (hfz : fz = true → perm64 g ⟨1, by decide⟩ = ⟨1, by decide⟩)
    (m1 m2 la lb : List (Fin 64)) :
    esumNat fz ((m1.map (perm64 g)).map Fin.val) ((m2.map (perm64 g)).map Fin.val)
      ((la.map (perm64 g)).map Fin.val) ((lb.map (perm64 g)).map Fin.val) =
    esumNat fz (m1.map Fin.val) (m2.map Fin.val) (la.map Fin.val) (lb.map Fin.val) := by
  unfold esumNat
  refine list_map_perm64_sum g la _ _ fun a => list_map_perm64_sum g lb _ _ fun b => ?_
  have hea := eprofNat_act64 fz g hfz m1 m2 a
  have heb := eprofNat_act64 fz g hfz m1 m2 b
  have hany : ∀ (l : List (Fin 64)) (u : Fin 64),
      ((l.map (perm64 g)).map Fin.val).any (fun c => c == (perm64 g u).1) =
      (l.map Fin.val).any (fun c => c == u.1) :=
    fun l u => list_any_perm64 g l _ _ (fun c => perm64_val_eq_iff g c u)
  have hx1 : (perm64 g a).1 ^^^ (perm64 g b).1 = (perm64 g (pauliXor a b)).1 := perm64_val_xor g a b
  have hx2 : a.1 ^^^ b.1 = (pauliXor a b).1 := (pauliXor_val a b).symm
  have h16 : (fz && (((perm64 g a).1 ^^^ (perm64 g b).1) == 1)) = (fz && ((a.1 ^^^ b.1) == 1)) := by
    cases fz
    · rfl
    · simp only [Bool.true_and, hx1, hx2]
      have hg1 := hfz rfl
      have := perm64_val_eq_iff g (pauliXor a b) ⟨1, by decide⟩
      rw [hg1] at this; exact this
  have h32 : ∀ (l : List (Fin 64)),
      (fz && ((l.map (perm64 g)).map Fin.val).any (fun c => c == ((perm64 g a).1 ^^^ (perm64 g b).1 ^^^ 1))) =
      (fz && (l.map Fin.val).any (fun c => c == (a.1 ^^^ b.1 ^^^ 1))) := by
    intro l; cases fz
    · rfl
    · simp only [Bool.true_and]
      let one64 : Fin 64 := ⟨1, by decide⟩
      have hg1' : (perm64 g one64).1 = 1 := congr_arg Fin.val (hfz rfl)
      have hl : (perm64 g a).1 ^^^ (perm64 g b).1 ^^^ 1 = (perm64 g (pauliXor a (pauliXor b one64))).1 := by
        rw [perm64_xor, pauliXor_val, perm64_xor, pauliXor_val, hg1']; exact Nat.xor_assoc _ _ _
      have hr : a.1 ^^^ b.1 ^^^ 1 = (pauliXor a (pauliXor b one64)).1 := by
        rw [pauliXor_val, pauliXor_val]; exact Nat.xor_assoc _ _ _
      rw [hl, hr]
      exact hany l (pauliXor a (pauliXor b one64))
  have h4 : ((m1.map (perm64 g)).map Fin.val).any (fun c => c == ((perm64 g a).1 ^^^ (perm64 g b).1)) =
      (m1.map Fin.val).any (fun c => c == (a.1 ^^^ b.1)) := by
    rw [hx1, hx2]; exact hany m1 (pauliXor a b)
  have h8 : ((m2.map (perm64 g)).map Fin.val).any (fun c => c == ((perm64 g a).1 ^^^ (perm64 g b).1)) =
      (m2.map Fin.val).any (fun c => c == (a.1 ^^^ b.1)) := by
    rw [hx1, hx2]; exact hany m2 (pauliXor a b)
  dsimp only
  rw [hea, heb, perm64_val_eq_iff, perm64_sympNat, h4, h8, h16, h32 m1, h32 m2]

lemma pairSigNat_act64 (fz : Bool) (g : Clifford3)
    (hfz : fz = true → perm64 g ⟨1, by decide⟩ = ⟨1, by decide⟩)
    (m1 m2 : List (Fin 64)) :
    pairSigNat fz ((m1.map (perm64 g)).map Fin.val) ((m2.map (perm64 g)).map Fin.val) =
    pairSigNat fz (m1.map Fin.val) (m2.map Fin.val) := by
  unfold pairSigNat
  dsimp only
  have hlen1 : ((m1.map (perm64 g)).map Fin.val).length = (m1.map Fin.val).length := by simp
  have hlen2 : ((m2.map (perm64 g)).map Fin.val).length = (m2.map Fin.val).length := by simp
  have hs1 := list_map_perm64_sum g m1
    (eprofNat fz ((m1.map (perm64 g)).map Fin.val) ((m2.map (perm64 g)).map Fin.val))
    (eprofNat fz (m1.map Fin.val) (m2.map Fin.val))
    (eprofNat_act64 fz g hfz m1 m2)
  have hs2 := list_map_perm64_sum g m2
    (eprofNat fz ((m1.map (perm64 g)).map Fin.val) ((m2.map (perm64 g)).map Fin.val))
    (eprofNat fz (m1.map Fin.val) (m2.map Fin.val))
    (eprofNat_act64 fz g hfz m1 m2)
  have hs1q := list_map_perm64_sum g m1
    (fun x => let e := eprofNat fz ((m1.map (perm64 g)).map Fin.val) ((m2.map (perm64 g)).map Fin.val) x % 1000003; e * e)
    (fun x => let e := eprofNat fz (m1.map Fin.val) (m2.map Fin.val) x % 1000003; e * e)
    (fun x => by dsimp only; rw [eprofNat_act64 fz g hfz m1 m2])
  have hs2q := list_map_perm64_sum g m2
    (fun x => let e := eprofNat fz ((m1.map (perm64 g)).map Fin.val) ((m2.map (perm64 g)).map Fin.val) x % 1000003; e * e)
    (fun x => let e := eprofNat fz (m1.map Fin.val) (m2.map Fin.val) x % 1000003; e * e)
    (fun x => by dsimp only; rw [eprofNat_act64 fz g hfz m1 m2])
  have hz : ∀ (c : Fin 64), perm64 g c = c →
      ((subsXorNat ((m1.map (perm64 g)).map Fin.val)).map fun p1 =>
        ((subsXorNat ((m2.map (perm64 g)).map Fin.val)).map fun p2 =>
          if (p1.1 ^^^ p2.1) == c.1 then 2 ^ (3 * p1.2 + 15 * p2.2) else 0).sum).sum =
      ((subsXorNat (m1.map Fin.val)).map fun p1 =>
        ((subsXorNat (m2.map Fin.val)).map fun p2 =>
          if (p1.1 ^^^ p2.1) == c.1 then 2 ^ (3 * p1.2 + 15 * p2.2) else 0).sum).sum := by
    intro c hc
    rw [subsXorNat_map_val, subsXorNat_map_val, subsXorNat_map_val, subsXorNat_map_val,
        subsXorFin64_map, subsXorFin64_map]
    simp only [List.map_map]
    congr 1
    refine List.map_congr_left fun p1 _ => ?_
    simp only [Function.comp_apply]
    congr 1
    refine List.map_congr_left fun p2 _ => ?_
    simp only [Function.comp_apply]
    rw [perm64_val_xor, ← pauliXor_val]
    have := perm64_val_eq_iff g (pauliXor p1.1 p2.1) c
    rw [hc] at this
    rw [this]
  have hz0 : ((subsXorNat ((m1.map (perm64 g)).map Fin.val)).map fun p1 =>
      ((subsXorNat ((m2.map (perm64 g)).map Fin.val)).map fun p2 =>
        if (p1.1 ^^^ p2.1) == 0 then 2 ^ (3 * p1.2 + 15 * p2.2) else 0).sum).sum =
    ((subsXorNat (m1.map Fin.val)).map fun p1 =>
      ((subsXorNat (m2.map Fin.val)).map fun p2 =>
        if (p1.1 ^^^ p2.1) == 0 then 2 ^ (3 * p1.2 + 15 * p2.2) else 0).sum).sum :=
    hz 0 (perm64_zero g)
  have hz1 : (if fz then ((subsXorNat ((m1.map (perm64 g)).map Fin.val)).map fun p1 =>
      ((subsXorNat ((m2.map (perm64 g)).map Fin.val)).map fun p2 =>
        if (p1.1 ^^^ p2.1) == 1 then 2 ^ (3 * p1.2 + 15 * p2.2) else 0).sum).sum else 0) =
    (if fz then ((subsXorNat (m1.map Fin.val)).map fun p1 =>
      ((subsXorNat (m2.map Fin.val)).map fun p2 =>
        if (p1.1 ^^^ p2.1) == 1 then 2 ^ (3 * p1.2 + 15 * p2.2) else 0).sum).sum else 0) := by
    cases fz
    · rfl
    · exact hz ⟨1, by decide⟩ (hfz rfl)
  rw [hlen1, hlen2, hs1, hs2, hs1q, hs2q,
      esumNat_act64 fz g hfz m1 m2 m1 m1,
      esumNat_act64 fz g hfz m1 m2 m2 m2,
      esumNat_act64 fz g hfz m1 m2 m1 m2, hz0, hz1]

theorem pairSigNat_act (fz : Bool) (g : Clifford3)
    (hfz : fz = true → perm64 g ⟨1, by decide⟩ = ⟨1, by decide⟩)
    {m1 m2 m1' m2' : List (Fin 63)}
    (h1 : m1'.Perm (m1.map (permEquiv g))) (h2 : m2'.Perm (m2.map (permEquiv g))) :
    pairSigNat fz (m1'.map fun a => a.1 + 1) (m2'.map fun a => a.1 + 1) =
    pairSigNat fz (m1.map fun a => a.1 + 1) (m2.map fun a => a.1 + 1) := by
  rw [pairSigNat_perm fz (h1.map _) (h2.map _)]
  have hconv : ∀ l : List (Fin 63),
      (l.map (permEquiv g)).map (fun a => a.1 + 1) = ((l.map Fin.succ).map (perm64 g)).map Fin.val := by
    intro l; simp only [List.map_map]; refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, perm64_succ, permEquiv, Equiv.coe_fn_mk, Fin.val_succ]
  have hconv0 : ∀ l : List (Fin 63), l.map (fun a => a.1 + 1) = (l.map Fin.succ).map Fin.val := by
    intro l; simp only [List.map_map]; rfl
  rw [hconv m1, hconv m2, hconv0 m1, hconv0 m2]
  exact pairSigNat_act64 fz g hfz (m1.map Fin.succ) (m2.map Fin.succ)

/-! ## Part 4: Universal `G`-Averaging Commutant Basis `E_raw` -/

lemma SignedPermAction.perm_one {G : Type*} [Group G] {N : ℕ} (act : SignedPermAction G N) (i : Fin N) :
    act.perm 1 i = i := by
  have h := act.perm_mul 1 1 i
  rw [one_mul] at h
  exact (act.perm 1).injective h.symm

lemma SignedPermAction.sgn_one {G : Type*} [Group G] {N : ℕ} (act : SignedPermAction G N) (i : Fin N) :
    act.sgn 1 i = false := by
  have h := act.sgn_mul 1 1 i
  rw [one_mul, act.perm_one] at h
  cases hc : act.sgn 1 i <;> simp_all

lemma SignedPermAction.perm_inv {G : Type*} [Group G] {N : ℕ} (act : SignedPermAction G N) (g : G) (i : Fin N) :
    act.perm g⁻¹ (act.perm g i) = i := by
  rw [← act.perm_mul, inv_mul_cancel, act.perm_one]

lemma SignedPermAction.perm_apply_inv {G : Type*} [Group G] {N : ℕ} (act : SignedPermAction G N) (g : G) (i : Fin N) :
    act.perm g (act.perm g⁻¹ i) = i := by
  rw [← act.perm_mul, mul_inv_cancel, act.perm_one]

lemma SignedPermAction.sgn_inv {G : Type*} [Group G] {N : ℕ} (act : SignedPermAction G N) (g : G) (i : Fin N) :
    act.sgn g⁻¹ (act.perm g i) = act.sgn g i := by
  have h := act.sgn_mul g⁻¹ g i
  rw [inv_mul_cancel, act.sgn_one] at h
  cases h1 : act.sgn g i <;> cases h2 : act.sgn g⁻¹ (act.perm g i) <;> simp_all

noncomputable def E_raw {G : Type*} [Group G] [Fintype G] {N : ℕ}
    (act : SignedPermAction G N) (r u : Fin N) (card : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j =>
    ((card : ℝ) / (Fintype.card G : ℝ)) *
      ∑ g : G, if act.perm g r = i ∧ act.perm g u = j then
        sgnReal (act.sgn g r) * sgnReal (act.sgn g u)
      else 0

lemma E_raw_isEquiv {G : Type*} [Group G] [Fintype G] {N : ℕ}
    (act : SignedPermAction G N) (r u : Fin N) (card : ℕ) :
    IsEquivMat act (E_raw act r u card) := by
  intro h i j
  unfold E_raw
  have hmul : sgnReal (act.sgn h i) * sgnReal (act.sgn h j) *
      (((card : ℝ) / (Fintype.card G : ℝ)) *
        ∑ g : G, if act.perm g r = i ∧ act.perm g u = j then sgnReal (act.sgn g r) * sgnReal (act.sgn g u) else 0) =
      ((card : ℝ) / (Fintype.card G : ℝ)) *
        ∑ g : G, if act.perm g r = i ∧ act.perm g u = j then
          sgnReal (act.sgn h i) * sgnReal (act.sgn h j) * (sgnReal (act.sgn g r) * sgnReal (act.sgn g u))
        else 0 := by
    rw [← mul_assoc, mul_comm (sgnReal (act.sgn h i) * sgnReal (act.sgn h j)) _, mul_assoc, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
    split_ifs <;> ring
  rw [hmul]
  refine congrArg (((card : ℝ) / (Fintype.card G : ℝ)) * ·) ?_
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
  change (if act.perm g r = act.perm h i ∧ act.perm g u = act.perm h j then
      sgnReal (act.sgn g r) * sgnReal (act.sgn g u) else 0) =
    if act.perm (h⁻¹ * g) r = i ∧ act.perm (h⁻¹ * g) u = j then
      sgnReal (act.sgn h i) * sgnReal (act.sgn h j) * (sgnReal (act.sgn (h⁻¹ * g) r) * sgnReal (act.sgn (h⁻¹ * g) u))
    else 0
  have hcond : (act.perm g r = act.perm h i ∧ act.perm g u = act.perm h j) ↔
      (act.perm (h⁻¹ * g) r = i ∧ act.perm (h⁻¹ * g) u = j) := by
    simp only [act.perm_mul]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2, act.perm_inv, act.perm_inv]; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [← h1, act.perm_apply_inv], by rw [← h2, act.perm_apply_inv]⟩
  by_cases hc : act.perm (h⁻¹ * g) r = i ∧ act.perm (h⁻¹ * g) u = j
  · have hc' := hcond.mpr hc
    simp only [hc, hc', and_self, ↓reduceIte]
    have hg : g = h * (h⁻¹ * g) := by group
    have hsr := act.sgn_mul h (h⁻¹ * g) r
    have hsu := act.sgn_mul h (h⁻¹ * g) u
    rw [← hg, hc.1] at hsr
    rw [← hg, hc.2] at hsu
    rw [hsr, hsu, sgnReal_xor, sgnReal_xor]
    ring
  · have hc' : ¬(act.perm g r = act.perm h i ∧ act.perm g u = act.perm h j) := fun h' => hc (hcond.mp h')
    simp only [hc, hc', ↓reduceIte]

lemma E_raw_eval_of_not_mem {G : Type*} [Group G] [Fintype G] {N : ℕ}
    (act : SignedPermAction G N) (r u : Fin N) (card : ℕ) (i j : Fin N)
    (hnot : ¬∃ g : G, act.perm g r = i ∧ act.perm g u = j) :
    E_raw act r u card i j = 0 := by
  unfold E_raw
  have hz : ∀ g : G, (if act.perm g r = i ∧ act.perm g u = j then sgnReal (act.sgn g r) * sgnReal (act.sgn g u) else 0) = 0 := by
    intro g; split_ifs with h
    · exact absurd ⟨g, h⟩ hnot
    · rfl
  simp [hz]

lemma E_raw_eval_of_mem {G : Type*} [Group G] [Fintype G] {N : ℕ}
    (act : SignedPermAction G N) (r u : Fin N) (card : ℕ)
    (hcons : ∀ g : G, act.perm g r = r → act.perm g u = u → act.sgn g r = act.sgn g u)
    (hcard : (Finset.univ.filter fun p : Fin N × Fin N => ∃ g : G, act.perm g r = p.1 ∧ act.perm g u = p.2).card = card)
    (g₀ : G) :
    E_raw act r u card (act.perm g₀ r) (act.perm g₀ u) =
      sgnReal (act.sgn g₀ r) * sgnReal (act.sgn g₀ u) := by
  classical
  let orb : Finset (Fin N × Fin N) := Finset.univ.filter fun p => ∃ g : G, act.perm g r = p.1 ∧ act.perm g u = p.2
  let fiber : Fin N × Fin N → Finset G := fun p => Finset.univ.filter fun g => act.perm g r = p.1 ∧ act.perm g u = p.2
  have hfib_eq : ∀ p ∈ orb, (fiber p).card = (fiber (r, u)).card := by
    intro p hp
    obtain ⟨g1, h1, h2⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.card_bij (fun g _ => g1⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      have ⟨hg1, hg2⟩ := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [act.perm_mul, hg1, ← h1, act.perm_inv]
      · rw [act.perm_mul, hg2, ← h2, act.perm_inv]
    · intro a _ b _ h; exact mul_left_cancel h
    · intro g hg
      have ⟨hg1, hg2⟩ := (Finset.mem_filter.mp hg).2
      refine ⟨g1 * g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by group⟩
      · rw [act.perm_mul, hg1, h1]
      · rw [act.perm_mul, hg2, h2]
  have hpart : Fintype.card G = card * (fiber (r, u)).card := by
    have h1 : (Finset.univ : Finset G).card = ∑ p ∈ orb, (fiber p).card := by
      have hmaps : ∀ g ∈ (Finset.univ : Finset G), (act.perm g r, act.perm g u) ∈ orb :=
        fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨g, rfl, rfl⟩⟩
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext g; simp [fiber, Prod.ext_iff]
    rw [← Finset.card_univ, h1, Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul, hcard]
  have hsign : ∀ g : G, act.perm g r = act.perm g₀ r → act.perm g u = act.perm g₀ u →
      sgnReal (act.sgn g r) * sgnReal (act.sgn g u) = sgnReal (act.sgn g₀ r) * sgnReal (act.sgn g₀ u) := by
    intro g h1 h2
    have hst1 : act.perm (g₀⁻¹ * g) r = r := by rw [act.perm_mul, h1, act.perm_inv]
    have hst2 : act.perm (g₀⁻¹ * g) u = u := by rw [act.perm_mul, h2, act.perm_inv]
    have hsc := hcons (g₀⁻¹ * g) hst1 hst2
    have hg : g = g₀ * (g₀⁻¹ * g) := by group
    have hsr := act.sgn_mul g₀ (g₀⁻¹ * g) r
    have hsu := act.sgn_mul g₀ (g₀⁻¹ * g) u
    rw [← hg, hst1] at hsr
    rw [← hg, hst2] at hsu
    rw [hsr, hsu, hsc, sgnReal_xor, sgnReal_xor]
    have hsq : sgnReal (act.sgn (g₀⁻¹ * g) u) * sgnReal (act.sgn (g₀⁻¹ * g) u) = 1 := by
      simpa [sq] using sgnReal_sq (act.sgn (g₀⁻¹ * g) u)
    calc sgnReal (act.sgn (g₀⁻¹ * g) u) * sgnReal (act.sgn g₀ r) *
          (sgnReal (act.sgn (g₀⁻¹ * g) u) * sgnReal (act.sgn g₀ u))
        = (sgnReal (act.sgn (g₀⁻¹ * g) u) * sgnReal (act.sgn (g₀⁻¹ * g) u)) *
          (sgnReal (act.sgn g₀ r) * sgnReal (act.sgn g₀ u)) := by ring
      _ = sgnReal (act.sgn g₀ r) * sgnReal (act.sgn g₀ u) := by rw [hsq, one_mul]
  unfold E_raw
  have hsum : ∑ g : G, (if act.perm g r = act.perm g₀ r ∧ act.perm g u = act.perm g₀ u then
        sgnReal (act.sgn g r) * sgnReal (act.sgn g u) else 0) =
      ((fiber (act.perm g₀ r, act.perm g₀ u)).card : ℝ) * (sgnReal (act.sgn g₀ r) * sgnReal (act.sgn g₀ u)) := by
    rw [← Finset.sum_filter]
    have heq : Finset.univ.filter (fun g : G => act.perm g r = act.perm g₀ r ∧ act.perm g u = act.perm g₀ u) =
        fiber (act.perm g₀ r, act.perm g₀ u) := rfl
    rw [heq]
    rw [Finset.sum_congr rfl fun g hg => hsign g (Finset.mem_filter.mp hg).2.1 (Finset.mem_filter.mp hg).2.2]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hfib_eq (act.perm g₀ r, act.perm g₀ u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨g₀, rfl, rfl⟩⟩)]
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := ne_of_gt hG_pos
  have hpartR : (Fintype.card G : ℝ) = (card : ℝ) * ((fiber (r, u)).card : ℝ) := by exact_mod_cast hpart
  calc ((card : ℝ) / (Fintype.card G : ℝ)) * (((fiber (r, u)).card : ℝ) * (sgnReal (act.sgn g₀ r) * sgnReal (act.sgn g₀ u)))
      = (((card : ℝ) * ((fiber (r, u)).card : ℝ)) / (Fintype.card G : ℝ)) * (sgnReal (act.sgn g₀ r) * sgnReal (act.sgn g₀ u)) := by ring
    _ = ((Fintype.card G : ℝ) / (Fintype.card G : ℝ)) * (sgnReal (act.sgn g₀ r) * sgnReal (act.sgn g₀ u)) := by rw [← hpartR]
    _ = sgnReal (act.sgn g₀ r) * sgnReal (act.sgn g₀ u) := by rw [div_self hG_ne, one_mul]

lemma E_raw_transpose_eq {G : Type*} [Group G] [Fintype G] {N : ℕ}
    (act : SignedPermAction G N) (r u r' u' : Fin N) (card : ℕ) (gt : G)
    (hr : act.perm gt r = u') (hu : act.perm gt u = r') :
    (E_raw act r u card)ᵀ = sgnReal (xor (act.sgn gt r) (act.sgn gt u)) • E_raw act r' u' card := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, E_raw]
  rw [← mul_assoc, mul_comm (sgnReal _) _, mul_assoc]
  refine congrArg (((card : ℝ) / (Fintype.card G : ℝ)) * ·) ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight gt⁻¹) _ _ fun g => ?_
  change (if act.perm g r = j ∧ act.perm g u = i then sgnReal (act.sgn g r) * sgnReal (act.sgn g u) else 0) =
    sgnReal (xor (act.sgn gt r) (act.sgn gt u)) *
      (if act.perm (g * gt⁻¹) r' = i ∧ act.perm (g * gt⁻¹) u' = j then
        sgnReal (act.sgn (g * gt⁻¹) r') * sgnReal (act.sgn (g * gt⁻¹) u') else 0)
  have hcond : (act.perm g r = j ∧ act.perm g u = i) ↔
      (act.perm (g * gt⁻¹) r' = i ∧ act.perm (g * gt⁻¹) u' = j) := by
    rw [← hu, ← hr, act.perm_mul, act.perm_mul, act.perm_inv, act.perm_inv, and_comm]
  by_cases hc : act.perm g r = j ∧ act.perm g u = i
  · have hc' := hcond.mp hc
    simp only [hc, hc', and_self, ↓reduceIte]
    have h1 := act.sgn_mul (g * gt⁻¹) gt r
    have h2 := act.sgn_mul (g * gt⁻¹) gt u
    rw [inv_mul_cancel_right, hr] at h1
    rw [inv_mul_cancel_right, hu] at h2
    rw [h1, h2, sgnReal_xor, sgnReal_xor, sgnReal_xor]
    ring
  · have hc' : ¬(act.perm (g * gt⁻¹) r' = i ∧ act.perm (g * gt⁻¹) u' = j) := fun h' => hc (hcond.mpr h')
    simp only [hc, hc', ↓reduceIte, mul_zero]

lemma eq_zero_of_selfNeg {G : Type*} [Group G] {N : ℕ} {act : SignedPermAction G N}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsEquivMat act A) {i j : Fin N}
    (h : G) (hi : act.perm h i = i) (hj : act.perm h j = j) (hs : act.sgn h i ≠ act.sgn h j) :
    A i j = 0 := by
  have heq := hA h i j
  rw [hi, hj] at heq
  have hneg : sgnReal (act.sgn h i) * sgnReal (act.sgn h j) = -1 := by
    cases h1 : act.sgn h i <;> cases h2 : act.sgn h j <;> simp_all [sgnReal]
  rw [hneg] at heq
  linarith

lemma not_mem_orb_of_selfNeg {G : Type*} [Group G] {N : ℕ} {act : SignedPermAction G N}
    {r u i j : Fin N}
    (hcons : ∀ g : G, act.perm g r = r → act.perm g u = u → act.sgn g r = act.sgn g u)
    (h : G) (hi : act.perm h i = i) (hj : act.perm h j = j) (hs : act.sgn h i ≠ act.sgn h j) :
    ¬∃ g : G, act.perm g r = i ∧ act.perm g u = j := by
  rintro ⟨g, hgr, hgu⟩
  have hst1 : act.perm (g⁻¹ * h * g) r = r := by
    rw [mul_assoc, act.perm_mul, act.perm_mul, hgr, hi, ← hgr, act.perm_inv]
  have hst2 : act.perm (g⁻¹ * h * g) u = u := by
    rw [mul_assoc, act.perm_mul, act.perm_mul, hgu, hj, ← hgu, act.perm_inv]
  have hsc := hcons (g⁻¹ * h * g) hst1 hst2
  have hs1 : act.sgn (g⁻¹ * h * g) r = act.sgn h i := by
    rw [mul_assoc, act.sgn_mul, act.sgn_mul, act.perm_mul, hgr, hi, ← hgr, act.sgn_inv]
    cases act.sgn g r <;> cases act.sgn h (act.perm g r) <;> rfl
  have hs2 : act.sgn (g⁻¹ * h * g) u = act.sgn h j := by
    rw [mul_assoc, act.sgn_mul, act.sgn_mul, act.perm_mul, hgu, hj, ← hgu, act.sgn_inv]
    cases act.sgn g u <;> cases act.sgn h (act.perm g u) <;> rfl
  rw [hs1, hs2] at hsc
  exact hs hsc

lemma eq_of_isEquiv_on_cover_or_selfNeg {G : Type*} [Group G] {N M : ℕ} {act : SignedPermAction G N}
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA_sym : A.IsSymm) (hB_sym : B.IsSymm)
    (hA_eq : IsEquivMat act A) (hB_eq : IsEquivMat act B)
    (u v : Fin M → Fin N)
    (hcover : ∀ i j : Fin N,
      (∃ (s : Fin M) (g : G),
        (act.perm g (u s) = i ∧ act.perm g (v s) = j) ∨ (act.perm g (u s) = j ∧ act.perm g (v s) = i)) ∨
      (∃ h : G, act.perm h i = i ∧ act.perm h j = j ∧ act.sgn h i ≠ act.sgn h j))
    (hagree : ∀ s : Fin M, A (u s) (v s) = B (u s) (v s)) :
    A = B := by
  ext i j
  rcases hcover i j with ⟨s, g, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩ | ⟨h, hi, hj, hs⟩
  · rw [← hi, ← hj, hA_eq g (u s) (v s), hB_eq g (u s) (v s), hagree s]
  · have hAs : A i j = A j i := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hA_sym j) i
    have hBs : B i j = B j i := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hB_sym j) i
    rw [hAs, hBs, ← hj, ← hi, hA_eq g (u s) (v s), hB_eq g (u s) (v s), hagree s]
  · rw [eq_zero_of_selfNeg hA_eq h hi hj hs, eq_zero_of_selfNeg hB_eq h hi hj hs]

/-- Unconditional `AvC3` collapse of `E_raw` for ANY subgroup `G →* Clifford3`! -/
theorem E_raw_AvC3_collapse {G : Type*} [Group G] [Fintype G] {N : ℕ}
    (act : SignedPermAction G N) (toC3 : G →* Clifford3) (mon : Fin N → List (Fin 63))
    (hcompat : ∀ (g : G) (i : Fin N) (y : Fin 63 → ℝ),
      evalMon (mon i) (actC3 (toC3 g) y) = sgnReal (act.sgn g i) * evalMon (mon (act.perm g i)) y)
    (r u : Fin N) (card : ℕ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => ∑ i : Fin N, ∑ j : Fin N, evalMon (mon i) y * E_raw act r u card i j * evalMon (mon j) y) x =
      (card : ℝ) * AvC3 (evalMon (mon r ++ mon u)) x := by
  have hfun : (fun y => ∑ i : Fin N, ∑ j : Fin N, evalMon (mon i) y * E_raw act r u card i j * evalMon (mon j) y) =
      fun y => ((card : ℝ) / (Fintype.card G : ℝ)) * ∑ g : G, evalMon (mon r ++ mon u) (actC3 (toC3 g) y) := by
    ext y
    have h1 : ∀ i j : Fin N, evalMon (mon i) y * E_raw act r u card i j * evalMon (mon j) y =
        ((card : ℝ) / (Fintype.card G : ℝ)) * ∑ g : G,
          if act.perm g r = i ∧ act.perm g u = j then
            sgnReal (act.sgn g r) * sgnReal (act.sgn g u) * evalMon (mon i) y * evalMon (mon j) y
          else 0 := by
      intro i j; unfold E_raw
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> ring
    simp_rw [h1, ← Finset.mul_sum]
    refine congrArg (((card : ℝ) / (Fintype.card G : ℝ)) * ·) ?_
    have hswap1 : ∀ i : Fin N,
        (∑ j : Fin N, ∑ g : G, if act.perm g r = i ∧ act.perm g u = j then
          sgnReal (act.sgn g r) * sgnReal (act.sgn g u) * evalMon (mon i) y * evalMon (mon j) y else 0) =
        ∑ g : G, ∑ j : Fin N, if act.perm g r = i ∧ act.perm g u = j then
          sgnReal (act.sgn g r) * sgnReal (act.sgn g u) * evalMon (mon i) y * evalMon (mon j) y else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single (act.perm g r)]
    · rw [Finset.sum_eq_single (act.perm g u)]
      · simp only [and_self, ↓reduceIte, evalMon_append, hcompat g r y, hcompat g u y]; ring
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hne
      exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfun, AvC3_smul, AvC3_sum]
  have hcomp : ∀ g : G, AvC3 (fun y => evalMon (mon r ++ mon u) (actC3 (toC3 g) y)) x =
      AvC3 (evalMon (mon r ++ mon u)) x := fun g => AvC3_comp (toC3 g) _ x
  simp_rw [hcomp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast Fintype.card_pos (α := G))
  field_simp [hG_ne]

lemma E_raw_sq_sum {G : Type*} [Group G] [Fintype G] {N : ℕ}
    (act : SignedPermAction G N) (r u : Fin N) (card : ℕ)
    (hcons : ∀ g : G, act.perm g r = r → act.perm g u = u → act.sgn g r = act.sgn g u)
    (hcard : (Finset.univ.filter fun p : Fin N × Fin N => ∃ g : G, act.perm g r = p.1 ∧ act.perm g u = p.2).card = card) :
    ∑ i : Fin N, ∑ j : Fin N, (E_raw act r u card i j) ^ 2 = (card : ℝ) := by
  classical
  have hprod := Fintype.sum_prod_type (fun p : Fin N × Fin N => (E_raw act r u card p.1 p.2) ^ 2)
  rw [← hprod]
  have hterm : ∀ p : Fin N × Fin N, (E_raw act r u card p.1 p.2) ^ 2 =
      if ∃ g : G, act.perm g r = p.1 ∧ act.perm g u = p.2 then 1 else 0 := by
    intro p
    by_cases h : ∃ g : G, act.perm g r = p.1 ∧ act.perm g u = p.2
    · simp only [h, ↓reduceIte]
      obtain ⟨g, h1, h2⟩ := h
      rw [← h1, ← h2, E_raw_eval_of_mem act r u card hcons hcard g, mul_pow, sgnReal_sq, sgnReal_sq, one_mul]
    · simp only [h, ↓reduceIte, E_raw_eval_of_not_mem act r u card p.1 p.2 h, sq, mul_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

/-! ## Part 5: Balanced Karatsuba-Friendly `kronPackList` (`O(N log N)`) -/

def makePow2List (B : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | k + 1, acc => makePow2List (B * B) k (B :: acc)

def kronPackList (f : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], lo, hi => if lo < hi then f lo else 0
  | p :: ps, lo, hi =>
    let mid := lo + 2 ^ ps.length
    if hi ≤ mid then kronPackList f ps lo hi
    else kronPackList f ps lo mid + p * kronPackList f ps mid hi

lemma kronPackList_spec (f : ℕ → ℕ) (B : ℕ) :
    ∀ (ps : List ℕ), (∀ i (hi : i < ps.length), ps[i] = B ^ (2 ^ (ps.length - 1 - i))) →
      ∀ (lo hi : ℕ), lo ≤ hi → hi ≤ lo + 2 ^ ps.length →
        kronPackList f ps lo hi = ∑ j ∈ Finset.Ico lo hi, f j * B ^ (j - lo) := by
  intro ps
  induction ps with
  | nil =>
    intro _ lo hi hle hhi
    unfold kronPackList
    by_cases hlt : lo < hi
    · have heq : hi = lo + 1 := by simp at hhi; omega
      subst heq
      have hico : Finset.Ico lo (lo + 1) = {lo} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      simp [hlt, hico]
    · have heq : hi = lo := by omega
      subst heq
      simp
  | cons p ps ih =>
    intro hp lo hi hle hhi
    unfold kronPackList
    dsimp only
    have h2p : 2 ^ (p :: ps).length = 2 ^ ps.length + 2 ^ ps.length := by
      rw [List.length_cons, pow_succ, mul_two]
    have hps : ∀ i (hi : i < ps.length), ps[i] = B ^ (2 ^ (ps.length - 1 - i)) := by
      intro i hi
      have h1 := hp (i + 1) (by simp only [List.length_cons]; omega)
      simp only [List.length_cons, List.getElem_cons_succ] at h1
      have hidx : ps.length + 1 - 1 - (i + 1) = ps.length - 1 - i := by omega
      rw [hidx] at h1
      exact h1
    have hp0 : p = B ^ (2 ^ ps.length) := by
      have h1 := hp 0 (by simp)
      simp only [List.length_cons, List.getElem_cons_zero] at h1
      have hidx : ps.length + 1 - 1 - 0 = ps.length := by omega
      rw [hidx] at h1
      exact h1
    by_cases hmid : hi ≤ lo + 2 ^ ps.length
    · simp only [hmid, ↓reduceIte]
      exact ih hps lo hi hle hmid
    · simp only [hmid, ↓reduceIte]
      have h1 := ih hps lo (lo + 2 ^ ps.length) (Nat.le_add_right _ _) (le_refl _)
      have h2 := ih hps (lo + 2 ^ ps.length) hi (by omega) (by rw [h2p] at hhi; omega)
      rw [h1, h2, hp0]
      have hsplit : ∑ j ∈ Finset.Ico lo hi, f j * B ^ (j - lo) =
          (∑ j ∈ Finset.Ico lo (lo + 2 ^ ps.length), f j * B ^ (j - lo)) +
          ∑ j ∈ Finset.Ico (lo + 2 ^ ps.length) hi, f j * B ^ (j - lo) :=
        (Finset.sum_Ico_consecutive (fun j => f j * B ^ (j - lo)) (Nat.le_add_right _ _) (by omega)).symm
      rw [hsplit]
      refine congrArg (_ + ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjge : lo + 2 ^ ps.length ≤ j := (Finset.mem_Ico.mp hj).1
      calc B ^ (2 ^ ps.length) * (f j * B ^ (j - (lo + 2 ^ ps.length)))
          = f j * (B ^ (2 ^ ps.length) * B ^ (j - (lo + 2 ^ ps.length))) := by ring
        _ = f j * B ^ (2 ^ ps.length + (j - (lo + 2 ^ ps.length))) := by rw [← pow_add]
        _ = f j * B ^ (j - lo) := by congr 2; omega

lemma makePow2List_spec (B0 : ℕ) : ∀ (k : ℕ) (acc : List ℕ),
    (∀ i (hi : i < acc.length), acc[i] = B0 ^ (2 ^ (acc.length - 1 - i))) →
    (makePow2List (B0 ^ (2 ^ acc.length)) k acc).length = k + acc.length ∧
    (∀ i (hi : i < (makePow2List (B0 ^ (2 ^ acc.length)) k acc).length),
      (makePow2List (B0 ^ (2 ^ acc.length)) k acc)[i] =
        B0 ^ (2 ^ ((makePow2List (B0 ^ (2 ^ acc.length)) k acc).length - 1 - i))) := by
  intro k
  induction k with
  | zero => intro acc hacc; exact ⟨by simp [makePow2List], hacc⟩
  | succ k ih =>
    intro acc hacc
    unfold makePow2List
    have hsq : B0 ^ 2 ^ acc.length * B0 ^ 2 ^ acc.length = B0 ^ 2 ^ (B0 ^ 2 ^ acc.length :: acc).length := by
      rw [← pow_add, List.length_cons, pow_succ, mul_two]
    have hacc' : ∀ i (hi : i < (B0 ^ 2 ^ acc.length :: acc).length),
        (B0 ^ 2 ^ acc.length :: acc)[i] = B0 ^ 2 ^ ((B0 ^ 2 ^ acc.length :: acc).length - 1 - i) := by
      intro i hi
      cases i with
      | zero =>
        simp only [List.length_cons, List.getElem_cons_zero]
        congr 2
      | succ j =>
        simp only [List.length_cons, List.getElem_cons_succ]
        rw [hacc j (by simp only [List.length_cons] at hi; omega)]
        congr 2; omega
    have hres := ih (B0 ^ 2 ^ acc.length :: acc) hacc'
    simp_rw [hsq]
    refine ⟨by rw [hres.1, List.length_cons]; omega, hres.2⟩

lemma kronPackList_eq_kronPack {N : ℕ} (k : ℕ) (hN : N ≤ 2 ^ k) (B : ℕ) (f : Fin N → ℕ) (fNat : ℕ → ℕ)
    (hf : ∀ i : Fin N, fNat i.1 = f i) :
    kronPackList fNat (makePow2List B k []) 0 N = kronPack B f := by
  have hml := makePow2List_spec B k [] (fun _ hi => by simp at hi)
  simp only [List.length_nil, pow_zero, pow_one, add_zero] at hml
  rw [kronPackList_spec fNat B (makePow2List B k []) hml.2 0 N (Nat.zero_le _) (by rw [hml.1]; omega)]
  have hico : Finset.Ico 0 N = Finset.range N := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_range]; omega
  rw [hico]
  unfold kronPack
  refine Finset.sum_bij (fun i hi => (⟨i, Finset.mem_range.mp hi⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h; exact congr_arg Fin.val h
  · intro j _; exact ⟨j.1, Finset.mem_range.mpr j.2, Fin.ext rfl⟩
  · intro i hi
    simp only [Nat.sub_zero, hf ⟨i, Finset.mem_range.mp hi⟩]

lemma kronPackList_eq_kronPackRev {N : ℕ} (k : ℕ) (hN : N ≤ 2 ^ k) (B : ℕ) (g : Fin N → ℕ) (gNat : ℕ → ℕ)
    (hg : ∀ j : Fin N, gNat j.1 = g j) :
    kronPackList (fun i => gNat (N - 1 - i)) (makePow2List B k []) 0 N = kronPackRev B g := by
  have hml := makePow2List_spec B k [] (fun _ hi => by simp at hi)
  simp only [List.length_nil, pow_zero, pow_one, add_zero] at hml
  rw [kronPackList_spec _ B (makePow2List B k []) hml.2 0 N (Nat.zero_le _) (by rw [hml.1]; omega)]
  have hico : Finset.Ico 0 N = Finset.range N := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_range]; omega
  rw [hico]
  unfold kronPackRev
  refine Finset.sum_bij (fun i hi => (⟨N - 1 - i, by have := Finset.mem_range.mp hi; omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb h
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    have hval := congr_arg Fin.val h; dsimp only at hval; omega
  · intro j _
    refine ⟨N - 1 - j.1, Finset.mem_range.mpr (by have := j.2; omega), ?_⟩
    exact Fin.ext (by dsimp only; have := j.2; omega)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [Nat.sub_zero]
    rw [hg ⟨N - 1 - i, by omega⟩]
    congr 2; omega

/-- Asymmetric-bound Kronecker Dot-Product Theorem (`f i < M1`, `g j < M2`, `N * M1 * M2 < B`)!
Halves bit-length for `Q * P = Q` (875-bit × 32-bit -> 920-bit base instead of 1760-bit)! -/
theorem kronecker_dot_eq_asym {N : ℕ} (hN : 0 < N) (B M1 M2 : ℕ)
    (f g : Fin N → ℕ)
    (hf : ∀ i, f i < M1) (hg : ∀ j, g j < M2)
    (hB : N * M1 * M2 < B) :
    ((kronPack B f * kronPackRev B g) / B ^ (N - 1)) % B = ∑ i : Fin N, f i * g i := by
  have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  let conv : ℕ → ℕ := fun k =>
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1.1 + (N - 1 - p.2.1) = k),
      f p.1 * g p.2
  have hprod : kronPack B f * kronPackRev B g = ∑ k ∈ Finset.range (2 * N - 1), conv k * B ^ k := by
    unfold kronPack kronPackRev
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin N × Fin N)),
        p.1.1 + (N - 1 - p.2.1) ∈ Finset.range (2 * N - 1) := by
      intro p _; rw [Finset.mem_range]; have h1 := p.1.2; have h2 := p.2.2; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [conv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hk := (Finset.mem_filter.mp hp).2
    rw [← hk, pow_add]; ring
  have hconv_lt : ∀ k, conv k < B := by
    intro k
    let S_k : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i.1 + (N - 1) ≥ k ∧ i.1 + (N - 1) - k < N
    have hle_sum : conv k ≤ ∑ i ∈ S_k, M1 * M2 := by
      unfold conv
      have hsub : (Finset.univ.filter fun p : Fin N × Fin N => p.1.1 + (N - 1 - p.2.1) = k) ⊆
          S_k.image (fun i => (i, if h : i.1 + (N - 1) - k < N then ⟨i.1 + (N - 1) - k, h⟩ else ⟨0, hN⟩)) := by
        intro p hp
        have hkeq := (Finset.mem_filter.mp hp).2
        have h1 := p.1.2; have h2 := p.2.2
        have hge : p.1.1 + (N - 1) ≥ k := by omega
        have hlt : p.1.1 + (N - 1) - k < N := by omega
        refine Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, hlt⟩, ?_⟩
        simp only [hlt, ↓reduceDIte]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      refine le_trans (Finset.sum_le_sum_of_subset hsub) ?_
      rw [Finset.sum_image (fun a _ b _ h => congr_arg Prod.fst h)]
      refine Finset.sum_le_sum fun i _ => ?_
      exact Nat.mul_le_mul (le_of_lt (hf _)) (le_of_lt (hg _))
    have htot : conv k ≤ N * (M1 * M2) := by
      refine le_trans hle_sum ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (le_trans (Finset.card_le_univ S_k) (by simp))
    have hmul_assoc : N * (M1 * M2) = N * M1 * M2 := by ring
    omega
  have hmid : conv (N - 1) = ∑ i : Fin N, f i * g i := by
    unfold conv
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p1 hp1 p2 hp2 heq
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      have hp12 := p1.2.2; have hp22 := p2.2.2
      exact Prod.ext heq (Fin.ext (by have := congr_arg Fin.val heq; omega))
    · intro i _
      refine ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      dsimp only; have := i.2; omega
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      have hp1 := p.1.2; have hp2 := p.2.2
      have heq : p.2 = p.1 := Fin.ext (by omega)
      rw [heq]
  have hsplit : ∑ k ∈ Finset.range (2 * N - 1), conv k * B ^ k =
      (∑ k ∈ Finset.range (N - 1), conv k * B ^ k) +
      conv (N - 1) * B ^ (N - 1) +
      (∑ k ∈ Finset.Ico N (2 * N - 1), conv k * B ^ (k - N)) * B ^ N := by
    have h1 : Finset.range (2 * N - 1) = Finset.range N ∪ Finset.Ico N (2 * N - 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range N) (Finset.Ico N (2 * N - 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    rw [h1, Finset.sum_union hdisj]
    have hN_eq : N = (N - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hN_eq, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : N ≤ k := (Finset.mem_Ico.mp hk).1
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkN]
  rw [hprod, hsplit]
  set lo := ∑ k ∈ Finset.range (N - 1), conv k * B ^ k
  set mid := conv (N - 1)
  set hi := ∑ k ∈ Finset.Ico N (2 * N - 1), conv k * B ^ (k - N)
  have hlo_lt : lo < B ^ (N - 1) := sum_radix_lt_pow B hB_pos (N - 1) conv (fun k _ => hconv_lt k)
  have hmid_lt : mid < B := hconv_lt (N - 1)
  have hpow_pos : 0 < B ^ (N - 1) := Nat.pow_pos hB_pos
  have hpowN : B ^ N = B * B ^ (N - 1) := by
    have hN_eq : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hN_eq, pow_succ']
  have hrew : lo + mid * B ^ (N - 1) + hi * B ^ N = lo + (mid + hi * B) * B ^ (N - 1) := by
    rw [hpowN]; ring
  rw [hrew, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlo_lt, zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid_lt, hmid]

theorem kronecker_signed_dot_eq_asym {N : ℕ} (hN : 0 < N) (B M1 M2 : ℕ)
    (a b : Fin N → ℤ)
    (ha : ∀ i, -(M1 : ℤ) < a i ∧ a i < (M1 : ℤ))
    (hb : ∀ j, -(M2 : ℤ) < b j ∧ b j < (M2 : ℤ))
    (hB : N * (2 * M1) * (2 * M2) < B) :
    let f : Fin N → ℕ := fun i => (a i + (M1 : ℤ)).toNat
    let g : Fin N → ℕ := fun j => (b j + (M2 : ℤ)).toNat
    ((((kronPack B f * kronPackRev B g) / B ^ (N - 1)) % B : ℕ) : ℤ) =
      (∑ i : Fin N, a i * b i) + (M2 : ℤ) * (∑ i : Fin N, a i) +
      (M1 : ℤ) * (∑ i : Fin N, b i) + (N : ℤ) * (M1 : ℤ) * (M2 : ℤ) := by
  intro f g
  have hf : ∀ i, f i < 2 * M1 := fun i => by have := ha i; dsimp [f]; omega
  have hg : ∀ j, g j < 2 * M2 := fun j => by have := hb j; dsimp [g]; omega
  rw [kronecker_dot_eq_asym hN B (2 * M1) (2 * M2) f g hf hg hB]
  push_cast
  have hterm : ∀ i : Fin N, (f i : ℤ) * (g i : ℤ) = a i * b i + (M2 : ℤ) * a i + (M1 : ℤ) * b i + (M1 : ℤ) * (M2 : ℤ) := by
    intro i
    have hfi : (f i : ℤ) = a i + (M1 : ℤ) := by have := ha i; dsimp [f]; omega
    have hgi : (g i : ℤ) = b i + (M2 : ℤ) := by have := hb i; dsimp [g]; omega
    rw [hfi, hgi]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Frobenius norm squared of a linear combination of pairwise disjoint-support `{0, ±1}` matrices! -/
lemma frob_sq_sum_of_disjoint {N M : ℕ}
    (E : Fin M → Matrix (Fin N) (Fin N) ℝ) (c : Fin M → ℝ) (nnz : Fin M → ℕ)
    (hdisj : ∀ s₁ s₂ : Fin M, s₁ ≠ s₂ → ∀ i j : Fin N, E s₁ i j * E s₂ i j = 0)
    (hsq : ∀ s : Fin M, ∑ i : Fin N, ∑ j : Fin N, (E s i j) ^ 2 = (nnz s : ℝ)) :
    ∑ i : Fin N, ∑ j : Fin N, (∑ s : Fin M, c s * E s i j) ^ 2 =
      ∑ s : Fin M, (nnz s : ℝ) * (c s) ^ 2 := by
  have hexp : ∀ i j : Fin N, (∑ s : Fin M, c s * E s i j) ^ 2 = ∑ s : Fin M, (c s) ^ 2 * (E s i j) ^ 2 := by
    intro i j
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single s]
    · ring
    · intro t _ hne
      calc c s * E s i j * (c t * E t i j) = (c s * c t) * (E s i j * E t i j) := by ring
        _ = (c s * c t) * 0 := by rw [hdisj s t (Ne.symm hne) i j]
        _ = 0 := mul_zero _
    · intro h; exact absurd (Finset.mem_univ s) h
  simp_rw [hexp]
  have hswap : ∀ i : Fin N, (∑ j : Fin N, ∑ s : Fin M, (c s) ^ 2 * (E s i j) ^ 2) =
      ∑ s : Fin M, ∑ j : Fin N, (c s) ^ 2 * (E s i j) ^ 2 := fun _ => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [← Finset.mul_sum]
  rw [hsq s]; ring

end Stab3Purity
