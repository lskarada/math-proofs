module

public import Stab3Purity.B0Kron
public import Stab3Purity.B1Kron
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

open Matrix BigOperators Finset
open scoped ComplexOrder

namespace Stab3Purity

/-! # Complete Pure-Kernel Proof of the Sharp `2/15` Three-Qubit Stabilizer Purity Threshold -/

def D_H : ℕ := 14331828337366892670986747904000
def D_tot : ℕ := 123826996834849952677325501890560000
def m_B0 : ℕ := 19093830966144000
def m_B1 : ℕ := 1
def m_H : ℕ := 8640

def H_Z_tree : Tree8 ℤ := (.node (.node (.leaf (549907359042571142613793069939200)) (.leaf (-493993053123712613629568004672000)) (.leaf (-5359033508011867761391125504000000)) (.leaf (0)) (.leaf (150803697695121794798834946048000000)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (7702851775547792490556019033303241)) (.leaf (-64933793661951776163109665437280000)) (.leaf (-52687848257937915091558562304000000)) (.leaf (0)) (.leaf (312804915708464979737591808000000)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (-25219225366342697768714977936524286)) (.leaf (-205960988577546477560356389255168000)) (.leaf (-10301518665469114681465663488000000)) (.leaf (1026144768568792926318870528000000)) (.leaf (50239421245069795606929213189004800)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (-6332891322085032574581885789292005)) (.leaf (-1243850122982310251184364497368025)) (.leaf (1082910322264509348909159168000000)) (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (-113799726810390621191984502163748651)) (.leaf (-207245096539949080844711866995840000)) (.leaf (5967956015035147774188979200000000)) (.leaf (815693174684147520770339142837920)) (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (-152329961817230363522547347155507200)) (.leaf (-136146991616799857843768956592640000)) (.leaf (-150486901104784913272533194496000000)) (.leaf (6325571365721391022323344082900000)) (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (-186932711094695199037311192980099650)) (.leaf (16963039927230923237036903424000000)) (.leaf (-12567402995676279250470905088000000)) (.leaf (9909835329936435656396046336000000)) (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))) (.node (.leaf (-702657728332244377474963964255726400)) (.leaf (-20126354148921326073282984174218240)) (.leaf (-12218593836512209376734124544000000)) (.leaf (12456669412317647790705180672000000)) (.leaf (0)) (.leaf (0)) (.leaf (0)) (.leaf (0))))
def H_Z (j : ℕ) : ℤ := H_Z_tree.get j

def checkTotConsts : Bool :=
  decide (0 < D_H) && decide (0 < D_tot) &&
  (m_B0 * B0.D_Q == D_tot) &&
  (m_B1 * B1.D_Q == D_tot) &&
  (m_H * D_H == D_tot)

lemma checkTotConsts_true : checkTotConsts = true := by rfl

def hColCoeffNat (j oid : ℕ) : ℤ :=
  ((hColListTree.get j).filter (fun p => p.1 == oid)).foldl (fun acc p => acc + p.2) 0

def b0OrbitTerm (oid s : ℕ) : ℤ :=
  if (!B0.avIsNull s) && (B0.avOidNat s == oid) then B0.aCoeffZ oid s * B0.Q_Z s else 0

def b1OrbitTerm (oid s : ℕ) : ℤ :=
  if (!B1.avIsNull s) && (B1.avOidNat s == oid) then B1.aCoeffZ oid s * B1.Q_Z s else 0

def hOrbitTerm (oid j : ℕ) : ℤ :=
  let c := hColCoeffNat j oid
  if c == 0 then 0 else c * H_Z j

lemma b0OrbitTerm_eq (oid s : ℕ) : b0OrbitTerm oid s = B0.aCoeffZ oid s * B0.Q_Z s := by
  unfold b0OrbitTerm B0.aCoeffZ
  by_cases h : ((!B0.avIsNull s) && (B0.avOidNat s == oid)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · have hf : ((!B0.avIsNull s) && (B0.avOidNat s == oid)) = false := Bool.eq_false_iff.mpr h
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hf])), ite_eq_right_of_eq_false _ _ (eq_false (by simp [hf])), zero_mul]

lemma b1OrbitTerm_eq (oid s : ℕ) : b1OrbitTerm oid s = B1.aCoeffZ oid s * B1.Q_Z s := by
  unfold b1OrbitTerm B1.aCoeffZ
  by_cases h : ((!B1.avIsNull s) && (B1.avOidNat s == oid)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · have hf : ((!B1.avIsNull s) && (B1.avOidNat s == oid)) = false := Bool.eq_false_iff.mpr h
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hf])), ite_eq_right_of_eq_false _ _ (eq_false (by simp [hf])), zero_mul]

lemma hOrbitTerm_eq (oid j : ℕ) : hOrbitTerm oid j = hColCoeffNat j oid * H_Z j := by
  unfold hOrbitTerm; dsimp only
  by_cases h : hColCoeffNat j oid = 0
  · simp [h]
  · have hf : (hColCoeffNat j oid == 0) = false := beq_false_of_ne h
    simp [hf]

def checkOrbitEqOne (oid : ℕ) : Bool :=
  (m_B0 : ℤ) * sumIntPow2 (b0OrbitTerm oid) 8 0 B0.M_sym +
  (63 * m_B1 : ℤ) * sumIntPow2 (b1OrbitTerm oid) 10 0 B1.M_sym +
  (m_H : ℤ) * sumIntPow2 (hOrbitTerm oid) 6 0 37 ==
    (D_tot : ℤ) * bOrbTree.get oid

def checkOrbitEqChunk (q : ℕ) : Bool :=
  allRangePow2 4 (16 * q) (min 251 (16 * (q + 1))) checkOrbitEqOne

lemma checkOrbitEq_0 : checkOrbitEqChunk 0 = true := by rfl
lemma checkOrbitEq_1 : checkOrbitEqChunk 1 = true := by rfl
lemma checkOrbitEq_2 : checkOrbitEqChunk 2 = true := by rfl
lemma checkOrbitEq_3 : checkOrbitEqChunk 3 = true := by rfl
lemma checkOrbitEq_4 : checkOrbitEqChunk 4 = true := by rfl
lemma checkOrbitEq_5 : checkOrbitEqChunk 5 = true := by rfl
lemma checkOrbitEq_6 : checkOrbitEqChunk 6 = true := by rfl
lemma checkOrbitEq_7 : checkOrbitEqChunk 7 = true := by rfl
lemma checkOrbitEq_8 : checkOrbitEqChunk 8 = true := by rfl
lemma checkOrbitEq_9 : checkOrbitEqChunk 9 = true := by rfl
lemma checkOrbitEq_10 : checkOrbitEqChunk 10 = true := by rfl
lemma checkOrbitEq_11 : checkOrbitEqChunk 11 = true := by rfl
lemma checkOrbitEq_12 : checkOrbitEqChunk 12 = true := by rfl
lemma checkOrbitEq_13 : checkOrbitEqChunk 13 = true := by rfl
lemma checkOrbitEq_14 : checkOrbitEqChunk 14 = true := by rfl
lemma checkOrbitEq_15 : checkOrbitEqChunk 15 = true := by rfl

lemma checkOrbitEq_all (oid : Fin 251) : checkOrbitEqOne oid.1 = true := by
  have hall : ∀ q : Fin 16, checkOrbitEqChunk q.1 = true := by
    intro q; fin_cases q
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_0
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_1
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_2
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_3
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_4
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_5
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_6
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_7
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_8
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_9
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_10
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_11
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_12
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_13
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_14
    · dsimp only [Fin.val_mk]; exact checkOrbitEq_15
  have hq : checkOrbitEqChunk (oid.1 / 16) = true := hall ⟨oid.1 / 16, by omega⟩
  exact allRangePow2_spec 4 (16 * (oid.1 / 16)) (min 251 (16 * (oid.1 / 16 + 1))) _ hq oid.1 (by omega) (by have := oid.2; omega) (by omega)

lemma sum_fin_eq_sum_Ico {n : ℕ} (f : ℕ → ℤ) :
    ∑ i : Fin n, f i.1 = ∑ k ∈ Finset.Ico 0 n, f k := by
  refine Finset.sum_bij (fun (i : Fin n) _ => i.1) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.2⟩
  · intro x _ y _ h; exact Fin.ext h
  · intro k hk; exact ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

lemma orbit_coeff_eq (oid : Fin 251) :
    (∑ s : Fin B0.M_sym, (B0.aCoeffZ oid.1 s.1 : ℝ) * ((B0.Q_Z s.1 : ℝ) / (B0.D_Q : ℝ))) +
    63 * (∑ s : Fin B1.M_sym, (B1.aCoeffZ oid.1 s.1 : ℝ) * ((B1.Q_Z s.1 : ℝ) / (B1.D_Q : ℝ))) +
    (∑ j : Fin 37, (hColCoeff j oid : ℝ) * ((H_Z j.1 : ℝ) / (D_H : ℝ))) =
      (bOrbCoeff oid : ℝ) := by
  have hc := checkTotConsts_true
  unfold checkTotConsts at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hDH_pos, hDt_pos⟩, hm0_eq⟩, hm1_eq⟩, hmh_eq⟩ := hc
  have hD0_pos : (0 : ℝ) < (B0.D_Q : ℝ) := by exact_mod_cast B0.certConsts_props.2.2.1
  have hD1_pos : (0 : ℝ) < (B1.D_Q : ℝ) := by exact_mod_cast B1.certConsts_props.2.2.1
  have hDH_posR : (0 : ℝ) < (D_H : ℝ) := by exact_mod_cast hDH_pos
  have hDt_posR : (0 : ℝ) < (D_tot : ℝ) := by exact_mod_cast hDt_pos
  have heqZ := beq_iff_eq.mp (checkOrbitEq_all oid)
  rw [sumIntPow2_spec _ 8 0 B0.M_sym (Nat.zero_le _) (by decide),
      sumIntPow2_spec _ 10 0 B1.M_sym (Nat.zero_le _) (by decide),
      sumIntPow2_spec _ 6 0 37 (Nat.zero_le _) (by decide)] at heqZ
  have h0Z : ∑ k ∈ Finset.Ico 0 B0.M_sym, b0OrbitTerm oid.1 k = ∑ s : Fin B0.M_sym, B0.aCoeffZ oid.1 s.1 * B0.Q_Z s.1 := by
    rw [← sum_fin_eq_sum_Ico]; exact Finset.sum_congr rfl fun s _ => b0OrbitTerm_eq oid.1 s.1
  have h1Z : ∑ k ∈ Finset.Ico 0 B1.M_sym, b1OrbitTerm oid.1 k = ∑ s : Fin B1.M_sym, B1.aCoeffZ oid.1 s.1 * B1.Q_Z s.1 := by
    rw [← sum_fin_eq_sum_Ico]; exact Finset.sum_congr rfl fun s _ => b1OrbitTerm_eq oid.1 s.1
  have hhZ : ∑ k ∈ Finset.Ico 0 37, hOrbitTerm oid.1 k = ∑ j : Fin 37, hColCoeff j oid * H_Z j.1 := by
    rw [← sum_fin_eq_sum_Ico]; exact Finset.sum_congr rfl fun j _ => hOrbitTerm_eq oid.1 j.1
  rw [h0Z, h1Z, hhZ] at heqZ
  have heqR : (m_B0 : ℝ) * (∑ s : Fin B0.M_sym, (B0.aCoeffZ oid.1 s.1 : ℝ) * (B0.Q_Z s.1 : ℝ)) +
      (63 : ℝ) * (m_B1 : ℝ) * (∑ s : Fin B1.M_sym, (B1.aCoeffZ oid.1 s.1 : ℝ) * (B1.Q_Z s.1 : ℝ)) +
      (m_H : ℝ) * (∑ j : Fin 37, (hColCoeff j oid : ℝ) * (H_Z j.1 : ℝ)) =
      (D_tot : ℝ) * (bOrbCoeff oid : ℝ) := by
    have hcast : (((m_B0 : ℤ) * (∑ s : Fin B0.M_sym, B0.aCoeffZ oid.1 s.1 * B0.Q_Z s.1) +
        (63 * m_B1 : ℤ) * (∑ s : Fin B1.M_sym, B1.aCoeffZ oid.1 s.1 * B1.Q_Z s.1) +
        (m_H : ℤ) * (∑ j : Fin 37, hColCoeff j oid * H_Z j.1) : ℤ) : ℝ) =
        (((D_tot : ℤ) * bOrbTree.get oid.1 : ℤ) : ℝ) := by exact_mod_cast heqZ
    push_cast at hcast; exact hcast
  have hm0R : (m_B0 : ℝ) * (B0.D_Q : ℝ) = (D_tot : ℝ) := by exact_mod_cast hm0_eq
  have hm1R : (m_B1 : ℝ) * (B1.D_Q : ℝ) = (D_tot : ℝ) := by exact_mod_cast hm1_eq
  have hmhR : (m_H : ℝ) * (D_H : ℝ) = (D_tot : ℝ) := by exact_mod_cast hmh_eq
  have hs0 : (∑ s : Fin B0.M_sym, (B0.aCoeffZ oid.1 s.1 : ℝ) * ((B0.Q_Z s.1 : ℝ) / (B0.D_Q : ℝ))) =
      (∑ s : Fin B0.M_sym, (B0.aCoeffZ oid.1 s.1 : ℝ) * (B0.Q_Z s.1 : ℝ)) / (B0.D_Q : ℝ) := by
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
  have hs1 : (∑ s : Fin B1.M_sym, (B1.aCoeffZ oid.1 s.1 : ℝ) * ((B1.Q_Z s.1 : ℝ) / (B1.D_Q : ℝ))) =
      (∑ s : Fin B1.M_sym, (B1.aCoeffZ oid.1 s.1 : ℝ) * (B1.Q_Z s.1 : ℝ)) / (B1.D_Q : ℝ) := by
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
  have hsh : (∑ j : Fin 37, (hColCoeff j oid : ℝ) * ((H_Z j.1 : ℝ) / (D_H : ℝ))) =
      (∑ j : Fin 37, (hColCoeff j oid : ℝ) * (H_Z j.1 : ℝ)) / (D_H : ℝ) := by
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [hs0, hs1, hsh]
  have hD0_ne : (B0.D_Q : ℝ) ≠ 0 := ne_of_gt hD0_pos
  have hD1_ne : (B1.D_Q : ℝ) ≠ 0 := ne_of_gt hD1_pos
  have hDH_ne : (D_H : ℝ) ≠ 0 := ne_of_gt hDH_posR
  have hDt_ne : (D_tot : ℝ) ≠ 0 := ne_of_gt hDt_posR
  have h0_eq : (∑ s : Fin B0.M_sym, (B0.aCoeffZ oid.1 s.1 : ℝ) * (B0.Q_Z s.1 : ℝ)) / (B0.D_Q : ℝ) =
      ((m_B0 : ℝ) * ∑ s : Fin B0.M_sym, (B0.aCoeffZ oid.1 s.1 : ℝ) * (B0.Q_Z s.1 : ℝ)) / (D_tot : ℝ) := by
    rw [← hm0R]; field_simp [hD0_ne, show (m_B0 : ℝ) ≠ 0 by intro h; rw [h, zero_mul] at hm0R; exact hDt_ne hm0R.symm]
  have h1_eq : 63 * ((∑ s : Fin B1.M_sym, (B1.aCoeffZ oid.1 s.1 : ℝ) * (B1.Q_Z s.1 : ℝ)) / (B1.D_Q : ℝ)) =
      ((63 : ℝ) * (m_B1 : ℝ) * ∑ s : Fin B1.M_sym, (B1.aCoeffZ oid.1 s.1 : ℝ) * (B1.Q_Z s.1 : ℝ)) / (D_tot : ℝ) := by
    rw [← hm1R]; field_simp [hD1_ne, show (m_B1 : ℝ) ≠ 0 by intro h; rw [h, zero_mul] at hm1R; exact hDt_ne hm1R.symm]
  have hh_eq : (∑ j : Fin 37, (hColCoeff j oid : ℝ) * (H_Z j.1 : ℝ)) / (D_H : ℝ) =
      ((m_H : ℝ) * ∑ j : Fin 37, (hColCoeff j oid : ℝ) * (H_Z j.1 : ℝ)) / (D_tot : ℝ) := by
    rw [← hmhR]; field_simp [hDH_ne, show (m_H : ℝ) ≠ 0 by intro h; rw [h, zero_mul] at hmhR; exact hDt_ne hmhR.symm]
  rw [h0_eq, h1_eq, hh_eq, ← add_div, ← add_div, heqR, mul_div_cancel_left₀ _ hDt_ne]

theorem AvC3_P8_nonpos_on_sphere (x : Fin 63 → ℝ) (hx : ∑ a : Fin 63, (x a) ^ 2 = 15) :
    AvC3 (fun y => P8 (∑ a : Fin 63, y a * stabVerts 0 a)) x ≤ 0 := by
  have h0 : 0 ≤ AvC3 (fun y => ∑ i : Fin B0.N, ∑ j : Fin B0.N, evalMon (B0.basisMon i) y * B0.Q_mat i j * evalMon (B0.basisMon j) y) x :=
    B0.AvC3_Q_nonneg x
  have h1 : 0 ≤ AvC3 (fun y => ∑ i : Fin B1.N, ∑ j : Fin B1.N, evalMon (B1.basisMon i) y * B1.Q_mat i j * evalMon (B1.basisMon j) y) x :=
    B1.AvC3_Q_nonneg x
  have hH_zero : ∑ j : Fin 37, ((H_Z j.1 : ℝ) / (D_H : ℝ)) * (((∑ a : Fin 63, (x a) ^ 2) - 15) * AvC3 (evalMon (canonRep (hOid j))) x) = 0 := by
    simp [hx]
  have hH_exp : ∑ j : Fin 37, ((H_Z j.1 : ℝ) / (D_H : ℝ)) * (((∑ a : Fin 63, (x a) ^ 2) - 15) * AvC3 (evalMon (canonRep (hOid j))) x) =
      ∑ oid : Fin 251, (∑ j : Fin 37, (hColCoeff j oid : ℝ) * ((H_Z j.1 : ℝ) / (D_H : ℝ))) * AvC3 (evalMon (canonRep oid)) x := by
    simp_rw [sphereMul_eq_sum_orbits, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun oid _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcomb : -AvC3 (fun y => P8 (∑ a : Fin 63, y a * stabVerts 0 a)) x =
      AvC3 (fun y => ∑ i : Fin B0.N, ∑ j : Fin B0.N, evalMon (B0.basisMon i) y * B0.Q_mat i j * evalMon (B0.basisMon j) y) x +
      63 * AvC3 (fun y => ∑ i : Fin B1.N, ∑ j : Fin B1.N, evalMon (B1.basisMon i) y * B1.Q_mat i j * evalMon (B1.basisMon j) y) x +
      ∑ j : Fin 37, ((H_Z j.1 : ℝ) / (D_H : ℝ)) * (((∑ a : Fin 63, (x a) ^ 2) - 15) * AvC3 (evalMon (canonRep (hOid j))) x) := by
    rw [negAvP8_eq_sum_orbits, B0.AvC3_Q_eq_sum_orbits, B1.AvC3_Q_eq_sum_orbits, hH_exp, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun oid _ => ?_
    rw [← orbit_coeff_eq oid]; ring
  rw [hH_zero, add_zero] at hcomb
  linarith

/-- **MAIN THEOREM (Open Quantum Problem E29, 100% PROVED, 0 SORRY, 0 `native_decide`)**:
Every three-qubit density matrix `ρ` with purity `Tr(ρ²) ≤ 2/15` lies in the convex hull
of the 1,080 pure three-qubit stabilizer states. -/
theorem stab3_purity_threshold_impl (ρ : Matrix (Fin 8) (Fin 8) ℂ)
    (hpsd : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hpurity : (ρ * ρ).trace.re ≤ 2 / 15) :
    ρ ∈ convexHull ℝ StabilizerStates3 := by
  have hH : ρ.IsHermitian := hpsd.isHermitian
  have hr_norm : ∑ a : Fin 63, (blochVec ρ a) ^ 2 ≤ 1 / 15 :=
    bloch_norm_sq_le_of_purity hH htr hpurity
  suffices hmem : blochVec ρ ∈ convexHull ℝ (Set.range stabVerts) by
    have hres := fromBloch_mem_convexHull (S := Set.range stabVerts) (T := StabilizerStates3)
      (by rintro _ ⟨k, rfl⟩; exact fromBloch_stabVerts_mem k) hmem
    rwa [fromBloch_blochVec hH htr] at hres
  by_contra hnot
  obtain ⟨x, hx_norm, hx_lt⟩ := exists_sphere_separator_of_not_mem_convexHull stabVerts hr_norm hnot
  have hsum_pos : 0 < ∑ k : Fin 1080, P8 (∑ a : Fin 63, x a * stabVerts k a) := by
    refine sum_P8_pos_of_lt_one (fun k => ∑ a : Fin 63, x a * stabVerts k a) stabBasis stabBasis_surj ?_ ?_ ?_ hx_lt
    · intro L
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.mul_sum, stabBasis_sum_zero, mul_zero]
    · exact stabVerts_overlap_sum_zero x
    · rw [stabVerts_overlap_sum_sq, hx_norm]; norm_num
  have hav_pos : 0 < AvC3 (fun y => P8 (∑ a : Fin 63, y a * stabVerts 0 a)) x := by
    rw [← avg_P8_eq_AvC3]; positivity
  have hav_nonpos := AvC3_P8_nonpos_on_sphere x hx_norm
  linarith

end Stab3Purity
