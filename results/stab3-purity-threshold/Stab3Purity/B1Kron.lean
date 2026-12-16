module

public import Stab3Purity.B1Kron_0
public import Stab3Purity.B1Kron_1
public import Stab3Purity.B1Kron_2
public import Stab3Purity.B1Kron_3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity.B1

/-! # B1 Main PSD & `AvC3` Positivity Theorem -/

lemma checkCoverVert_all (ci : ℕ) (hci : ci < C_cov) : checkCoverVert ci = true := by
  dsimp [C_cov] at hci
  by_cases h0 : ci < 45
  · exact checkCoverVert_shard_0 ci (by omega) h0
  by_cases h1 : ci < 89
  · exact checkCoverVert_shard_1 ci (by omega) h1
  by_cases h2 : ci < 133
  · exact checkCoverVert_shard_2 ci (by omega) h2
  exact checkCoverVert_shard_3 ci (by omega) hci

lemma cover_all_eqs (s : Fin M_sym) :
    (P_mat * P_mat) (orbRep (coverA s)) (coverV s) = P_mat (orbRep (coverA s)) (coverV s) ∧
    (P_mat * Delta_mat + Delta_mat * P_mat) (orbRep (coverA s)) (coverV s) = ((2 : ℝ) • Delta_mat) (orbRep (coverA s)) (coverV s) ∧
    (R_mat * R_mat + epsVal • P_mat + Delta_mat) (orbRep (coverA s)) (coverV s) = Q_mat (orbRep (coverA s)) (coverV s) := by
  have h := allRangePow2_spec 10 0 M_sym _ checkCoverVerts2_true s.1 (Nat.zero_le _) s.2 (lt_of_lt_of_le s.2 (by decide))
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at h
  rcases h with ⟨hci, hv_eq, hopt⟩
  set ci := symToCoverTree.get s.1 / 64
  set idx := symToCoverTree.get s.1 % 64
  have hv : coverVertNat ci = (coverV s).1 := hv_eq.symm
  cases hget : (coverPairsTree.get ci)[idx]? with
  | none => rw [hget] at hopt; simp at hopt
  | some p =>
    rw [hget] at hopt
    rcases p with ⟨a0, s0⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hopt
    have hidx : idx < (coverPairsTree.get ci).length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    have hpeq : (coverPairsTree.get ci)[idx] = (a0, s0) := by
      rw [List.getElem?_eq_getElem hidx] at hget; exact Option.some.inj hget
    have ha : (coverPairsTree.get ci)[idx].1 = (coverA s).1 := by rw [hpeq]; exact hopt.1
    exact checkCoverVert_eqs ci hci (checkCoverVert_all ci hci) idx hidx (coverA s) ha (coverV s) hv

lemma P_mat_isSymm : P_mat.IsSymm := matOf_isSymm _
lemma R_mat_isSymm : R_mat.IsSymm := matOf_isSymm _
lemma Q_mat_isSymm : Q_mat.IsSymm := matOf_isSymm _
lemma Delta_mat_isSymm : Delta_mat.IsSymm := matOf_isSymm _

lemma P_mat_isEquiv : IsEquivMat act P_mat := matOf_isEquiv _
lemma R_mat_isEquiv : IsEquivMat act R_mat := matOf_isEquiv _
lemma Q_mat_isEquiv : IsEquivMat act Q_mat := matOf_isEquiv _
lemma Delta_mat_isEquiv : IsEquivMat act Delta_mat := matOf_isEquiv _

lemma isSymm_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) : (A * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, hA.eq]

lemma isSymm_smul_mat {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) : (c • A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_smul, hA.eq]

lemma isSymm_jordan_mat {n : ℕ} (P Δ : Matrix (Fin n) (Fin n) ℝ) (hP : P.IsSymm) (hD : Δ.IsSymm) : (P * Δ + Δ * P).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hP.eq, hD.eq, add_comm]

lemma isSymm_cert_rhs {n : ℕ} (R P Δ : Matrix (Fin n) (Fin n) ℝ) (e : ℝ) (hR : R.IsSymm) (hP : P.IsSymm) (hD : Δ.IsSymm) :
    (R * R + e • P + Δ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, hR.eq, hP.eq, hD.eq]

lemma jordan_mul_of_idem {n : ℕ} (P Δ : Matrix (Fin n) (Fin n) ℝ) (hP : P * P = P) (hJ : P * Δ + Δ * P = (2 : ℝ) • Δ) : P * Δ = Δ := by
  have hL := congr_arg (P * ·) hJ
  have hR := congr_arg (· * P) hJ
  rw [Matrix.mul_add, ← Matrix.mul_assoc, hP, Matrix.mul_smul, two_smul ℝ (P * Δ)] at hL
  rw [Matrix.add_mul, Matrix.mul_assoc P, Matrix.mul_assoc Δ, hP, Matrix.smul_mul, two_smul ℝ (Δ * P)] at hR
  have hPDP1 : P * (Δ * P) = P * Δ := add_left_cancel hL
  have hPDP2 : P * (Δ * P) = Δ * P := add_right_cancel hR
  have hcomm : Δ * P = P * Δ := hPDP2.symm.trans hPDP1
  rw [hcomm, ← two_smul ℝ (P * Δ)] at hJ
  have h2 := congr_arg (((2 : ℝ)⁻¹ : ℝ) • ·) hJ
  rwa [inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0), inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)] at h2

lemma P_mul_P : P_mat * P_mat = P_mat :=
  eq_of_agree_on_cover (isSymm_mul_self P_mat P_mat_isSymm) P_mat_isSymm (P_mat_isEquiv.mul P_mat_isEquiv) P_mat_isEquiv (fun s => (cover_all_eqs s).1)

lemma P_Delta_jordan : P_mat * Delta_mat + Delta_mat * P_mat = (2 : ℝ) • Delta_mat :=
  eq_of_agree_on_cover (isSymm_jordan_mat P_mat Delta_mat P_mat_isSymm Delta_mat_isSymm)
    (isSymm_smul_mat 2 Delta_mat Delta_mat_isSymm)
    ((P_mat_isEquiv.mul Delta_mat_isEquiv).add (Delta_mat_isEquiv.mul P_mat_isEquiv))
    (Delta_mat_isEquiv.smul 2) (fun s => (cover_all_eqs s).2.1)

/-- 3-line Jordan-Projector Lemma: `P² = P ∧ P Δ + Δ P = 2 Δ → P Δ = Δ`! -/
lemma P_mul_Delta : P_mat * Delta_mat = Delta_mat :=
  jordan_mul_of_idem P_mat Delta_mat P_mul_P P_Delta_jordan

lemma R_mul_R_eq : Q_mat = R_mat * R_mat + epsVal • P_mat + Delta_mat :=
  (eq_of_agree_on_cover (isSymm_cert_rhs R_mat P_mat Delta_mat epsVal R_mat_isSymm P_mat_isSymm Delta_mat_isSymm)
    Q_mat_isSymm
    (((R_mat_isEquiv.mul R_mat_isEquiv).add (P_mat_isEquiv.smul _)).add Delta_mat_isEquiv)
    Q_mat_isEquiv (fun s => (cover_all_eqs s).2.2)).symm

lemma Delta_frob_le : ∑ i : Fin N, ∑ j : Fin N, (Delta_mat i j) ^ 2 ≤ epsVal ^ 2 := by
  have hdisj : ∀ s₁ s₂ : Fin M_sym, s₁ ≠ s₂ → ∀ i j : Fin N, E_sym s₁ i j * E_sym s₂ i j = 0 :=
    fun _ _ hne i j => E_sym_disjoint hne i j
  have hfrob := frob_sq_sum_of_disjoint E_sym (fun s => (Delta_Z s.1 : ℝ) / (D_Delta : ℝ)) (fun s => nnzSymNat s.1) hdisj E_sym_sq_sum
  have hmat : ∀ i j : Fin N, Delta_mat i j = ∑ s : Fin M_sym, ((Delta_Z s.1 : ℝ) / (D_Delta : ℝ)) * E_sym s i j := by
    intro i j; unfold Delta_mat matOf; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hmat]; rw [hfrob]
  obtain ⟨_, _, _, hDD, heD, _⟩ := certConsts_props
  have hDD_pos : (0 : ℝ) < (D_Delta : ℝ) := by exact_mod_cast hDD
  have heD_pos : (0 : ℝ) < (eps_den : ℝ) := by exact_mod_cast heD
  have hint := cert_frob_int
  rw [sumIntPow2_spec _ 10 0 M_sym (Nat.zero_le _) (by decide)] at hint
  have hR : ((∑ s ∈ Finset.Ico 0 M_sym, (nnzSymNat s : ℤ) * (Delta_Z s) ^ 2 : ℤ) : ℝ) * (eps_den : ℝ) ^ 2 ≤
      (eps_num : ℝ) ^ 2 * (D_Delta : ℝ) ^ 2 := by exact_mod_cast hint
  have hsum_eq : ∑ s : Fin M_sym, (nnzSymNat s.1 : ℝ) * ((Delta_Z s.1 : ℝ) / (D_Delta : ℝ)) ^ 2 =
      ((∑ s ∈ Finset.Ico 0 M_sym, (nnzSymNat s : ℤ) * (Delta_Z s) ^ 2 : ℤ) : ℝ) / (D_Delta : ℝ) ^ 2 := by
    have h1 : ∀ s : Fin M_sym, (nnzSymNat s.1 : ℝ) * ((Delta_Z s.1 : ℝ) / (D_Delta : ℝ)) ^ 2 =
        (((nnzSymNat s.1 : ℤ) * (Delta_Z s.1) ^ 2 : ℤ) : ℝ) / (D_Delta : ℝ) ^ 2 := by
      intro s; push_cast; ring
    simp_rw [h1, ← Finset.sum_div]; refine congrArg (· / (D_Delta : ℝ) ^ 2) ?_; push_cast
    refine Finset.sum_bij (fun (s : Fin M_sym) _ => s.1) ?_ ?_ ?_ ?_
    · intro s _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, s.2⟩
    · intro x _ y _ h; exact Fin.ext h
    · intro k hk; exact ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsum_eq, epsVal, div_pow, div_le_div_iff₀ (sq_pos_of_pos hDD_pos) (sq_pos_of_pos heD_pos)]
  exact hR

theorem Q_quadForm_nonneg (v : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i * Q_mat i j * v j :=
  quadForm_nonneg_of_sqrt_frob P_mat Q_mat R_mat Delta_mat epsVal
    (by unfold epsVal; positivity)
    P_mat_isSymm R_mat_isSymm Delta_mat_isSymm P_mul_P P_mul_Delta R_mul_R_eq Delta_frob_le v

theorem AvC3_Q_nonneg (x : Fin 63 → ℝ) :
    0 ≤ AvC3 (fun y => ∑ i : Fin N, ∑ j : Fin N, evalMon (basisMon i) y * Q_mat i j * evalMon (basisMon j) y) x := by
  unfold AvC3
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => ?_)
  exact Q_quadForm_nonneg (fun i => evalMon (basisMon i) (actC3 g x))

theorem AvC3_Q_eq_sum_orbits (x : Fin 63 → ℝ) :
    AvC3 (fun y => ∑ i : Fin N, ∑ j : Fin N, evalMon (basisMon i) y * Q_mat i j * evalMon (basisMon j) y) x =
      ∑ oid : Fin 251, (∑ s : Fin M_sym, (aCoeffZ oid.1 s.1 : ℝ) * ((Q_Z s.1 : ℝ) / (D_Q : ℝ))) * AvC3 (evalMon (canonRep oid)) x :=
  matOf_AvC3_eq (fun s => (Q_Z s.1 : ℝ) / (D_Q : ℝ)) x

end Stab3Purity.B1
