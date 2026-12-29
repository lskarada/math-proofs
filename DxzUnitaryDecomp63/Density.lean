module

public import DxzUnitaryDecomp63.Eigenphases
public import DxzUnitaryDecomp63.SymplecticCharts
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace DxzUnitaryDecomp63

open Matrix MeasureTheory Topology

/-! ### Part 1: Phase factors and the 35-parameter degeneracy charts `Psi_map` -/

theorem matSharp_phaseDiag (θ : Fin 3 → ℝ) :
    matSharp (phaseDiag θ) = star (phaseDiag θ) := by
  rw [matSharp, map_star_phaseDiag, star_phaseDiag]
  calc
    -Omega * phaseDiag (-θ) * Omega
      = -(Omega * phaseDiag (-θ)) * Omega := by rw [Matrix.neg_mul]
    _ = -(phaseDiag (-θ) * Omega) * Omega := by rw [← phaseDiag_comm_Omega]
    _ = -phaseDiag (-θ) * (Omega * Omega) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = phaseDiag (-θ) := by rw [Omega_mul_self, Matrix.mul_neg, mul_one, neg_neg]

noncomputable def D_phi (p : Param4) : Matrix (Fin 6) (Fin 6) ℂ :=
  phaseDiag (fun b => phiVec p b / 2)

noncomputable def D_psi (p : Param4) : Matrix (Fin 6) (Fin 6) ℂ :=
  phaseDiag (fun a => -(psiVec p a / 2))

noncomputable def E_mat (α₁ α₂ : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  phaseDiag ![-(α₁ / 2), -(α₁ / 2), -(α₂ / 2)]

theorem D_phi_mem_unitaryGroup (p : Param4) :
    D_phi p ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
  phaseDiag_mem_unitaryGroup _

theorem D_psi_mem_unitaryGroup (p : Param4) :
    D_psi p ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
  phaseDiag_mem_unitaryGroup _

theorem E_mat_mem_unitaryGroup (α₁ α₂ : ℝ) :
    E_mat α₁ α₂ ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
  phaseDiag_mem_unitaryGroup _

theorem star_V_mul_matSharp_V (U : Matrix (Fin 6) (Fin 6) ℂ) (p : Param4) :
    let V := D_psi p * U * D_phi p
    star V * matSharp V = star (D_phi p) * T_param U p * D_phi p := by
  intro V
  have hpsi : star (D_psi p) * matSharp (D_psi p) = phaseDiag (psiVec p) := by
    rw [D_psi, matSharp_phaseDiag, star_phaseDiag, phaseDiag_mul]
    congr 1; funext a; simp
  have hphi : matSharp (D_phi p) = star (phaseDiag (phiVec p)) * D_phi p := by
    rw [D_phi, matSharp_phaseDiag, star_phaseDiag, star_phaseDiag, phaseDiag_mul]
    congr 1; funext b; simp; ring
  dsimp only [V]
  rw [star_mul, star_mul, matSharp_mul, matSharp_mul]
  calc
    star (D_phi p) * (star U * star (D_psi p)) *
        (matSharp (D_psi p) * matSharp U * matSharp (D_phi p))
      = star (D_phi p) * star U * (star (D_psi p) * matSharp (D_psi p)) *
          matSharp U * matSharp (D_phi p) := by simp only [Matrix.mul_assoc]
    _ = star (D_phi p) * star U * phaseDiag (psiVec p) *
          matSharp U * (star (phaseDiag (phiVec p)) * D_phi p) := by rw [hpsi, hphi]
    _ = star (D_phi p) * T_param U p * D_phi p := by
          simp only [T_param, T_op, Matrix.mul_assoc]

def unpackV (x : Fin 35 → ℝ) : Fin 21 → ℝ :=
  fun k => x ⟨k.1, by omega⟩

def unpackA1 (x : Fin 35 → ℝ) : ℝ :=
  x ⟨21, by omega⟩

def unpackA2 (x : Fin 35 → ℝ) : ℝ :=
  x ⟨22, by omega⟩

def unpackZ (x : Fin 35 → ℝ) : Fin 2 → ℂ :=
  ![(x ⟨23, by omega⟩ : ℂ) + Complex.I * (x ⟨24, by omega⟩ : ℂ),
    (x ⟨25, by omega⟩ : ℂ) + Complex.I * (x ⟨26, by omega⟩ : ℂ)]

def unpackW (x : Fin 35 → ℝ) : Fin 2 → ℂ :=
  ![(x ⟨27, by omega⟩ : ℂ) + Complex.I * (x ⟨28, by omega⟩ : ℂ),
    (x ⟨29, by omega⟩ : ℂ) + Complex.I * (x ⟨30, by omega⟩ : ℂ)]

def unpackP (x : Fin 35 → ℝ) : Param4 :=
  fun k => x ⟨31 + k.1, by omega⟩

def pack35 (v : Fin 21 → ℝ) (α₁ α₂ : ℝ) (z w : Fin 2 → ℂ) (p : Param4) : Fin 35 → ℝ :=
  fun k =>
    if h1 : k.1 < 21 then v ⟨k.1, h1⟩
    else if k.1 = 21 then α₁
    else if k.1 = 22 then α₂
    else if k.1 = 23 then (z 0).re
    else if k.1 = 24 then (z 0).im
    else if k.1 = 25 then (z 1).re
    else if k.1 = 26 then (z 1).im
    else if k.1 = 27 then (w 0).re
    else if k.1 = 28 then (w 0).im
    else if k.1 = 29 then (w 1).re
    else if k.1 = 30 then (w 1).im
    else p ⟨k.1 - 31, by omega⟩

theorem unpackV_pack35 (v : Fin 21 → ℝ) (α₁ α₂ : ℝ) (z w : Fin 2 → ℂ) (p : Param4) :
    unpackV (pack35 v α₁ α₂ z w p) = v := by
  ext k; simp [unpackV, pack35, k.2]

theorem unpackA1_pack35 (v : Fin 21 → ℝ) (α₁ α₂ : ℝ) (z w : Fin 2 → ℂ) (p : Param4) :
    unpackA1 (pack35 v α₁ α₂ z w p) = α₁ := by
  simp [unpackA1, pack35]

theorem unpackA2_pack35 (v : Fin 21 → ℝ) (α₁ α₂ : ℝ) (z w : Fin 2 → ℂ) (p : Param4) :
    unpackA2 (pack35 v α₁ α₂ z w p) = α₂ := by
  simp [unpackA2, pack35]

theorem unpackZ_pack35 (v : Fin 21 → ℝ) (α₁ α₂ : ℝ) (z w : Fin 2 → ℂ) (p : Param4) :
    unpackZ (pack35 v α₁ α₂ z w p) = z := by
  ext k
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl <;>
    (simp only [unpackZ, pack35, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; apply Complex.ext <;> simp)

theorem unpackW_pack35 (v : Fin 21 → ℝ) (α₁ α₂ : ℝ) (z w : Fin 2 → ℂ) (p : Param4) :
    unpackW (pack35 v α₁ α₂ z w p) = w := by
  ext k
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl <;>
    (simp only [unpackW, pack35, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; apply Complex.ext <;> simp)

theorem unpackP_pack35 (v : Fin 21 → ℝ) (α₁ α₂ : ℝ) (z w : Fin 2 → ℂ) (p : Param4) :
    unpackP (pack35 v α₁ α₂ z w p) = p := by
  ext k
  have hge : ¬ (31 + k.1 < 21) := by omega
  have h21 : 31 + k.1 ≠ 21 := by omega
  have h22 : 31 + k.1 ≠ 22 := by omega
  have h23 : 31 + k.1 ≠ 23 := by omega
  have h24 : 31 + k.1 ≠ 24 := by omega
  have h25 : 31 + k.1 ≠ 25 := by omega
  have h26 : 31 + k.1 ≠ 26 := by omega
  have h27 : 31 + k.1 ≠ 27 := by omega
  have h28 : 31 + k.1 ≠ 28 := by omega
  have h29 : 31 + k.1 ≠ 29 := by omega
  have h30 : 31 + k.1 ≠ 30 := by omega
  simp only [unpackP, pack35, hge, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, ↓reduceDIte,
    ↓reduceIte]
  congr 1; apply Fin.ext; dsimp; omega

/-- The 35-dimensional smooth chart mapping into the degenerate locus `U(6) \ G`. -/
noncomputable def Psi_map (R₀ : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 3) (x : Fin 35 → ℝ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  star (D_psi (unpackP x)) *
    (R₀ * cayley (sp3Param (unpackV x))) *
    E_mat (unpackA1 x) (unpackA2 x) *
    star (P_trans j * Q_chart (unpackZ x) (unpackW x)) *
    star (D_phi (unpackP x))

/-! ### Part 2: Covering Theorem (`U(6) \ G ⊆ ⋃_{R₀ ∈ S, j} im(Psi_map R₀ j)`) -/

private theorem kramers_Q_isSp3 {Q : Matrix (Fin 6) (Fin 6) ℂ}
    {u : Fin 3 → (Fin 6 → ℂ)}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin 6) ℂ)
    (hQ0 : ∀ k i, Q i (blockIdx k 0) = u k i)
    (hQ1 : ∀ k i, Q i (blockIdx k 1) = K_op 0 (u k) i) :
    IsSp3 Q := by
  refine ⟨hQ, ?_⟩
  have hcomm : Omega * Q.map star = Q * Omega := by
    ext i j
    obtain ⟨⟨k, r⟩, rfl⟩ := blockIdx_bijective'.2 j
    change (Omega * Q.map star) i (blockIdx k r) = (Q * Omega) i (blockIdx k r)
    have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    have hK : ∀ v : Fin 6 → ℂ, K_op 0 v = Omega *ᵥ star v := fun v => by
      simp [K_op]
    have hOm_col : ∀ s : Fin 2, (Q * Omega) i (blockIdx k s) =
        ∑ t : Fin 2, Q i (blockIdx k t) * Omega2 t s := fun s => by
      rw [Matrix.mul_apply, sum_fin6_blockIdx, Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp [Omega]
      · intro b _ hb
        apply Finset.sum_eq_zero; intro t _
        simp [Omega, hb]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rcases hr with rfl | rfl
    · -- Column `(k, 0)`: LHS = (Ω *ᵥ star(u k)) i, RHS = Q i (blockIdx k 1)
      have hR : (Q * Omega) i (blockIdx k 0) = K_op 0 (u k) i := by
        rw [hOm_col 0, Fin.sum_univ_two]
        simp [Omega2, hQ1]
      have hL : (Omega * Q.map star) i (blockIdx k 0) = (Omega *ᵥ star (u k)) i := by
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec, dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun l _ => by rw [hQ0]
      rw [hL, hR, hK]
    · -- Column `(k, 1)`: LHS = (Ω *ᵥ star(K_op 0 (u k))) i = -u k i, RHS = -Q i (blockIdx k 0)
      have hR : (Q * Omega) i (blockIdx k 1) = -u k i := by
        rw [hOm_col 1, Fin.sum_univ_two]
        simp [Omega2, hQ0]
      have hL : (Omega * Q.map star) i (blockIdx k 1) = (Omega *ᵥ star (K_op 0 (u k))) i := by
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec, dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun l _ => by rw [hQ1]
      have hKK : Omega *ᵥ star (K_op 0 (u k)) = -u k := by
        simpa [hK] using K_op_K_op 0 (u k)
      rw [hL, hKK, hR, Pi.neg_apply]
  calc
    matSharp Q = -Omega * Q.map star * Omega := rfl
    _ = -(Omega * Q.map star) * Omega := by rw [Matrix.neg_mul]
    _ = -(Q * Omega) * Omega := by rw [hcomm]
    _ = -Q * (Omega * Omega) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = Q := by rw [Omega_mul_self, Matrix.mul_neg, mul_one, neg_neg]

private theorem P_trans_conj_blockDiagMat (idx : Fin 3) (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    P_trans idx * blockDiagMat B * P_trans idx =
      blockDiagMat (fun a => B (Equiv.swap idx 2 a)) := by
  have hB : blockDiagMat B = blockGrid (fun a b => if a = b then B a else 0) := by
    ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    change blockDiagMat B (blockIdx a r) (blockIdx b s) =
      blockGrid (fun a' b' => if a' = b' then B a' else 0) (blockIdx a r) (blockIdx b s)
    simp only [blockDiagMat_apply, blockGrid_apply]
    split_ifs <;> rfl
  have hR : blockDiagMat (fun a => B (Equiv.swap idx 2 a)) =
      blockGrid (fun a b => if a = b then B (Equiv.swap idx 2 a) else 0) := by
    ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    change blockDiagMat (fun a' => B (Equiv.swap idx 2 a')) (blockIdx a r) (blockIdx b s) =
      blockGrid (fun a' b' => if a' = b' then B (Equiv.swap idx 2 a') else 0)
        (blockIdx a r) (blockIdx b s)
    simp only [blockDiagMat_apply, blockGrid_apply]
    split_ifs <;> rfl
  rw [hB, hR, P_trans, blockGrid_mul, blockGrid_mul]
  apply congrArg blockGrid
  funext a b
  rw [Finset.sum_eq_single (Equiv.swap idx 2 a)]
  · rw [Finset.sum_eq_single (Equiv.swap idx 2 a)]
    · simp only [↓reduceIte, one_mul, Equiv.swap_apply_self]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · intro c _ hc; simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro d _ hd
    have h0 : ∑ c : Fin 3, (if Equiv.swap idx 2 a = c then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0) *
        (if c = d then B c else 0) = 0 := by
      rw [Finset.sum_eq_single (Equiv.swap idx 2 a)]
      · simp [Ne.symm hd]
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, Matrix.zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem exists_E_mat_factor_of_not_injective {T : Matrix (Fin 6) (Fin 6) ℂ}
    {lam' : Fin 3 → ℂ} {Q' : Matrix (Fin 6) (Fin 6) ℂ}
    (hQ' : IsSp3 Q')
    (hnorm : ∀ k, ‖lam' k‖ = 1)
    (hT : T = Q' * blockDiagMat (fun k => lam' k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q')
    (hninj : ¬ Function.Injective lam') :
    ∃ (Q₀ : Matrix (Fin 6) (Fin 6) ℂ) (α₁ α₂ : ℝ),
      IsSp3 Q₀ ∧
      T = Q₀ * (star (E_mat α₁ α₂) * star (E_mat α₁ α₂)) * star Q₀ := by
  have hpair : lam' 0 = lam' 1 ∨ lam' 0 = lam' 2 ∨ lam' 1 = lam' 2 := by
    by_contra h
    push Not at h
    apply hninj
    intro a b hab
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · rfl
    · exact absurd hab h.1
    · exact absurd hab h.2.1
    · exact absurd hab.symm h.1
    · rfl
    · exact absurd hab h.2.2
    · exact absurd hab.symm h.2.1
    · exact absurd hab.symm h.2.2
    · rfl
  have hexp : ∀ z : ℂ, ‖z‖ = 1 → Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z := fun z hz => by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  have hmk : ∀ (idx : Fin 3) (μ₁ μ₂ : ℂ), ‖μ₁‖ = 1 → ‖μ₂‖ = 1 →
      (fun a : Fin 3 => lam' (Equiv.swap idx 2 a)) = ![μ₁, μ₁, μ₂] →
      ∃ (Q₀ : Matrix (Fin 6) (Fin 6) ℂ) (α₁ α₂ : ℝ),
        IsSp3 Q₀ ∧
        T = Q₀ * (star (E_mat α₁ α₂) * star (E_mat α₁ α₂)) * star Q₀ := by
    intro idx μ₁ μ₂ hμ₁ hμ₂ hswap
    refine ⟨Q' * P_trans idx, Complex.arg μ₁, Complex.arg μ₂,
      isSp3_mul hQ' (P_trans_mem_Sp3 idx), ?_⟩
    have hE2 : star (E_mat (Complex.arg μ₁) (Complex.arg μ₂)) *
        star (E_mat (Complex.arg μ₁) (Complex.arg μ₂)) =
        blockDiagMat (fun a => ![μ₁, μ₁, μ₂] a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [E_mat, star_phaseDiag, phaseDiag_mul, phaseDiag]
      congr 1; funext a
      have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
      rcases ha with rfl | rfl | rfl
      · simp only [Pi.add_apply, Pi.neg_apply, Matrix.cons_val_zero, neg_neg, add_halves]
        rw [hexp μ₁ hμ₁]
      · simp only [Pi.add_apply, Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg,
          add_halves]
        rw [hexp μ₁ hμ₁]
      · simp only [Pi.add_apply, Pi.neg_apply, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, neg_neg, add_halves]
        rw [hexp μ₂ hμ₂]
    have hPconj : P_trans idx *
        blockDiagMat (fun a => ![μ₁, μ₁, μ₂] a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * P_trans idx =
        blockDiagMat (fun k => lam' k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [P_trans_conj_blockDiagMat]
      congr 1; funext k
      have hk := congrFun hswap (Equiv.swap idx 2 k)
      rw [Equiv.swap_apply_self] at hk
      rw [hk]
    rw [hE2, star_mul, star_P_trans]
    calc
      T = Q' * blockDiagMat (fun k => lam' k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q' := hT
      _ = Q' * (P_trans idx *
            blockDiagMat (fun a => ![μ₁, μ₁, μ₂] a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            P_trans idx) * star Q' := by rw [hPconj]
      _ = Q' * P_trans idx *
            blockDiagMat (fun a => ![μ₁, μ₁, μ₂] a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            (P_trans idx * star Q') := by simp only [Matrix.mul_assoc]
  rcases hpair with h01 | h02 | h12
  · apply hmk 2 (lam' 0) (lam' 2) (hnorm 0) (hnorm 2)
    funext a
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    rcases ha with rfl | rfl | rfl <;> simp [h01]
  · apply hmk 1 (lam' 0) (lam' 1) (hnorm 0) (hnorm 1)
    funext a
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    rcases ha with rfl | rfl | rfl <;> simp [Equiv.swap_apply_def, h02]
  · apply hmk 0 (lam' 1) (lam' 0) (hnorm 1) (hnorm 0)
    funext a
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    rcases ha with rfl | rfl | rfl <;> simp [Equiv.swap_apply_def, h12]

private theorem exists_Q_chart_factor {Q₀ : Matrix (Fin 6) (Fin 6) ℂ} (hQ₀ : IsSp3 Q₀) :
    ∃ (j : Fin 3) (z w : Fin 2 → ℂ) (H : Matrix (Fin 6) (Fin 6) ℂ),
      IsSp3 H ∧
      Q₀ = (P_trans j * Q_chart z w) * H ∧
      ∀ α₁ α₂ : ℝ, E_mat α₁ α₂ * star H = star H * E_mat α₁ α₂ := by
  -- Find a nonzero entry in column `blockIdx 2 0` of `Q₀`
  have hcol_ne : ∃ i : Fin 6, Q₀ i (blockIdx 2 0) ≠ 0 := by
    by_contra h
    push Not at h
    have hdiag := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hQ₀.1) (blockIdx 2 0))
      (blockIdx 2 0)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte] at hdiag
    have hzero : ∑ i : Fin 6, star (Q₀ i (blockIdx 2 0)) * Q₀ i (blockIdx 2 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [h i]
    rw [hzero] at hdiag
    exact zero_ne_one hdiag
  obtain ⟨i₀, hi₀⟩ := hcol_ne
  obtain ⟨⟨j, r₀⟩, rfl⟩ := blockIdx_bijective'.2 i₀
  let Q₁ : Matrix (Fin 6) (Fin 6) ℂ := P_trans j * Q₀
  have hQ₁ : IsSp3 Q₁ := isSp3_mul (P_trans_mem_Sp3 j) hQ₀
  -- Decompose `Q₁` into `3 × 3` grid of `2 × 2` blocks
  let G : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun a b => Matrix.of fun r s => Q₁ (blockIdx a r) (blockIdx b s)
  have hQ₁_grid : Q₁ = blockGrid G := by
    ext i k
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 k
    simp [G]
  let B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun a => G a 2
  have hB_sharp : ∀ a, -Omega2 * (B a).map star * Omega2 = B a := fun a => by
    have h1 := hQ₁.2
    rw [hQ₁_grid, matSharp_blockGrid] at h1
    ext r s
    have := congrFun (congrFun h1 (blockIdx a r)) (blockIdx 2 s)
    simpa [B] using this
  have hB_quat : ∀ a, B a = quatMat (B a 0 0) (B a 1 0) :=
    fun a => eq_quatMat_of_sharp2 (hB_sharp a)
  let rnorm : Fin 3 → ℝ := fun a => ‖B a 0 0‖ ^ 2 + ‖B a 1 0‖ ^ 2
  have hB_mul_star : ∀ a, B a * star (B a) = (rnorm a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro a
    rw [hB_quat a]
    exact quatMat_mul_star _ _
  have hstar_mul_B : ∀ a, star (B a) * B a = (rnorm a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro a
    rw [hB_quat a]
    exact star_quatMat_mul _ _
  -- Check `B 2 r₀ 0 = Q₀ (blockIdx j r₀) (blockIdx 2 0) ≠ 0`
  have hB2_ne : B 2 r₀ 0 ≠ 0 := by
    have hval : Q₁ (blockIdx 2 r₀) (blockIdx 2 0) = Q₀ (blockIdx j r₀) (blockIdx 2 0) := by
      dsimp only [Q₁]
      rw [Matrix.mul_apply, sum_fin6_blockIdx, Finset.sum_eq_single j]
      · simp [P_trans, Matrix.one_apply]
      · intro c _ hc
        apply Finset.sum_eq_zero; intro t _
        simp [P_trans, Ne.symm hc]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simpa [B, G, hval] using hi₀
  have hr2_pos : 0 < rnorm 2 := by
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ rnorm 2 := by dsimp only [rnorm]; positivity
    have h0 : rnorm 2 = 0 := le_antisymm hle hnn
    have hz0 : B 2 0 0 = 0 := by
      have : ‖B 2 0 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖B 2 0 0‖, sq_nonneg ‖B 2 1 0‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hz1 : B 2 1 0 = 0 := by
      have : ‖B 2 1 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖B 2 0 0‖, sq_nonneg ‖B 2 1 0‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hB2_zero : B 2 = 0 := by
      rw [hB_quat 2, hz0, hz1]
      ext r s
      have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
      have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> simp [quatMat]
    exact hB2_ne (by simp [hB2_zero])
  -- Sum of `rnorm` equals 1 from `star Q₁ * Q₁ = 1` at block `(2, 2)`
  have hr_sum : rnorm 0 + rnorm 1 + rnorm 2 = 1 := by
    have hunit := Matrix.mem_unitaryGroup_iff'.mp hQ₁.1
    rw [hQ₁_grid, star_blockGrid, blockGrid_mul] at hunit
    have h22 := congrFun (congrFun hunit (blockIdx 2 0)) (blockIdx 2 0)
    simp only [blockGrid_apply, Matrix.one_apply, ↓reduceIte, Fin.sum_univ_three,
      Matrix.add_apply] at h22
    change (star (B 0) * B 0) 0 0 + (star (B 1) * B 1) 0 0 + (star (B 2) * B 2) 0 0 = 1 at h22
    rw [hstar_mul_B 0, hstar_mul_B 1, hstar_mul_B 2] at h22
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h22
    have hre := congrArg Complex.re h22
    simpa using hre
  -- Define `q₁_mat` and `q₂_mat` and extract `z, w`
  let q₁_mat : Matrix (Fin 2) (Fin 2) ℂ := ((rnorm 2)⁻¹ : ℝ) • (B 0 * star (B 2))
  let q₂_mat : Matrix (Fin 2) (Fin 2) ℂ := ((rnorm 2)⁻¹ : ℝ) • (B 1 * star (B 2))
  have hB2s_sharp : -Omega2 * (star (B 2)).map star * Omega2 = star (B 2) := by
    rw [hB_quat 2, quatMat_star, quatMat_sharp]
  have hq_sharp : ∀ c : ℝ, ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      -Omega2 * A.map star * Omega2 = A →
      -Omega2 * ((c • A).map star) * Omega2 = c • A := fun c A hA => by
    have h1 : (c • A : Matrix (Fin 2) (Fin 2) ℂ) = (c : ℂ) • A := by
      ext r s; simp [Complex.real_smul]
    have h2 : ((c : ℂ) • A).map star = (c : ℂ) • A.map star := by
      ext r s; simp [Complex.conj_ofReal]
    rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul, hA]
  have hmul_sharp : ∀ A C : Matrix (Fin 2) (Fin 2) ℂ,
      -Omega2 * A.map star * Omega2 = A → -Omega2 * C.map star * Omega2 = C →
      -Omega2 * (A * C).map star * Omega2 = A * C := fun A C hA hC => by
    have hOm_neg : Omega2 * (-Omega2) = 1 := by rw [Matrix.mul_neg, Omega2_mul_self, neg_neg]
    calc
      -Omega2 * (A * C).map star * Omega2
        = -Omega2 * (A.map star * C.map star) * Omega2 := by rw [map_star_mul]
      _ = -Omega2 * A.map star * (Omega2 * (-Omega2)) * C.map star * Omega2 := by
            rw [hOm_neg]; simp [Matrix.mul_assoc]
      _ = (-Omega2 * A.map star * Omega2) * (-Omega2 * C.map star * Omega2) := by
            simp [Matrix.mul_assoc]
      _ = A * C := by rw [hA, hC]
  have hq1_sharp : -Omega2 * q₁_mat.map star * Omega2 = q₁_mat :=
    hq_sharp _ _ (hmul_sharp _ _ (hB_sharp 0) hB2s_sharp)
  have hq2_sharp : -Omega2 * q₂_mat.map star * Omega2 = q₂_mat :=
    hq_sharp _ _ (hmul_sharp _ _ (hB_sharp 1) hB2s_sharp)
  let z : Fin 2 → ℂ := ![q₁_mat 0 0, q₁_mat 1 0]
  let w : Fin 2 → ℂ := ![q₂_mat 0 0, q₂_mat 1 0]
  have hq1_eq : quatMat (z 0) (z 1) = q₁_mat := (eq_quatMat_of_sharp2 hq1_sharp).symm
  have hq2_eq : quatMat (w 0) (w 1) = q₂_mat := (eq_quatMat_of_sharp2 hq2_sharp).symm
  -- Compute norms of `z` and `w`
  have hr2_ne : rnorm 2 ≠ 0 := ne_of_gt hr2_pos
  have hq_norm : ∀ a : Fin 3,
      let qm : Matrix (Fin 2) (Fin 2) ℂ := ((rnorm 2)⁻¹ : ℝ) • (B a * star (B 2))
      qm * star qm = ((rnorm a / rnorm 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun a => by
    dsimp only
    have hsmul : (((rnorm 2)⁻¹ : ℝ) • (B a * star (B 2)) : Matrix (Fin 2) (Fin 2) ℂ) =
        (((rnorm 2)⁻¹ : ℝ) : ℂ) • (B a * star (B 2)) := by
      ext r s; simp [Complex.real_smul]
    rw [hsmul, star_smul, star_mul, star_star]
    have hconj : star (((rnorm 2)⁻¹ : ℝ) : ℂ) = (((rnorm 2)⁻¹ : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal]
    rw [hconj, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    calc
      ((((rnorm 2)⁻¹ : ℝ) : ℂ) * (((rnorm 2)⁻¹ : ℝ) : ℂ)) •
          ((B a * star (B 2)) * (B 2 * star (B a)))
        = ((((rnorm 2)⁻¹ : ℝ) : ℂ) * (((rnorm 2)⁻¹ : ℝ) : ℂ)) •
            (B a * (star (B 2) * B 2) * star (B a)) := by simp only [Matrix.mul_assoc]
      _ = ((((rnorm 2)⁻¹ : ℝ) : ℂ) * (((rnorm 2)⁻¹ : ℝ) : ℂ) * (rnorm 2 : ℂ) * (rnorm a : ℂ)) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [hstar_mul_B 2, Matrix.mul_smul, Matrix.smul_mul, mul_one, hB_mul_star a,
              smul_smul, smul_smul]
      _ = ((rnorm a / rnorm 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            congr 1
            have hr2c : (rnorm 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2_ne
            push_cast; field_simp [hr2c]
  have hnz : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = rnorm 0 / rnorm 2 := by
    have h1 := quatMat_mul_star (z 0) (z 1)
    rw [hq1_eq, hq_norm 0] at h1
    have h00 := congrFun (congrFun h1 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
    exact Complex.ofReal_injective h00.symm
  have hnw : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = rnorm 1 / rnorm 2 := by
    have h1 := quatMat_mul_star (w 0) (w 1)
    rw [hq2_eq, hq_norm 1] at h1
    have h00 := congrFun (congrFun h1 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
    exact Complex.ofReal_injective h00.symm
  have hb_inv : (Real.sqrt (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2))⁻¹ =
      Real.sqrt (rnorm 2) := by
    have harg : 1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = (rnorm 2)⁻¹ := by
      have hsum' : 1 + (rnorm 0 / rnorm 2) + (rnorm 1 / rnorm 2) = (rnorm 2)⁻¹ := by
        field_simp [hr2_ne]
        linarith [hr_sum]
      linarith [hnz, hnw, hsum']
    rw [harg, Real.sqrt_inv, inv_inv]
  -- Define unitary `2 × 2` block `U₂ = (√r2)⁻¹ • B 2` and `H = star (Q_chart z w) * Q₁`
  let s2 : ℝ := Real.sqrt (rnorm 2)
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hr2_pos
  have hs2_ne : s2 ≠ 0 := ne_of_gt hs2_pos
  have hs2_sq : s2 ^ 2 = rnorm 2 := Real.sq_sqrt (le_of_lt hr2_pos)
  let U₂ : Matrix (Fin 2) (Fin 2) ℂ := ((s2⁻¹ : ℝ) : ℂ) • B 2
  have hU₂_unit : U₂ * star U₂ = 1 := by
    dsimp only [U₂]
    have hconj : star ((s2⁻¹ : ℝ) : ℂ) = ((s2⁻¹ : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal]
    rw [star_smul, hconj, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hB_mul_star 2, smul_smul]
    have hcoef : ((s2⁻¹ : ℝ) : ℂ) * ((s2⁻¹ : ℝ) : ℂ) * (rnorm 2 : ℂ) = 1 := by
      rw [← hs2_sq]
      have hs2c : (s2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2_ne
      push_cast; field_simp [hs2c]
    rw [hcoef, one_smul]
  let Q_c : Matrix (Fin 6) (Fin 6) ℂ := P_trans j * Q_chart z w
  have hQ_c : IsSp3 Q_c := isSp3_mul (P_trans_mem_Sp3 j) (Q_chart_mem_Sp3 z w)
  let H : Matrix (Fin 6) (Fin 6) ℂ := star (Q_chart z w) * Q₁
  have hH_Sp3 : IsSp3 H := isSp3_mul (isSp3_star (Q_chart_mem_Sp3 z w)) hQ₁
  have hQ₀_eq : Q₀ = Q_c * H := by
    dsimp only [Q_c, H, Q₁]
    calc
      Q₀ = 1 * Q₀ := (one_mul _).symm
      _ = (P_trans j * P_trans j) * Q₀ := by rw [P_trans_mul_self]
      _ = P_trans j * (1 * (P_trans j * Q₀)) := by simp only [Matrix.mul_assoc, one_mul]
      _ = P_trans j * ((Q_chart z w * star (Q_chart z w)) * (P_trans j * Q₀)) := by
            rw [Matrix.mem_unitaryGroup_iff.mp (Q_chart_mem_Sp3 z w).1]
      _ = (P_trans j * Q_chart z w) * (star (Q_chart z w) * (P_trans j * Q₀)) := by
            simp only [Matrix.mul_assoc]
  -- Check last block-column of `Q₁` equals `(last block-column of Q_chart z w) * U₂`
  have hcol2_eq : ∀ (a : Fin 3) (r s : Fin 2),
      Q₁ (blockIdx a r) (blockIdx 2 s) =
        ∑ t : Fin 2, Q_chart z w (blockIdx a r) (blockIdx 2 t) * U₂ t s := by
    intro a r s
    have hblock : B a = (Matrix.of fun r' t' => Q_chart z w (blockIdx a r') (blockIdx 2 t')) * U₂ := by
      have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
      have hqc : ∀ c : Fin 3,
          (Matrix.of fun r' t' => Q_chart z w (blockIdx c r') (blockIdx 2 t')) =
            ((s2 : ℝ) : ℂ) • ![q₁_mat, q₂_mat, (1 : Matrix (Fin 2) (Fin 2) ℂ)] c := fun c => by
        ext r' t'
        have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
        rcases hc with rfl | rfl | rfl <;>
          simp [Q_chart, hb_inv, hq1_eq, hq2_eq, s2]
      rw [hqc a]
      have hs2c : (s2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2_ne
      rcases ha with rfl | rfl | rfl
      · simp only [Matrix.cons_val_zero, U₂, q₁_mat]
        have hsmul : (((rnorm 2)⁻¹ : ℝ) • (B 0 * star (B 2)) : Matrix (Fin 2) (Fin 2) ℂ) =
            (((rnorm 2)⁻¹ : ℝ) : ℂ) • (B 0 * star (B 2)) := by
          ext r' t'; simp [Complex.real_smul]
        rw [hsmul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.mul_assoc, hstar_mul_B 2, Matrix.mul_smul, mul_one, smul_smul]
        have hcoef : ((s2 : ℂ) * (((rnorm 2)⁻¹ : ℝ) : ℂ) * ((s2⁻¹ : ℝ) : ℂ)) * (rnorm 2 : ℂ) = 1 := by
          rw [← hs2_sq]; push_cast; field_simp [hs2c]
        rw [hcoef, one_smul]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, U₂, q₂_mat]
        have hsmul : (((rnorm 2)⁻¹ : ℝ) • (B 1 * star (B 2)) : Matrix (Fin 2) (Fin 2) ℂ) =
            (((rnorm 2)⁻¹ : ℝ) : ℂ) • (B 1 * star (B 2)) := by
          ext r' t'; simp [Complex.real_smul]
        rw [hsmul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.mul_assoc, hstar_mul_B 2, Matrix.mul_smul, mul_one, smul_smul]
        have hcoef : ((s2 : ℂ) * (((rnorm 2)⁻¹ : ℝ) : ℂ) * ((s2⁻¹ : ℝ) : ℂ)) * (rnorm 2 : ℂ) = 1 := by
          rw [← hs2_sq]; push_cast; field_simp [hs2c]
        rw [hcoef, one_smul]
      · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, U₂,
          Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
        have hcoef : ((s2⁻¹ : ℝ) : ℂ) * (s2 : ℂ) = 1 := by push_cast; field_simp [hs2c]
        rw [hcoef, one_smul]
    have := congrFun (congrFun hblock r) s
    simpa [B, G, Matrix.mul_apply] using this
  -- Compute last block-column of `H = star (Q_chart z w) * Q₁`
  have hH_col2 : ∀ (a : Fin 3) (r s : Fin 2),
      H (blockIdx a r) (blockIdx 2 s) = if a = 2 then U₂ r s else 0 := by
    intro a r s
    dsimp only [H]
    rw [Matrix.mul_apply, sum_fin6_blockIdx]
    have hsubst : (∑ c : Fin 3, ∑ u : Fin 2,
        star (Q_chart z w) (blockIdx a r) (blockIdx c u) * Q₁ (blockIdx c u) (blockIdx 2 s)) =
        ∑ t : Fin 2, (star (Q_chart z w) * Q_chart z w) (blockIdx a r) (blockIdx 2 t) * U₂ t s := by
      simp_rw [hcol2_eq, Finset.mul_sum]
      trans (∑ c : Fin 3, ∑ t : Fin 2, ∑ u : Fin 2,
          star (Q_chart z w) (blockIdx a r) (blockIdx c u) *
            (Q_chart z w (blockIdx c u) (blockIdx 2 t) * U₂ t s))
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.mul_apply, sum_fin6_blockIdx, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by ring
    rw [hsubst, Matrix.mem_unitaryGroup_iff'.mp (Q_chart_mem_Sp3 z w).1]
    simp only [Matrix.one_apply, blockIdx_eq_iff']
    by_cases ha : a = 2
    · subst ha
      simp only [true_and, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
    · simp [ha]
  -- Deduce last block-row of `H` vanishes off `(2, 2)` from unitarity `H * star H = 1`
  have hH_row2 : ∀ (b : Fin 3) (r s : Fin 2), b ≠ 2 → H (blockIdx 2 r) (blockIdx b s) = 0 := by
    intro b r s hb
    have hdiag := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hH_Sp3.1) (blockIdx 2 r))
      (blockIdx 2 r)
    rw [Matrix.mul_apply, sum_fin6_blockIdx, Matrix.one_apply] at hdiag
    simp only [↓reduceIte, Matrix.star_apply] at hdiag
    have h2term : (∑ t : Fin 2, H (blockIdx 2 r) (blockIdx 2 t) *
        star (H (blockIdx 2 r) (blockIdx 2 t))) = 1 := by
      have hU2_rr := congrFun (congrFun hU₂_unit r) r
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte] at hU2_rr
      simpa [hH_col2 2] using hU2_rr
    have hsplit : ∑ c : Fin 3, ∑ t : Fin 2,
        H (blockIdx 2 r) (blockIdx c t) * star (H (blockIdx 2 r) (blockIdx c t)) =
        (∑ t : Fin 2, H (blockIdx 2 r) (blockIdx 0 t) * star (H (blockIdx 2 r) (blockIdx 0 t))) +
        (∑ t : Fin 2, H (blockIdx 2 r) (blockIdx 1 t) * star (H (blockIdx 2 r) (blockIdx 1 t))) +
        (∑ t : Fin 2, H (blockIdx 2 r) (blockIdx 2 t) * star (H (blockIdx 2 r) (blockIdx 2 t))) := by
      rw [Fin.sum_univ_three]
    rw [hsplit, h2term] at hdiag
    have hzero_c : (∑ t : Fin 2, H (blockIdx 2 r) (blockIdx 0 t) *
        star (H (blockIdx 2 r) (blockIdx 0 t))) +
        (∑ t : Fin 2, H (blockIdx 2 r) (blockIdx 1 t) *
        star (H (blockIdx 2 r) (blockIdx 1 t))) = 0 := by
      linear_combination hdiag
    have hre := congrArg Complex.re hzero_c
    have hterm : ∀ c t, (H (blockIdx 2 r) (blockIdx c t) *
        star (H (blockIdx 2 r) (blockIdx c t))).re = ‖H (blockIdx 2 r) (blockIdx c t)‖ ^ 2 :=
      fun c t => by rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.re_sum, hterm, Complex.zero_re] at hre
    have h0_nn : 0 ≤ ∑ t : Fin 2, ‖H (blockIdx 2 r) (blockIdx 0 t)‖ ^ 2 :=
      Finset.sum_nonneg fun t _ => sq_nonneg _
    have h1_nn : 0 ≤ ∑ t : Fin 2, ‖H (blockIdx 2 r) (blockIdx 1 t)‖ ^ 2 :=
      Finset.sum_nonneg fun t _ => sq_nonneg _
    have hcb : b = 0 ∨ b = 1 := by
      have : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hb
    have hsum_b : ∑ t : Fin 2, ‖H (blockIdx 2 r) (blockIdx b t)‖ ^ 2 = 0 := by
      rcases hcb with rfl | rfl <;> linarith
    have hs_zero : ‖H (blockIdx 2 r) (blockIdx b s)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg _)).mp hsum_b s (Finset.mem_univ s)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs_zero)
  -- Show `E_mat α₁ α₂` commutes with `star H`
  refine ⟨j, z, w, H, hH_Sp3, hQ₀_eq, fun α₁ α₂ => ?_⟩
  ext i k
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 k
  change (E_mat α₁ α₂ * star H) (blockIdx a r) (blockIdx b s) =
    (star H * E_mat α₁ α₂) (blockIdx a r) (blockIdx b s)
  let e : Fin 3 → ℂ := fun c =>
    Complex.exp (Complex.I * ((![-(α₁ / 2), -(α₁ / 2), -(α₂ / 2)] c : ℝ) : ℂ))
  have hLHS : (E_mat α₁ α₂ * star H) (blockIdx a r) (blockIdx b s) =
      e a * star (H (blockIdx b s) (blockIdx a r)) := by
    rw [Matrix.mul_apply, sum_fin6_blockIdx, Finset.sum_eq_single a]
    · simp only [E_mat, phaseDiag, blockDiagMat_apply, ↓reduceIte, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, Matrix.star_apply, e]
    · intro c _ hc
      apply Finset.sum_eq_zero; intro t _
      simp [E_mat, phaseDiag, Ne.symm hc]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hRHS : (star H * E_mat α₁ α₂) (blockIdx a r) (blockIdx b s) =
      star (H (blockIdx b s) (blockIdx a r)) * e b := by
    rw [Matrix.mul_apply, sum_fin6_blockIdx, Finset.sum_eq_single b]
    · simp only [E_mat, phaseDiag, blockDiagMat_apply, ↓reduceIte, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, Matrix.star_apply, e]
    · intro c _ hc
      apply Finset.sum_eq_zero; intro t _
      simp [E_mat, phaseDiag, hc]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [hLHS, hRHS]
  by_cases ha2 : a = 2 <;> by_cases hb2 : b = 2
  · subst ha2; subst hb2; ring
  · subst ha2
    have h0 : H (blockIdx b s) (blockIdx 2 r) = 0 := by rw [hH_col2]; simp [hb2]
    simp [h0]
  · subst hb2
    have h0 : H (blockIdx 2 s) (blockIdx a r) = 0 := hH_row2 a s r ha2
    simp [h0]
  · have hea : e a = e b := by
      have ha' : a = 0 ∨ a = 1 := by
        have : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl ha2
      have hb' : b = 0 ∨ b = 1 := by
        have : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hb2
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [e]
    rw [hea]; ring

/-- Covering theorem: every degenerate `U ∈ U(6) \ G` lies in the image of `Psi_map R₀ j`
for some `R₀` in the finite Cayley atlas `S` of `Sp(3)` and some `j : Fin 3`. -/
theorem not_isNonDegen_mem_range_Psi
    {S : Finset (Matrix (Fin 6) (Fin 6) ℂ)}
    (hS_cover : ∀ R : Matrix (Fin 6) (Fin 6) ℂ, IsSp3 R →
      ∃ R₀ ∈ S, ∃ A : Matrix (Fin 6) (Fin 6) ℂ, IsSp3Alg A ∧ R = R₀ * cayley A)
    {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ)
    (hnd : ¬ IsNonDegen U) :
    ∃ R₀ ∈ S, ∃ (j : Fin 3) (x : Fin 35 → ℝ), U = Psi_map R₀ j x := by
  unfold IsNonDegen at hnd
  push Not at hnd
  obtain ⟨p, lam, Q_init, hQ_init, hTp, hlam_ninj⟩ := hnd
  let V : Matrix (Fin 6) (Fin 6) ℂ := D_psi p * U * D_phi p
  have hV : V ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (D_psi_mem_unitaryGroup p) hU) (D_phi_mem_unitaryGroup p)
  let T : Matrix (Fin 6) (Fin 6) ℂ := star V * matSharp V
  have hT_eq_op : T = T_op V 0 0 := by simp [T, T_op]
  have hT_sim : T = star (D_phi p) * T_param U p * D_phi p := star_V_mul_matSharp_V U p
  have hT_unit : T ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
    rw [hT_eq_op]; exact T_op_mem_unitaryGroup hV 0 0
  have hTK : ∀ v, T *ᵥ K_op 0 v = K_op 0 (star T *ᵥ v) := by
    rw [hT_eq_op]; exact T_op_mulVec_K_op V 0 0
  obtain ⟨lam', u', Q', hQ'_unit, hQ'0, hQ'1, hlam'_norm, hu'_eig, _, hT_diag'⟩ :=
    exists_kramers_orthonormal_eigenvectors hT_unit 0 hTK
  have hu'_norm : ∀ k, dotProduct (star (u' k)) (u' k) = 1 := fun k => by
    have hdiag := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hQ'_unit) (blockIdx k 0))
      (blockIdx k 0)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte] at hdiag
    simpa only [dotProduct, Pi.star_apply, hQ'0] using hdiag
  have hQ'_Sp3 : IsSp3 Q' := kramers_Q_isSp3 hQ'_unit hQ'0 hQ'1
  -- Deduce `¬ Function.Injective lam'` from `¬ Function.Injective lam`
  have hlam'_ninj : ¬ Function.Injective lam' := by
    have h2vals : ∃ c₁ c₂ : ℂ, ∀ a : Fin 3, lam a = c₁ ∨ lam a = c₂ := by
      have hpair : lam 0 = lam 1 ∨ lam 0 = lam 2 ∨ lam 1 = lam 2 := by
        by_contra h; push Not at h; apply hlam_ninj
        intro a b hab
        have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
        have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · rfl
        · exact absurd hab h.1
        · exact absurd hab h.2.1
        · exact absurd hab.symm h.1
        · rfl
        · exact absurd hab h.2.2
        · exact absurd hab.symm h.2.1
        · exact absurd hab.symm h.2.2
        · rfl
      rcases hpair with h01 | h02 | h12
      · refine ⟨lam 0, lam 2, fun a => ?_⟩
        have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
        rcases ha with rfl | rfl | rfl <;> simp [h01]
      · refine ⟨lam 0, lam 1, fun a => ?_⟩
        have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
        rcases ha with rfl | rfl | rfl <;> simp [h02]
      · refine ⟨lam 1, lam 0, fun a => ?_⟩
        have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
        rcases ha with rfl | rfl | rfl <;> simp [h12]
    obtain ⟨c₁, c₂, hc⟩ := h2vals
    let Q_sim : Matrix (Fin 6) (Fin 6) ℂ := star (D_phi p) * Q_init
    have hQ_sim : Q_sim ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
      Submonoid.mul_mem _ (Unitary.star_mem (D_phi_mem_unitaryGroup p)) hQ_init
    have hT_sim_diag : T = Q_sim *
        blockDiagMat (fun a => lam a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q_sim := by
      rw [hT_sim, hTp]
      simp only [Q_sim, star_mul, star_star, Matrix.mul_assoc]
    have hshift : ∀ c : ℂ, T - c • (1 : Matrix (Fin 6) (Fin 6) ℂ) =
        Q_sim * blockDiagMat (fun a => (lam a - c) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          star Q_sim := fun c => by
      have h1 : c • (1 : Matrix (Fin 6) (Fin 6) ℂ) =
          Q_sim * blockDiagMat (fun _ => c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q_sim := by
        have hbd : blockDiagMat (fun _ : Fin 3 => c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
            c • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
          ext i k
          obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
          obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 k
          change blockDiagMat (fun _ => c • 1) (blockIdx a r) (blockIdx b s) =
            (c • (1 : Matrix (Fin 6) (Fin 6) ℂ)) (blockIdx a r) (blockIdx b s)
          simp only [blockDiagMat_apply, Matrix.smul_apply, Matrix.one_apply, blockIdx_eq_iff',
            smul_eq_mul]
          by_cases hab : a = b <;> simp [hab]
        rw [hbd, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          Matrix.mem_unitaryGroup_iff.mp hQ_sim]
      have hsub : blockDiagMat (fun a => lam a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
          blockDiagMat (fun _ => c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          blockDiagMat (fun a => (lam a - c) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
        ext i k
        obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
        obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 k
        change (blockDiagMat (fun a' => lam a' • 1) - blockDiagMat (fun _ => c • 1))
            (blockIdx a r) (blockIdx b s) =
          blockDiagMat (fun a' => (lam a' - c) • 1) (blockIdx a r) (blockIdx b s)
        simp only [Matrix.sub_apply, blockDiagMat_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hab : a = b
        · subst hab; simp [sub_mul]
        · simp [hab]
      rw [hT_sim_diag, h1, ← Matrix.sub_mul, ← Matrix.mul_sub, hsub]
    have hpoly_zero : (T - c₁ • (1 : Matrix (Fin 6) (Fin 6) ℂ)) *
        (T - c₂ • (1 : Matrix (Fin 6) (Fin 6) ℂ)) = 0 := by
      rw [hshift c₁, hshift c₂]
      have hprod :
          (Q_sim * blockDiagMat (fun a => (lam a - c₁) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q_sim) *
          (Q_sim * blockDiagMat (fun a => (lam a - c₂) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q_sim) =
          Q_sim * blockDiagMat (fun a => ((lam a - c₁) * (lam a - c₂)) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q_sim := by
        calc
          _ = Q_sim * blockDiagMat (fun a => (lam a - c₁) • 1) * (star Q_sim * Q_sim) *
                blockDiagMat (fun a => (lam a - c₂) • 1) * star Q_sim := by
                simp only [Matrix.mul_assoc]
          _ = Q_sim * (blockDiagMat (fun a => (lam a - c₁) • 1) *
                blockDiagMat (fun a => (lam a - c₂) • 1)) * star Q_sim := by
                rw [Matrix.mem_unitaryGroup_iff'.mp hQ_sim, mul_one]
                simp only [Matrix.mul_assoc]
          _ = _ := by
                rw [blockDiagMat_mul]
                have hinner :
                    blockDiagMat (fun a => (lam a - c₁) • (1 : Matrix (Fin 2) (Fin 2) ℂ) *
                      (lam a - c₂) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
                    blockDiagMat (fun a => ((lam a - c₁) * (lam a - c₂)) •
                      (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
                  apply congrArg blockDiagMat; funext a
                  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one]
                rw [hinner]
      rw [hprod]
      have hbd0 : blockDiagMat (fun a => ((lam a - c₁) * (lam a - c₂)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
        ext i k
        obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
        obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 k
        change blockDiagMat (fun a' => ((lam a' - c₁) * (lam a' - c₂)) • 1)
            (blockIdx a r) (blockIdx b s) = 0
        have ha0 : (lam a - c₁) * (lam a - c₂) = 0 := by
          rcases hc a with h1 | h1 <;> simp [h1]
        simp [ha0]
      rw [hbd0, Matrix.mul_zero, Matrix.zero_mul]
    have hmem2 : ∀ k : Fin 3, lam' k = c₁ ∨ lam' k = c₂ := fun k => by
      have hv : ((T - c₁ • 1) * (T - c₂ • 1)) *ᵥ u' k = 0 := by rw [hpoly_zero, Matrix.zero_mulVec]
      have heval : ((T - c₁ • 1) * (T - c₂ • 1)) *ᵥ u' k =
          ((lam' k - c₁) * (lam' k - c₂)) • u' k := by
        rw [← Matrix.mulVec_mulVec]
        have hstep : ∀ c : ℂ, (T - c • (1 : Matrix (Fin 6) (Fin 6) ℂ)) *ᵥ u' k =
            (lam' k - c) • u' k := fun c => by
          rw [Matrix.sub_mulVec, hu'_eig k, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
        rw [hstep c₂, Matrix.mulVec_smul, hstep c₁, smul_smul, mul_comm]
      rw [heval] at hv
      have hu_ne : u' k ≠ 0 := by
        intro h0
        have h1 := hu'_norm k
        rw [h0] at h1
        simp [dotProduct] at h1
      have hsc : (lam' k - c₁) * (lam' k - c₂) = 0 := (smul_eq_zero.mp hv).resolve_right hu_ne
      rcases mul_eq_zero.mp hsc with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    intro hinj
    rcases hmem2 0 with h0 | h0 <;> rcases hmem2 1 with h1 | h1 <;> rcases hmem2 2 with h2 | h2
    · exact (by decide : (0 : Fin 3) ≠ 1) (hinj (h0.trans h1.symm))
    · exact (by decide : (0 : Fin 3) ≠ 1) (hinj (h0.trans h1.symm))
    · exact (by decide : (0 : Fin 3) ≠ 2) (hinj (h0.trans h2.symm))
    · exact (by decide : (1 : Fin 3) ≠ 2) (hinj (h1.trans h2.symm))
    · exact (by decide : (1 : Fin 3) ≠ 2) (hinj (h1.trans h2.symm))
    · exact (by decide : (0 : Fin 3) ≠ 2) (hinj (h0.trans h2.symm))
    · exact (by decide : (0 : Fin 3) ≠ 1) (hinj (h0.trans h1.symm))
    · exact (by decide : (0 : Fin 3) ≠ 1) (hinj (h0.trans h1.symm))
  -- Permute blocks so repeated eigenvalue sits in blocks 0 and 1
  obtain ⟨Q₀, α₁, α₂, hQ₀_Sp3, hT_E⟩ :=
    exists_E_mat_factor_of_not_injective hQ'_Sp3 hlam'_norm hT_diag' hlam'_ninj
  -- Define `W₀ = E_mat α₁ α₂ * star Q₀` and `R_full = V * star W₀ ∈ Sp(3)`
  let W₀ : Matrix (Fin 6) (Fin 6) ℂ := E_mat α₁ α₂ * star Q₀
  have hW₀_unit : W₀ ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
    Submonoid.mul_mem _ (E_mat_mem_unitaryGroup α₁ α₂) (Unitary.star_mem hQ₀_Sp3.1)
  have hW₀_T : star W₀ * matSharp W₀ = T := by
    dsimp only [W₀]
    rw [star_mul, star_star, matSharp_mul, E_mat, matSharp_phaseDiag, (isSp3_star hQ₀_Sp3).2]
    rw [hT_E, E_mat]
    simp only [Matrix.mul_assoc]
  let R_full : Matrix (Fin 6) (Fin 6) ℂ := V * star W₀
  have hR_full_Sp3 : IsSp3 R_full := by
    refine ⟨Submonoid.mul_mem _ hV (Unitary.star_mem hW₀_unit), ?_⟩
    have hstep : matSharp V = R_full * matSharp W₀ := by
      calc
        matSharp V = (V * star V) * matSharp V := by
            rw [Matrix.mem_unitaryGroup_iff.mp hV, one_mul]
        _ = V * (star V * matSharp V) := by rw [Matrix.mul_assoc]
        _ = V * (star W₀ * matSharp W₀) := by change V * T = _; rw [← hW₀_T]
        _ = R_full * matSharp W₀ := by rw [← Matrix.mul_assoc]
    calc
      matSharp R_full = matSharp V * matSharp (star W₀) := matSharp_mul V (star W₀)
      _ = (R_full * matSharp W₀) * star (matSharp W₀) := by rw [hstep, star_matSharp]
      _ = R_full * (matSharp W₀ * star (matSharp W₀)) := by rw [Matrix.mul_assoc]
      _ = R_full := by rw [Matrix.mem_unitaryGroup_iff.mp (matSharp_mem_unitaryGroup hW₀_unit), mul_one]
  -- Factor `Q₀ = (P_trans j * Q_chart z w) * H` where `H ∈ Sp(3)` commutes with `E_mat α₁ α₂`
  obtain ⟨j, z, w, H, hH_Sp3, hQ₀_fac, hE_comm⟩ := exists_Q_chart_factor hQ₀_Sp3
  let R_new : Matrix (Fin 6) (Fin 6) ℂ := R_full * star H
  have hR_new_Sp3 : IsSp3 R_new := isSp3_mul hR_full_Sp3 (isSp3_star hH_Sp3)
  obtain ⟨R₀, hR₀_mem, A, hA_alg, hR_new_eq⟩ := hS_cover R_new hR_new_Sp3
  obtain ⟨v_A, hv_A⟩ := sp3Param_surj hA_alg
  let x : Fin 35 → ℝ := pack35 v_A α₁ α₂ z w p
  refine ⟨R₀, hR₀_mem, j, x, ?_⟩
  have hV_eq : V = R_new * E_mat α₁ α₂ * star (P_trans j * Q_chart z w) := by
    calc
      V = V * 1 := (mul_one _).symm
      _ = V * (star W₀ * W₀) := by rw [Matrix.mem_unitaryGroup_iff'.mp hW₀_unit]
      _ = R_full * (E_mat α₁ α₂ * star Q₀) := by rw [← Matrix.mul_assoc]
      _ = R_full * (E_mat α₁ α₂ * (star H * star (P_trans j * Q_chart z w))) := by
            rw [hQ₀_fac, star_mul]
      _ = R_full * ((E_mat α₁ α₂ * star H) * star (P_trans j * Q_chart z w)) := by
            simp only [Matrix.mul_assoc]
      _ = R_full * ((star H * E_mat α₁ α₂) * star (P_trans j * Q_chart z w)) := by
            rw [hE_comm α₁ α₂]
      _ = R_new * E_mat α₁ α₂ * star (P_trans j * Q_chart z w) := by
            simp only [R_new, Matrix.mul_assoc]
  have hU_eq : U = star (D_psi p) * V * star (D_phi p) := by
    dsimp only [V]
    calc
      U = 1 * U * 1 := by simp
      _ = (star (D_psi p) * D_psi p) * U * (D_phi p * star (D_phi p)) := by
            rw [Matrix.mem_unitaryGroup_iff'.mp (D_psi_mem_unitaryGroup p),
              Matrix.mem_unitaryGroup_iff.mp (D_phi_mem_unitaryGroup p)]
      _ = star (D_psi p) * (D_psi p * U * D_phi p) * star (D_phi p) := by
            simp only [Matrix.mul_assoc]
  rw [hU_eq, hV_eq, hR_new_eq, ← hv_A]
  simp only [Psi_map, x, unpackV_pack35, unpackA1_pack35, unpackA2_pack35,
    unpackZ_pack35, unpackW_pack35, unpackP_pack35, Matrix.mul_assoc]

/-! ### Part 3: Entrywise Differentiability over `ℝ` -/

/-- Entrywise Fréchet differentiability over `ℝ` for matrix-valued maps. -/
def EntryDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → Matrix (Fin 6) (Fin 6) ℂ) (x₀ : E) : Prop :=
  ∀ i j : Fin 6, DifferentiableAt ℝ (fun x => M x i j) x₀

theorem entryDiffAt_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Matrix (Fin 6) (Fin 6) ℂ) (x₀ : E) :
    EntryDiffAt (fun _ : E => C) x₀ :=
  fun i j => differentiableAt_const (C i j)

theorem entryDiffAt_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Matrix (Fin 6) (Fin 6) ℂ} {x₀ : E}
    (hA : EntryDiffAt A x₀) (hB : EntryDiffAt B x₀) :
    EntryDiffAt (fun x => A x + B x) x₀ :=
  fun i j => (hA i j).add (hB i j)

theorem entryDiffAt_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Matrix (Fin 6) (Fin 6) ℂ} {x₀ : E}
    (hA : EntryDiffAt A x₀) (hB : EntryDiffAt B x₀) :
    EntryDiffAt (fun x => A x - B x) x₀ :=
  fun i j => (hA i j).sub (hB i j)

theorem entryDiffAt_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Matrix (Fin 6) (Fin 6) ℂ} {x₀ : E}
    (hA : EntryDiffAt A x₀) (hB : EntryDiffAt B x₀) :
    EntryDiffAt (fun x => A x * B x) x₀ := by
  intro i j
  have h : (fun x => (A x * B x) i j) = ∑ k : Fin 6, fun x => A x i k * B x k j := by
    funext x; simp [Matrix.mul_apply]
  rw [h]
  exact DifferentiableAt.sum fun k _ => (hA i k).mul (hB k j)

theorem entryDiffAt_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin 6) (Fin 6) ℂ} {x₀ : E}
    (hA : EntryDiffAt A x₀) :
    EntryDiffAt (fun x => star (A x)) x₀ := fun i j => by
  have h : (fun x => (star (A x)) i j) = fun x => Complex.conjCLE (A x j i) := by
    funext x; simp [Matrix.star_apply]
  rw [h]
  exact Complex.conjCLE.differentiableAt.comp x₀ (hA j i)

private theorem differentiableAt_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → E → ℂ} {x₀ : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x₀) :
    DifferentiableAt ℝ (fun x => ∏ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have h : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [h]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem differentiableAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin 6) (Fin 6) ℂ} {x₀ : E}
    (hA : EntryDiffAt A x₀) :
    DifferentiableAt ℝ (fun x => (A x).det) x₀ := by
  have h : (fun x => (A x).det) =
      ∑ σ : Equiv.Perm (Fin 6), fun x =>
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 6, A x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    simp [Units.smul_def, zsmul_eq_mul]
  rw [h]
  refine DifferentiableAt.sum fun σ _ => ?_
  exact (differentiableAt_const _).mul
    (differentiableAt_finset_prod fun i _ => hA (σ i) i)

theorem entryDiffAt_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin 6) (Fin 6) ℂ} {x₀ : E}
    (hA : EntryDiffAt A x₀) (hdet : (A x₀).det ≠ 0) :
    EntryDiffAt (fun x => (A x)⁻¹) x₀ := by
  intro i j
  have h : (fun x => (A x)⁻¹ i j) =
      fun x => Ring.inverse (A x).det * ((A x).updateRow j (Pi.single i (1 : ℂ))).det := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  rw [h]
  have hdet_inv : DifferentiableAt ℝ (fun x => Ring.inverse (A x).det) x₀ :=
    (differentiableAt_det hA).inverse (isUnit_iff_ne_zero.mpr hdet)
  have hupd : EntryDiffAt (fun x => (A x).updateRow j (Pi.single i (1 : ℂ))) x₀ := by
    intro r s
    by_cases hr : r = j
    · subst hr
      have h1 : (fun x => (A x).updateRow r (Pi.single i (1 : ℂ)) r s) =
          fun _ : E => (Pi.single i (1 : ℂ) : Fin 6 → ℂ) s := by
        funext x; simp [Matrix.updateRow_self]
      rw [h1]; exact differentiableAt_const _
    · have h1 : (fun x => (A x).updateRow j (Pi.single i (1 : ℂ)) r s) = fun x => A x r s := by
        funext x; simp [Matrix.updateRow_ne hr]
      rw [h1]; exact hA r s
  exact hdet_inv.mul (differentiableAt_det hupd)

theorem entryDiffAt_cayley {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin 6) (Fin 6) ℂ} {x₀ : E}
    (hA : EntryDiffAt A x₀) (hdet : (1 + A x₀).det ≠ 0) :
    EntryDiffAt (fun x => cayley (A x)) x₀ :=
  entryDiffAt_mul
    (entryDiffAt_sub (entryDiffAt_const 1 x₀) hA)
    (entryDiffAt_inv (entryDiffAt_add (entryDiffAt_const 1 x₀) hA) hdet)

private theorem differentiableAt_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} (hf : DifferentiableAt ℝ f x₀) :
    DifferentiableAt ℝ (fun x => (f x : ℂ)) x₀ :=
  Complex.ofRealCLM.differentiableAt.comp x₀ hf

private theorem differentiableAt_cexp_I_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} (hf : DifferentiableAt ℝ f x₀) :
    DifferentiableAt ℝ (fun x => Complex.exp (Complex.I * (f x : ℂ))) x₀ := by
  have hexp_c : DifferentiableAt ℂ Complex.exp (Complex.I * (f x₀ : ℂ)) :=
    Complex.differentiable_exp.differentiableAt
  have hexp : DifferentiableAt ℝ Complex.exp (Complex.I * (f x₀ : ℂ)) :=
    hexp_c.restrictScalars ℝ
  exact hexp.comp x₀ ((differentiableAt_const Complex.I).mul (differentiableAt_ofReal_comp hf))

theorem entryDiffAt_phaseDiag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : E → Fin 3 → ℝ} {x₀ : E}
    (hθ : ∀ a : Fin 3, DifferentiableAt ℝ (fun x => θ x a) x₀) :
    EntryDiffAt (fun x => phaseDiag (θ x)) x₀ := by
  intro i j
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
  change DifferentiableAt ℝ (fun x => phaseDiag (θ x) (blockIdx a r) (blockIdx b s)) x₀
  by_cases hab : a = b
  · subst hab
    by_cases hrs : r = s
    · subst hrs
      have h : (fun x => phaseDiag (θ x) (blockIdx a r) (blockIdx a r)) =
          fun x => Complex.exp (Complex.I * (θ x a : ℂ)) := by
        funext x; simp [phaseDiag]
      rw [h]; exact differentiableAt_cexp_I_ofReal (hθ a)
    · have h : (fun x => phaseDiag (θ x) (blockIdx a r) (blockIdx a s)) = fun _ => 0 := by
        funext x; simp [phaseDiag, hrs]
      rw [h]; exact differentiableAt_const 0
  · have h : (fun x => phaseDiag (θ x) (blockIdx a r) (blockIdx b s)) = fun _ => 0 := by
      funext x; simp [phaseDiag, hab]
    rw [h]; exact differentiableAt_const 0

private theorem differentiableAt_coord {n : ℕ} (k : Fin n) (x₀ : Fin n → ℝ) :
    DifferentiableAt ℝ (fun x : Fin n → ℝ => x k) x₀ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).differentiableAt

private theorem differentiableAt_quatMat_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z₁ z₂ : E → ℂ} {x₀ : E}
    (hz₁ : DifferentiableAt ℝ z₁ x₀) (hz₂ : DifferentiableAt ℝ z₂ x₀) (r s : Fin 2) :
    DifferentiableAt ℝ (fun x => quatMat (z₁ x) (z₂ x) r s) x₀ := by
  have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
  have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · simpa [quatMat] using hz₁
  · have h : (fun x => quatMat (z₁ x) (z₂ x) 0 1) = fun x => -(Complex.conjCLE (z₂ x)) := by
      funext x; simp [quatMat]
    rw [h]; exact (Complex.conjCLE.differentiableAt.comp x₀ hz₂).neg
  · simpa [quatMat] using hz₂
  · have h : (fun x => quatMat (z₁ x) (z₂ x) 1 1) = fun x => Complex.conjCLE (z₁ x) := by
      funext x; simp [quatMat]
    rw [h]; exact Complex.conjCLE.differentiableAt.comp x₀ hz₁

private theorem entryDiffAt_blockGrid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ} {x₀ : E}
    (hB : ∀ a b r s, DifferentiableAt ℝ (fun x => B x a b r s) x₀) :
    EntryDiffAt (fun x => blockGrid (B x)) x₀ := by
  intro i j
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
  change DifferentiableAt ℝ (fun x => blockGrid (B x) (blockIdx a r) (blockIdx b s)) x₀
  have h : (fun x => blockGrid (B x) (blockIdx a r) (blockIdx b s)) = fun x => B x a b r s := by
    funext x; exact blockGrid_apply (B x) a b r s
  rw [h]; exact hB a b r s

theorem entryDiffAt_sp3Param_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → Fin 21 → ℝ} {x₀ : E}
    (hv : ∀ k : Fin 21, DifferentiableAt ℝ (fun x => v x k) x₀) :
    EntryDiffAt (fun x => sp3Param (v x)) x₀ := by
  unfold sp3Param
  apply entryDiffAt_blockGrid
  intro a b r s
  have hI : ∀ k, DifferentiableAt ℝ (fun x => Complex.I * (v x k : ℂ)) x₀ := fun k =>
    (differentiableAt_const Complex.I).mul (differentiableAt_ofReal_comp (hv k))
  have hC : ∀ k l, DifferentiableAt ℝ (fun x => (v x k : ℂ) + Complex.I * (v x l : ℂ)) x₀ :=
    fun k l => (differentiableAt_ofReal_comp (hv k)).add (hI l)
  have hneg_star : ∀ {f : E → Matrix (Fin 2) (Fin 2) ℂ},
      (∀ r' s', DifferentiableAt ℝ (fun x => f x r' s') x₀) →
      DifferentiableAt ℝ (fun x => (-star (f x)) r s) x₀ := fun {f} hf => by
    have h : (fun x => (-star (f x)) r s) = fun x => -(Complex.conjCLE (f x s r)) := by
      funext x; simp [Matrix.star_apply]
    rw [h]; exact (Complex.conjCLE.differentiableAt.comp x₀ (hf s r)).neg
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  · exact differentiableAt_quatMat_entry (hI 0) (hC 1 2) r s
  · exact differentiableAt_quatMat_entry (hC 9 10) (hC 11 12) r s
  · exact differentiableAt_quatMat_entry (hC 13 14) (hC 15 16) r s
  · exact hneg_star (fun r' s' => differentiableAt_quatMat_entry (hC 9 10) (hC 11 12) r' s')
  · exact differentiableAt_quatMat_entry (hI 3) (hC 4 5) r s
  · exact differentiableAt_quatMat_entry (hC 17 18) (hC 19 20) r s
  · exact hneg_star (fun r' s' => differentiableAt_quatMat_entry (hC 13 14) (hC 15 16) r' s')
  · exact hneg_star (fun r' s' => differentiableAt_quatMat_entry (hC 17 18) (hC 19 20) r' s')
  · exact differentiableAt_quatMat_entry (hI 6) (hC 7 8) r s

theorem entryDiffAt_Q_chart_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z w : E → Fin 2 → ℂ} {x₀ : E}
    (hz : ∀ k : Fin 2, DifferentiableAt ℝ (fun x => z x k) x₀)
    (hw : ∀ k : Fin 2, DifferentiableAt ℝ (fun x => w x k) x₀) :
    EntryDiffAt (fun x => Q_chart (z x) (w x)) x₀ := by
  have hnorm_sq : ∀ {f : E → ℂ}, DifferentiableAt ℝ f x₀ →
      DifferentiableAt ℝ (fun x => ‖f x‖ ^ 2) x₀ := fun {f} hf => by
    have h : (fun x => ‖f x‖ ^ 2) = fun x => Complex.reCLM (f x) * Complex.reCLM (f x) +
        Complex.imCLM (f x) * Complex.imCLM (f x) := by
      funext x; rw [Complex.sq_norm, Complex.normSq_apply]; rfl
    rw [h]
    have hre := Complex.reCLM.differentiableAt.comp x₀ hf
    have him := Complex.imCLM.differentiableAt.comp x₀ hf
    exact (hre.mul hre).add (him.mul him)
  have hA_arg : DifferentiableAt ℝ (fun x => 1 + ‖z x 0‖ ^ 2 + ‖z x 1‖ ^ 2) x₀ :=
    ((differentiableAt_const 1).add (hnorm_sq (hz 0))).add (hnorm_sq (hz 1))
  have hB_arg : DifferentiableAt ℝ
      (fun x => 1 + ‖z x 0‖ ^ 2 + ‖z x 1‖ ^ 2 + ‖w x 0‖ ^ 2 + ‖w x 1‖ ^ 2) x₀ :=
    (hA_arg.add (hnorm_sq (hw 0))).add (hnorm_sq (hw 1))
  have ha_pos : 0 < 1 + ‖z x₀ 0‖ ^ 2 + ‖z x₀ 1‖ ^ 2 := by positivity
  have hb_pos : 0 < 1 + ‖z x₀ 0‖ ^ 2 + ‖z x₀ 1‖ ^ 2 + ‖w x₀ 0‖ ^ 2 + ‖w x₀ 1‖ ^ 2 := by positivity
  have ha_diff : DifferentiableAt ℝ (fun x => Real.sqrt (1 + ‖z x 0‖ ^ 2 + ‖z x 1‖ ^ 2)) x₀ :=
    hA_arg.sqrt (ne_of_gt ha_pos)
  have hb_diff : DifferentiableAt ℝ
      (fun x => Real.sqrt (1 + ‖z x 0‖ ^ 2 + ‖z x 1‖ ^ 2 + ‖w x 0‖ ^ 2 + ‖w x 1‖ ^ 2)) x₀ :=
    hB_arg.sqrt (ne_of_gt hb_pos)
  have ha_ne : Real.sqrt (1 + ‖z x₀ 0‖ ^ 2 + ‖z x₀ 1‖ ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr ha_pos)
  have hb_ne : Real.sqrt (1 + ‖z x₀ 0‖ ^ 2 + ‖z x₀ 1‖ ^ 2 + ‖w x₀ 0‖ ^ 2 + ‖w x₀ 1‖ ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hb_pos)
  have hab_div : DifferentiableAt ℝ
      (fun x => Real.sqrt (1 + ‖z x 0‖ ^ 2 + ‖z x 1‖ ^ 2) /
        Real.sqrt (1 + ‖z x 0‖ ^ 2 + ‖z x 1‖ ^ 2 + ‖w x 0‖ ^ 2 + ‖w x 1‖ ^ 2)) x₀ := by
    have hdiv : (fun x => Real.sqrt (1 + ‖z x 0‖ ^ 2 + ‖z x 1‖ ^ 2) /
        Real.sqrt (1 + ‖z x 0‖ ^ 2 + ‖z x 1‖ ^ 2 + ‖w x 0‖ ^ 2 + ‖w x 1‖ ^ 2)) =
        fun x => Real.sqrt (1 + ‖z x 0‖ ^ 2 + ‖z x 1‖ ^ 2) *
          (Real.sqrt (1 + ‖z x 0‖ ^ 2 + ‖z x 1‖ ^ 2 + ‖w x 0‖ ^ 2 + ‖w x 1‖ ^ 2))⁻¹ := by
      funext x; rw [div_eq_mul_inv]
    rw [hdiv]
    exact ha_diff.mul (hb_diff.inv hb_ne)
  have hq1 : ∀ r s, DifferentiableAt ℝ (fun x => quatMat (z x 0) (z x 1) r s) x₀ :=
    fun r s => differentiableAt_quatMat_entry (hz 0) (hz 1) r s
  have hq2 : ∀ r s, DifferentiableAt ℝ (fun x => quatMat (w x 0) (w x 1) r s) x₀ :=
    fun r s => differentiableAt_quatMat_entry (hw 0) (hw 1) r s
  have hq1s : ∀ r s, DifferentiableAt ℝ (fun x => (star (quatMat (z x 0) (z x 1))) r s) x₀ :=
    fun r s => by
      have h : (fun x => (star (quatMat (z x 0) (z x 1))) r s) =
          fun x => Complex.conjCLE (quatMat (z x 0) (z x 1) s r) := by
        funext x; simp [Matrix.star_apply]
      rw [h]; exact Complex.conjCLE.differentiableAt.comp x₀ (hq1 s r)
  have hq2s : ∀ r s, DifferentiableAt ℝ (fun x => (star (quatMat (w x 0) (w x 1))) r s) x₀ :=
    fun r s => by
      have h : (fun x => (star (quatMat (w x 0) (w x 1))) r s) =
          fun x => Complex.conjCLE (quatMat (w x 0) (w x 1) s r) := by
        funext x; simp [Matrix.star_apply]
      rw [h]; exact Complex.conjCLE.differentiableAt.comp x₀ (hq2 s r)
  have hq1q2s : ∀ r s, DifferentiableAt ℝ
      (fun x => (quatMat (z x 0) (z x 1) * star (quatMat (w x 0) (w x 1))) r s) x₀ := fun r s => by
    have h : (fun x => (quatMat (z x 0) (z x 1) * star (quatMat (w x 0) (w x 1))) r s) =
        ∑ t : Fin 2, fun x =>
          quatMat (z x 0) (z x 1) r t * (star (quatMat (w x 0) (w x 1))) t s := by
      funext x; simp [Matrix.mul_apply]
    rw [h]; exact DifferentiableAt.sum fun t _ => (hq1 r t).mul (hq2s t s)
  unfold Q_chart
  apply entryDiffAt_blockGrid
  intro c d r s
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> simp
  rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Matrix.smul_apply, smul_eq_mul]
  · exact (differentiableAt_ofReal_comp (ha_diff.inv ha_ne)).mul (differentiableAt_const _)
  · exact (differentiableAt_ofReal_comp ((ha_diff.mul hb_diff).inv (mul_ne_zero ha_ne hb_ne)).neg).mul
      (hq1q2s r s)
  · exact (differentiableAt_ofReal_comp (hb_diff.inv hb_ne)).mul (hq1 r s)
  · exact differentiableAt_const 0
  · exact (differentiableAt_ofReal_comp hab_div).mul (differentiableAt_const _)
  · exact (differentiableAt_ofReal_comp (hb_diff.inv hb_ne)).mul (hq2 r s)
  · exact (differentiableAt_ofReal_comp (ha_diff.inv ha_ne).neg).mul (hq1s r s)
  · exact (differentiableAt_ofReal_comp ((ha_diff.mul hb_diff).inv (mul_ne_zero ha_ne hb_ne)).neg).mul
      (hq2s r s)
  · exact (differentiableAt_ofReal_comp (hb_diff.inv hb_ne)).mul (differentiableAt_const _)

theorem entryDiffAt_Psi_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R₀ : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 3)
    {φ : E → Fin 35 → ℝ} {x₀ : E}
    (hφ : ∀ k : Fin 35, DifferentiableAt ℝ (fun y => φ y k) x₀) :
    EntryDiffAt (fun y => Psi_map R₀ j (φ y)) x₀ := by
  unfold Psi_map
  have hP : ∀ k : Fin 4, DifferentiableAt ℝ (fun y => unpackP (φ y) k) x₀ :=
    fun k => hφ ⟨31 + k.1, by omega⟩
  have hdiv2 : ∀ {f : E → ℝ}, DifferentiableAt ℝ f x₀ →
      DifferentiableAt ℝ (fun y => f y / (2 : ℝ)) x₀ := fun {f} hf => by
    have h : (fun y => f y / (2 : ℝ)) = fun y => f y * (2⁻¹ : ℝ) := by
      funext y; rw [div_eq_mul_inv]
    rw [h]; exact hf.mul (differentiableAt_const (2⁻¹ : ℝ))
  have hD_psi : EntryDiffAt (fun y => D_psi (unpackP (φ y))) x₀ := by
    apply entryDiffAt_phaseDiag
    intro a
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    rcases ha with rfl | rfl | rfl
    · exact (hdiv2 (hP 2)).neg
    · exact (hdiv2 (hP 3)).neg
    · exact (hdiv2 ((hP 2).add (hP 3)).neg).neg
  have hD_phi : EntryDiffAt (fun y => D_phi (unpackP (φ y))) x₀ := by
    apply entryDiffAt_phaseDiag
    intro b
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    rcases hb with rfl | rfl | rfl
    · exact hdiv2 (hP 0)
    · exact hdiv2 (hP 1)
    · exact hdiv2 ((hP 0).add (hP 1)).neg
  have hE : EntryDiffAt (fun y => E_mat (unpackA1 (φ y)) (unpackA2 (φ y))) x₀ := by
    apply entryDiffAt_phaseDiag
    intro a
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    rcases ha with rfl | rfl | rfl
    · exact (hdiv2 (hφ ⟨21, by omega⟩)).neg
    · exact (hdiv2 (hφ ⟨21, by omega⟩)).neg
    · exact (hdiv2 (hφ ⟨22, by omega⟩)).neg
  have hsp3 : EntryDiffAt (fun y => sp3Param (unpackV (φ y))) x₀ :=
    entryDiffAt_sp3Param_comp fun k => hφ ⟨k.1, by omega⟩
  have hdet_sp3 : (1 + sp3Param (unpackV (φ x₀))).det ≠ 0 :=
    det_one_add_ne_zero_of_skewHerm (sp3Param_mem _).1
  have hcay : EntryDiffAt (fun y => R₀ * cayley (sp3Param (unpackV (φ y)))) x₀ :=
    entryDiffAt_mul (entryDiffAt_const R₀ x₀) (entryDiffAt_cayley hsp3 hdet_sp3)
  have hCpair : ∀ (k l : Fin 35),
      DifferentiableAt ℝ (fun y => (φ y k : ℂ) + Complex.I * (φ y l : ℂ)) x₀ := fun k l =>
    (differentiableAt_ofReal_comp (hφ k)).add
      ((differentiableAt_const Complex.I).mul (differentiableAt_ofReal_comp (hφ l)))
  have hZ : ∀ k : Fin 2, DifferentiableAt ℝ (fun y => unpackZ (φ y) k) x₀ := fun k => by
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · exact hCpair ⟨23, by omega⟩ ⟨24, by omega⟩
    · exact hCpair ⟨25, by omega⟩ ⟨26, by omega⟩
  have hW : ∀ k : Fin 2, DifferentiableAt ℝ (fun y => unpackW (φ y) k) x₀ := fun k => by
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · exact hCpair ⟨27, by omega⟩ ⟨28, by omega⟩
    · exact hCpair ⟨29, by omega⟩ ⟨30, by omega⟩
  have hPQ : EntryDiffAt (fun y => P_trans j * Q_chart (unpackZ (φ y)) (unpackW (φ y))) x₀ :=
    entryDiffAt_mul (entryDiffAt_const (P_trans j) x₀) (entryDiffAt_Q_chart_comp hZ hW)
  exact entryDiffAt_mul
    (entryDiffAt_mul
      (entryDiffAt_mul (entryDiffAt_mul (entryDiffAt_star hD_psi) hcay) hE)
      (entryDiffAt_star hPQ))
    (entryDiffAt_star hD_phi)

theorem differentiableAt_u6Coord36 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin 6) (Fin 6) ℂ} {x₀ : E}
    (hM : EntryDiffAt M x₀) :
    DifferentiableAt ℝ (fun x => u6Coord36 (M x)) x₀ := by
  rw [differentiableAt_pi]
  intro k
  simp only [u6Coord36, u6CoordPair]
  rcases (finProdFinEquiv (m := 6) (n := 6)).symm k with ⟨i, j⟩
  dsimp only
  split_ifs
  · exact Complex.reCLM.differentiableAt.comp x₀ (hM i j)
  · exact Complex.imCLM.differentiableAt.comp x₀ (hM j i)
  · exact Complex.imCLM.differentiableAt.comp x₀ (hM i i)

theorem entryDiffAt_u6FromCoord36 (v₀ : Fin 36 → ℝ) :
    EntryDiffAt u6FromCoord36 v₀ := by
  intro i j
  simp only [u6FromCoord36, u6FromCoordPair, Matrix.of_apply]
  split_ifs
  · exact (differentiableAt_ofReal_comp (differentiableAt_coord _ v₀)).add
      ((differentiableAt_ofReal_comp (differentiableAt_coord _ v₀)).mul
        (differentiableAt_const Complex.I))
  · exact (differentiableAt_ofReal_comp (differentiableAt_coord _ v₀)).neg.add
      ((differentiableAt_ofReal_comp (differentiableAt_coord _ v₀)).mul
        (differentiableAt_const Complex.I))
  · exact (differentiableAt_ofReal_comp (differentiableAt_coord _ v₀)).mul
      (differentiableAt_const Complex.I)

/-! ### Part 4: Measure-Zero Image and Density of `G` in `U(6)` (Lemma 5) -/

/-- Lemma 5: The non-degenerate locus `G = {U ∈ U(6) : IsNonDegen U}` is dense in `U(6)`. -/
theorem isNonDegen_dense_in_unitaryGroup :
    ∀ U₀ ∈ Matrix.unitaryGroup (Fin 6) ℂ,
      U₀ ∈ closure {U : Matrix (Fin 6) (Fin 6) ℂ |
        U ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧ IsNonDegen U} := by
  intro U₀ hU₀
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨S, _, hS_cover⟩ := exists_finset_Sp3_cayley_cover
  -- Hyperplane `{y : Fin 36 → ℝ | y (Fin.last 35) = 0}` has Lebesgue measure zero
  let H : Submodule ℝ (Fin 36 → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (Fin.last 35))
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hmem : Pi.single (Fin.last 35) (1 : ℝ) ∈ H := by rw [htop]; trivial
    have h0 : (Pi.single (Fin.last 35) (1 : ℝ) : Fin 36 → ℝ) (Fin.last 35) = 0 := hmem
    simp at h0
  have hH_null : (volume : Measure (Fin 36 → ℝ)) (H : Set (Fin 36 → ℝ)) = 0 :=
    Measure.addHaar_submodule volume H hH_ne_top
  -- Map each chart into `ℝ³⁶` via local Cayley coordinate near `U₀`
  let proj35 : (Fin 36 → ℝ) → (Fin 35 → ℝ) := fun y k => y k.castSucc
  let F : Matrix (Fin 6) (Fin 6) ℂ → Fin 3 → (Fin 36 → ℝ) → (Fin 36 → ℝ) :=
    fun R₀ j y => u6Coord36 (cayley (star U₀ * Psi_map R₀ j (proj35 y)))
  let Dom : Matrix (Fin 6) (Fin 6) ℂ → Fin 3 → Set (Fin 36 → ℝ) :=
    fun R₀ j => {y | y (Fin.last 35) = 0 ∧ (1 + star U₀ * Psi_map R₀ j (proj35 y)).det ≠ 0}
  have hImg_null : ∀ R₀ j, (volume : Measure (Fin 36 → ℝ)) (F R₀ j '' Dom R₀ j) = 0 := by
    intro R₀ j
    have hDom_null : (volume : Measure (Fin 36 → ℝ)) (Dom R₀ j) = 0 :=
      measure_mono_null (fun y hy => hy.1) hH_null
    have hF_diff : DifferentiableOn ℝ (F R₀ j) (Dom R₀ j) := by
      intro y hy
      have hPsi : EntryDiffAt (fun z => Psi_map R₀ j (proj35 z)) y :=
        entryDiffAt_Psi_map R₀ j fun k => differentiableAt_coord k.castSucc y
      have hMul : EntryDiffAt (fun z => star U₀ * Psi_map R₀ j (proj35 z)) y :=
        entryDiffAt_mul (entryDiffAt_const (star U₀) y) hPsi
      have hCay : EntryDiffAt (fun z => cayley (star U₀ * Psi_map R₀ j (proj35 z))) y :=
        entryDiffAt_cayley hMul hy.2
      exact (differentiableAt_u6Coord36 hCay).differentiableWithinAt
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hF_diff hDom_null
  -- Finite union of null images has measure zero
  let Bad : Set (Fin 36 → ℝ) := ⋃ R₀ ∈ (S : Set (Matrix (Fin 6) (Fin 6) ℂ)), ⋃ j : Fin 3, F R₀ j '' Dom R₀ j
  have hBad_null : (volume : Measure (Fin 36 → ℝ)) Bad = 0 := by
    dsimp only [Bad]
    rw [measure_biUnion_null_iff S.countable_toSet]
    intro R₀ _
    rw [measure_iUnion_null_iff]
    intro j
    exact hImg_null R₀ j
  -- Local parametrization `g(v) = U₀ * cayley(u6FromCoord36 v)` is continuous at `0` with `g(0) = U₀`
  let g : (Fin 36 → ℝ) → Matrix (Fin 6) (Fin 6) ℂ :=
    fun v => U₀ * cayley (u6FromCoord36 v)
  have hg0 : g 0 = U₀ := by
    simp [g, u6FromCoord36_zero, cayley_zero]
  have hg_cont : ContinuousAt g 0 := by
    have hdiff : EntryDiffAt g 0 :=
      entryDiffAt_mul (entryDiffAt_const U₀ 0)
        (entryDiffAt_cayley (entryDiffAt_u6FromCoord36 0)
          (det_one_add_ne_zero_of_skewHerm (u6FromCoord36_mem 0)))
    change ContinuousAt (fun v i j => g v i j) 0
    rw [continuousAt_pi]
    intro i
    rw [continuousAt_pi]
    intro j
    exact (hdiff i j).continuousAt
  have hpre : g ⁻¹' N ∈ 𝓝 (0 : Fin 36 → ℝ) := by
    apply hg_cont.preimage_mem_nhds
    rwa [hg0]
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hpre
  -- Ball of radius `δ > 0` has positive measure, hence contains a point `v ∉ Bad`
  have hball_pos : 0 < (volume : Measure (Fin 36 → ℝ)) (Metric.ball (0 : Fin 36 → ℝ) δ) :=
    Metric.measure_ball_pos volume 0 hδ_pos
  have hv_ex : ∃ v ∈ Metric.ball (0 : Fin 36 → ℝ) δ, v ∉ Bad := by
    by_contra hall
    push Not at hall
    have hzero : (volume : Measure (Fin 36 → ℝ)) (Metric.ball (0 : Fin 36 → ℝ) δ) = 0 :=
      measure_mono_null hall hBad_null
    exact ne_of_gt hball_pos hzero
  obtain ⟨v, hv_ball, hv_not_bad⟩ := hv_ex
  refine ⟨g v, hball_sub hv_ball, ?_, ?_⟩
  · exact Submonoid.mul_mem _ hU₀
      (cayley_mem_unitaryGroup_of_skewHerm (u6FromCoord36_mem v))
  · by_contra hnd
    have hg_unit : g v ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
      Submonoid.mul_mem _ hU₀
        (cayley_mem_unitaryGroup_of_skewHerm (u6FromCoord36_mem v))
    obtain ⟨R₀, hR₀_mem, j, x, hgv_eq⟩ := not_isNonDegen_mem_range_Psi hS_cover hg_unit hnd
    let y : Fin 36 → ℝ := Fin.snoc x (0 : ℝ)
    have hy_last : y (Fin.last 35) = 0 := by dsimp only [y]; rw [Fin.snoc_last]
    have hy_proj : proj35 y = x := by
      ext k; simp [proj35, y, Fin.snoc_castSucc]
    have hstar_prod : star U₀ * Psi_map R₀ j (proj35 y) = cayley (u6FromCoord36 v) := by
      rw [hy_proj, ← hgv_eq]
      dsimp only [g]
      rw [← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hU₀, one_mul]
    have hcc := cayley_cayley (det_one_add_ne_zero_of_skewHerm (u6FromCoord36_mem v))
    have hy_dom : y ∈ Dom R₀ j := ⟨hy_last, by rw [hstar_prod]; exact hcc.1⟩
    have hFy : F R₀ j y = v := by
      dsimp only [F]
      rw [hstar_prod, hcc.2, u6Coord36_fromCoord36]
    apply hv_not_bad
    refine Set.mem_iUnion₂.mpr ⟨R₀, Finset.mem_coe.mpr hR₀_mem,
      Set.mem_iUnion.mpr ⟨j, ⟨y, hy_dom, hFy⟩⟩⟩

end DxzUnitaryDecomp63
