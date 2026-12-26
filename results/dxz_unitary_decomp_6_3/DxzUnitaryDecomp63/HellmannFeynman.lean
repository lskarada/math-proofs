module

public import DxzUnitaryDecomp63.Eigenphases
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

namespace DxzUnitaryDecomp63

open Matrix

/-! ### Entrywise matrix derivatives -/

/-- Entrywise derivative of a `6 × 6` complex matrix curve at `s : ℝ`. -/
def HasMatDerivAt (M : ℝ → Matrix (Fin 6) (Fin 6) ℂ)
    (M' : Matrix (Fin 6) (Fin 6) ℂ) (s : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) s

theorem HasMatDerivAt.const (C : Matrix (Fin 6) (Fin 6) ℂ) (s : ℝ) :
    HasMatDerivAt (fun _ => C) 0 s := fun i j =>
  hasDerivAt_const s (C i j)

theorem HasMatDerivAt.add {A B : ℝ → Matrix (Fin 6) (Fin 6) ℂ}
    {A' B' : Matrix (Fin 6) (Fin 6) ℂ} {s : ℝ}
    (hA : HasMatDerivAt A A' s) (hB : HasMatDerivAt B B' s) :
    HasMatDerivAt (fun t => A t + B t) (A' + B') s := fun i j =>
  (hA i j).fun_add (hB i j)

theorem HasMatDerivAt.sub {A B : ℝ → Matrix (Fin 6) (Fin 6) ℂ}
    {A' B' : Matrix (Fin 6) (Fin 6) ℂ} {s : ℝ}
    (hA : HasMatDerivAt A A' s) (hB : HasMatDerivAt B B' s) :
    HasMatDerivAt (fun t => A t - B t) (A' - B') s := fun i j =>
  (hA i j).fun_sub (hB i j)

theorem HasMatDerivAt.smul {f : ℝ → ℂ} {f' : ℂ} {A : ℝ → Matrix (Fin 6) (Fin 6) ℂ}
    {A' : Matrix (Fin 6) (Fin 6) ℂ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hA : HasMatDerivAt A A' s) :
    HasMatDerivAt (fun t => f t • A t) (f' • A s + f s • A') s := fun i j => by
  simpa only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using hf.fun_mul (hA i j)

theorem HasMatDerivAt.mul {A B : ℝ → Matrix (Fin 6) (Fin 6) ℂ}
    {A' B' : Matrix (Fin 6) (Fin 6) ℂ} {s : ℝ}
    (hA : HasMatDerivAt A A' s) (hB : HasMatDerivAt B B' s) :
    HasMatDerivAt (fun t => A t * B t) (A' * B s + A s * B') s := fun i j => by
  have hsum : HasDerivAt (fun t => ∑ k : Fin 6, A t i k * B t k j)
      (∑ k : Fin 6, (A' i k * B s k j + A s i k * B' k j)) s :=
    HasDerivAt.fun_sum fun k _ => (hA i k).fun_mul (hB k j)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

theorem HasMatDerivAt.trace {A : ℝ → Matrix (Fin 6) (Fin 6) ℂ}
    {A' : Matrix (Fin 6) (Fin 6) ℂ} {s : ℝ}
    (hA : HasMatDerivAt A A' s) :
    HasDerivAt (fun t => Matrix.trace (A t)) (Matrix.trace A') s := by
  simpa only [Matrix.trace, Matrix.diag] using HasDerivAt.fun_sum fun i _ => hA i i

theorem HasMatDerivAt.unique {A : ℝ → Matrix (Fin 6) (Fin 6) ℂ}
    {A₁' A₂' : Matrix (Fin 6) (Fin 6) ℂ} {s : ℝ}
    (h1 : HasMatDerivAt A A₁' s) (h2 : HasMatDerivAt A A₂' s) :
    A₁' = A₂' := by
  ext i j
  exact (h1 i j).unique (h2 i j)

/-! ### Derivative of `T_param` along any line `p₀ + s • v` -/

/-- Block-scalar tangent matrix `diag(i θ₀ I₂, i θ₁ I₂, i θ₂ I₂)`. -/
def phaseTangent (θ : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  blockDiagMat (fun a => (Complex.I * (θ a : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem hasMatDerivAt_phaseDiag_line (θ₀ θ₁ : Fin 3 → ℝ) :
    HasMatDerivAt (fun s : ℝ => phaseDiag (θ₀ + s • θ₁))
      (phaseTangent θ₁ * phaseDiag θ₀) 0 := by
  intro i j
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
  have hprod : phaseTangent θ₁ * phaseDiag θ₀ =
      blockDiagMat (fun c => (Complex.I * (θ₁ c : ℂ) * Complex.exp (Complex.I * (θ₀ c : ℂ))) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    simp only [phaseTangent, phaseDiag, blockDiagMat_mul, Matrix.mul_smul, smul_smul, mul_one]
    congr 1; funext c; congr 1; ring
  rw [hprod]
  change HasDerivAt (fun t : ℝ => phaseDiag (θ₀ + t • θ₁) (blockIdx a r) (blockIdx b s))
    (blockDiagMat _ (blockIdx a r) (blockIdx b s)) 0
  simp only [phaseDiag, blockDiagMat_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hl : HasDerivAt (fun t : ℝ => Complex.I * ((θ₀ a + t * θ₁ a : ℝ) : ℂ))
          (Complex.I * (θ₁ a : ℂ)) 0 := by
        have hr : HasDerivAt (fun t : ℝ => θ₀ a + t * θ₁ a) (θ₁ a) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (θ₁ a)).const_add (θ₀ a)
        simpa using hr.ofReal_comp.const_mul Complex.I
      have hexp : HasDerivAt
          (fun t : ℝ => Complex.exp (Complex.I * ((θ₀ a + t * θ₁ a : ℝ) : ℂ)))
          (Complex.exp (Complex.I * ((θ₀ a + 0 * θ₁ a : ℝ) : ℂ)) * (Complex.I * (θ₁ a : ℂ))) 0 :=
        (Complex.hasDerivAt_exp _).comp (0 : ℝ) hl
      simpa [mul_comm] using hexp
    · simp only [↓reduceIte, hrs, mul_zero]; exact hasDerivAt_const 0 0
  · simp only [hab, ↓reduceIte]; exact hasDerivAt_const 0 0

theorem hasMatDerivAt_T_param_line {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (p₀ v : Param4) :
    HasMatDerivAt (fun s : ℝ => T_param U (p₀ + s • v))
      (star U * phaseTangent (psiVec v) * U * T_param U p₀ -
        T_param U p₀ * phaseTangent (phiVec v)) 0 := by
  have hpsi : HasMatDerivAt (fun s : ℝ => phaseDiag (psiVec (p₀ + s • v)))
      (phaseTangent (psiVec v) * phaseDiag (psiVec p₀)) 0 := by
    have heq : (fun s : ℝ => phaseDiag (psiVec (p₀ + s • v))) =
        fun s : ℝ => phaseDiag (psiVec p₀ + s • psiVec v) := by
      funext s; rw [psiVec_add, psiVec_smul]
    rw [heq]
    exact hasMatDerivAt_phaseDiag_line (psiVec p₀) (psiVec v)
  have hphi_star : HasMatDerivAt (fun s : ℝ => star (phaseDiag (phiVec (p₀ + s • v))))
      (-(star (phaseDiag (phiVec p₀)) * phaseTangent (phiVec v))) 0 := by
    have heq : (fun s : ℝ => star (phaseDiag (phiVec (p₀ + s • v)))) =
        fun s : ℝ => phaseDiag (-phiVec p₀ + s • (-phiVec v)) := by
      funext s; rw [star_phaseDiag, phiVec_add, phiVec_smul, neg_add, smul_neg]
    rw [heq]
    have h0 := hasMatDerivAt_phaseDiag_line (-phiVec p₀) (-phiVec v)
    have hEq' : phaseTangent (-phiVec v) * phaseDiag (-phiVec p₀) =
        -(star (phaseDiag (phiVec p₀)) * phaseTangent (phiVec v)) := by
      rw [star_phaseDiag]
      simp only [phaseTangent, phaseDiag, blockDiagMat_mul, Matrix.mul_smul, smul_smul, mul_one]
      ext i j
      obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
      obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
      change blockDiagMat _ (blockIdx a r) (blockIdx b s) =
        (-blockDiagMat _) (blockIdx a r) (blockIdx b s)
      simp only [blockDiagMat_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Pi.neg_apply, Complex.ofReal_neg]
      by_cases hab : a = b
      · subst hab
        by_cases hrs : r = s
        · subst hrs; simp; ring
        · simp [hrs]
      · simp [hab]
    rwa [hEq'] at h0
  have hT_eq : (fun s : ℝ => T_param U (p₀ + s • v)) =
      fun s => ((star U * phaseDiag (psiVec (p₀ + s • v))) * matSharp U) *
        star (phaseDiag (phiVec (p₀ + s • v))) := rfl
  have h1 := ((HasMatDerivAt.const (star U) 0).mul hpsi).mul (HasMatDerivAt.const (matSharp U) 0)
  have h2 := h1.mul hphi_star
  have hzero_p : p₀ + (0 : ℝ) • v = p₀ := by simp
  have hEq_deriv :
      (((0 * phaseDiag (psiVec (p₀ + (0 : ℝ) • v)) +
            star U * (phaseTangent (psiVec v) * phaseDiag (psiVec p₀))) * matSharp U +
          star U * phaseDiag (psiVec (p₀ + (0 : ℝ) • v)) * 0) *
        star (phaseDiag (phiVec (p₀ + (0 : ℝ) • v))) +
        star U * phaseDiag (psiVec (p₀ + (0 : ℝ) • v)) * matSharp U *
          -(star (phaseDiag (phiVec p₀)) * phaseTangent (phiVec v))) =
      star U * phaseTangent (psiVec v) * U * T_param U p₀ -
        T_param U p₀ * phaseTangent (phiVec v) := by
    rw [hzero_p]
    have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, Matrix.mul_neg]
    rw [sub_eq_add_neg]
    congr 1
    · calc
        star U * (phaseTangent (psiVec v) * phaseDiag (psiVec p₀)) * matSharp U *
            star (phaseDiag (phiVec p₀))
          = star U * phaseTangent (psiVec v) * 1 * phaseDiag (psiVec p₀) * matSharp U *
              star (phaseDiag (phiVec p₀)) := by simp [Matrix.mul_assoc]
        _ = star U * phaseTangent (psiVec v) * (U * star U) * phaseDiag (psiVec p₀) *
              matSharp U * star (phaseDiag (phiVec p₀)) := by rw [hUU]
        _ = star U * phaseTangent (psiVec v) * U * T_param U p₀ := by
              simp [T_param, T_op, Matrix.mul_assoc]
    · simp [T_param, T_op, Matrix.mul_assoc]
  rw [hEq_deriv] at h2
  exact h2

/-! ### Lagrange spectral projection `P_mid` onto the middle Kramers eigenspace `E_{λ₁}` -/

/-- Explicit polynomial spectral projection onto the 2-dimensional middle Kramers eigenspace
`E_{λ₁(p)}` for `U ∈ G`. -/
noncomputable def P_mid {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U) (p : Param4) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  let lam := lam_alcove hU hG p
  ((lam 1 - lam 0) * (lam 1 - lam 2))⁻¹ •
    ((T_param U p - lam 0 • (1 : Matrix (Fin 6) (Fin 6) ℂ)) *
      (T_param U p - lam 2 • (1 : Matrix (Fin 6) (Fin 6) ℂ)))

private theorem lam_alcove_ne {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U) (p : Param4) :
    lam_alcove hU hG p 1 ≠ lam_alcove hU hG p 0 ∧
    lam_alcove hU hG p 1 ≠ lam_alcove hU hG p 2 := by
  obtain ⟨_, Q, hQ, _, _, _, _, _, hT⟩ := exists_kramers_diag_alcove hU hG p
  have hinj := hG p (lam_alcove hU hG p) Q hQ hT
  exact ⟨fun h => absurd (hinj h) (by decide), fun h => absurd (hinj h) (by decide)⟩

/-- In the ordered Kramers eigenbasis `Q`, `P_mid p` is `Q * diag(0, I₂, 0) * Qᴴ`. -/
theorem P_mid_eq_conj {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U) (p : Param4)
    {Q : Matrix (Fin 6) (Fin 6) ℂ} (hQ : Q ∈ Matrix.unitaryGroup (Fin 6) ℂ)
    (hT : T_param U p = Q * blockDiagMat (fun k => lam_alcove hU hG p k •
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q) :
    P_mid hU hG p =
      Q * blockDiagMat (fun k : Fin 3 => if k = 1 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0) *
        star Q := by
  let lam := lam_alcove hU hG p
  let D := blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hQ1 : star Q * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  have hQ2 : Q * star Q = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  have hsub : ∀ c : ℂ, T_param U p - c • (1 : Matrix (Fin 6) (Fin 6) ℂ) =
      Q * blockDiagMat (fun k => (lam k - c) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q := by
    intro c
    have hDsub : D - c • (1 : Matrix (Fin 6) (Fin 6) ℂ) =
        blockDiagMat (fun k => (lam k - c) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      ext i j
      obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
      obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
      change (D - c • (1 : Matrix (Fin 6) (Fin 6) ℂ)) (blockIdx a r) (blockIdx b s) =
        blockDiagMat (fun k => (lam k - c) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (blockIdx a r) (blockIdx b s)
      simp only [D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, blockDiagMat_apply,
        blockIdx_eq_iff', smul_eq_mul]
      by_cases hab : a = b
      · subst hab; by_cases hrs : r = s <;> simp [hrs]
      · simp [hab]
    rw [← hDsub, hT, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, hQ2]
  obtain ⟨hne10, hne12⟩ := lam_alcove_ne hU hG p
  have hden : (lam 1 - lam 0) * (lam 1 - lam 2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hne10) (sub_ne_zero.mpr hne12)
  change ((lam 1 - lam 0) * (lam 1 - lam 2))⁻¹ •
      ((T_param U p - lam 0 • 1) * (T_param U p - lam 2 • 1)) = _
  rw [hsub (lam 0), hsub (lam 2)]
  have hprod :
      Q * blockDiagMat (fun k => (lam k - lam 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q *
        (Q * blockDiagMat (fun k => (lam k - lam 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q) =
      Q * blockDiagMat (fun k =>
        ((lam k - lam 0) * (lam k - lam 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q := by
    calc
      Q * blockDiagMat (fun k => (lam k - lam 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q *
          (Q * blockDiagMat (fun k => (lam k - lam 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q)
        = Q * blockDiagMat (fun k => (lam k - lam 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            (star Q * Q) *
            blockDiagMat (fun k => (lam k - lam 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q := by
          simp [Matrix.mul_assoc]
      _ = Q * (blockDiagMat (fun k => (lam k - lam 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            blockDiagMat (fun k => (lam k - lam 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) * star Q := by
          rw [hQ1]; simp [Matrix.mul_assoc]
      _ = Q * blockDiagMat (fun k =>
            ((lam k - lam 0) * (lam k - lam 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q := by
          rw [blockDiagMat_mul]
          congr 2; funext k; simp [smul_smul, mul_comm]
  rw [hprod, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
  change (((lam 1 - lam 0) * (lam 1 - lam 2))⁻¹ •
      blockDiagMat (fun k => ((lam k - lam 0) * (lam k - lam 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
      (blockIdx a r) (blockIdx b s) =
    blockDiagMat (fun k : Fin 3 => if k = 1 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0)
      (blockIdx a r) (blockIdx b s)
  simp only [Matrix.smul_apply, blockDiagMat_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    rcases ha with rfl | rfl | rfl
    · simp
    · simp only [↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hden, one_mul]
    · simp
  · simp [hab]

theorem P_mid_props {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U) (p : Param4) :
    P_mid hU hG p * P_mid hU hG p = P_mid hU hG p ∧
    T_param U p * P_mid hU hG p = lam_alcove hU hG p 1 • P_mid hU hG p ∧
    P_mid hU hG p * T_param U p = lam_alcove hU hG p 1 • P_mid hU hG p ∧
    Matrix.trace (P_mid hU hG p) = 2 := by
  obtain ⟨_, Q, hQ, _, _, _, _, _, hT⟩ := exists_kramers_diag_alcove hU hG p
  have hP := P_mid_eq_conj hU hG p hQ hT
  have hQ1 : star Q * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  let E1 : Matrix (Fin 6) (Fin 6) ℂ :=
    blockDiagMat (fun k : Fin 3 => if k = 1 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0)
  let D : Matrix (Fin 6) (Fin 6) ℂ :=
    blockDiagMat (fun k => lam_alcove hU hG p k • (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hE1_sq : E1 * E1 = E1 := by
    simp only [E1, blockDiagMat_mul]
    congr 1; funext k; split_ifs <;> simp
  have hDE1 : D * E1 = lam_alcove hU hG p 1 • E1 := by
    simp only [D, E1, blockDiagMat_mul]
    ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    change blockDiagMat _ (blockIdx a r) (blockIdx b s) =
      (lam_alcove hU hG p 1 • blockDiagMat _) (blockIdx a r) (blockIdx b s)
    simp only [blockDiagMat_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; by_cases ha1 : a = 1 <;> simp [ha1]
    · simp [hab]
  have hE1D : E1 * D = lam_alcove hU hG p 1 • E1 := by
    simp only [D, E1, blockDiagMat_mul]
    ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    change blockDiagMat _ (blockIdx a r) (blockIdx b s) =
      (lam_alcove hU hG p 1 • blockDiagMat _) (blockIdx a r) (blockIdx b s)
    simp only [blockDiagMat_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; by_cases ha1 : a = 1 <;> simp [ha1]
    · simp [hab]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      P_mid hU hG p * P_mid hU hG p
        = Q * E1 * (star Q * Q) * E1 * star Q := by rw [hP]; simp [E1, Matrix.mul_assoc]
      _ = Q * (E1 * E1) * star Q := by rw [hQ1]; simp [Matrix.mul_assoc]
      _ = P_mid hU hG p := by rw [hE1_sq, ← hP]
  · calc
      T_param U p * P_mid hU hG p
        = Q * D * (star Q * Q) * E1 * star Q := by rw [hT, hP]; simp [D, E1, Matrix.mul_assoc]
      _ = Q * (D * E1) * star Q := by rw [hQ1]; simp [Matrix.mul_assoc]
      _ = lam_alcove hU hG p 1 • P_mid hU hG p := by
          rw [hDE1, Matrix.mul_smul, Matrix.smul_mul, ← hP]
  · calc
      P_mid hU hG p * T_param U p
        = Q * E1 * (star Q * Q) * D * star Q := by rw [hT, hP]; simp [D, E1, Matrix.mul_assoc]
      _ = Q * (E1 * D) * star Q := by rw [hQ1]; simp [Matrix.mul_assoc]
      _ = lam_alcove hU hG p 1 • P_mid hU hG p := by
          rw [hE1D, Matrix.mul_smul, Matrix.smul_mul, ← hP]
  · rw [hP, Matrix.trace_mul_cycle, hQ1, one_mul, trace_blockDiagMat, Fin.sum_univ_three]
    simp [Matrix.trace]

/-! ### Block-norm trace identities for `P_mid` -/

private theorem K_op_block_norm_sq (θ : Fin 3 → ℝ) (v : Fin 6 → ℂ) (a : Fin 3) :
    ∑ r : Fin 2, ‖K_op θ v (blockIdx a r)‖ ^ 2 = ∑ r : Fin 2, ‖v (blockIdx a r)‖ ^ 2 := by
  have h0 : K_op θ v (blockIdx a 0) =
      Complex.exp (Complex.I * (θ a : ℂ)) * (-star (v (blockIdx a 1))) := by
    have hOmega : (Omega *ᵥ star v) (blockIdx a 0) = -star (v (blockIdx a 1)) := by
      rw [Matrix.mulVec, dotProduct, sum_fin6_blockIdx, Finset.sum_eq_single a]
      · simp [Omega, Omega2, Fin.sum_univ_two]
      · intro b _ hb; apply Finset.sum_eq_zero; intro t _; simp [Omega, Ne.symm hb]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [K_op, Matrix.mulVec, dotProduct, sum_fin6_blockIdx, Finset.sum_eq_single a]
    · simp [phaseDiag, Matrix.one_apply, hOmega]
    · intro b _ hb; apply Finset.sum_eq_zero; intro t _; simp [phaseDiag, Ne.symm hb]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have h1 : K_op θ v (blockIdx a 1) =
      Complex.exp (Complex.I * (θ a : ℂ)) * star (v (blockIdx a 0)) := by
    have hOmega : (Omega *ᵥ star v) (blockIdx a 1) = star (v (blockIdx a 0)) := by
      rw [Matrix.mulVec, dotProduct, sum_fin6_blockIdx, Finset.sum_eq_single a]
      · simp [Omega, Omega2, Fin.sum_univ_two]
      · intro b _ hb; apply Finset.sum_eq_zero; intro t _; simp [Omega, Ne.symm hb]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [K_op, Matrix.mulVec, dotProduct, sum_fin6_blockIdx, Finset.sum_eq_single a]
    · simp [phaseDiag, Matrix.one_apply, hOmega]
    · intro b _ hb; apply Finset.sum_eq_zero; intro t _; simp [phaseDiag, Ne.symm hb]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hexp : ‖Complex.exp (Complex.I * (θ a : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  simp only [Fin.sum_univ_two, h0, h1, norm_mul, hexp, one_mul, norm_neg, norm_star]
  ring

private theorem trace_phaseTangent_outer {v : Fin 6 → ℂ} (θ : Fin 3 → ℝ)
    (M : Matrix (Fin 6) (Fin 6) ℂ)
    (hM : ∀ i j, M i j = v i * star (v j) + K_op θ v i * star (K_op θ v j))
    (η : Fin 3 → ℝ) :
    Matrix.trace (phaseTangent η * M) =
      2 * Complex.I * ∑ a : Fin 3, (η a : ℂ) * ((∑ r : Fin 2, ‖v (blockIdx a r)‖ ^ 2 : ℝ) : ℂ) := by
  have hdiag : ∀ (a : Fin 3) (r : Fin 2),
      (phaseTangent η * M) (blockIdx a r) (blockIdx a r) =
        Complex.I * (η a : ℂ) * M (blockIdx a r) (blockIdx a r) := fun a r => by
    rw [Matrix.mul_apply, sum_fin6_blockIdx, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single r]
      · simp [phaseTangent]
      · intro t _ ht; simp [phaseTangent, Ne.symm ht]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · intro b _ hb; apply Finset.sum_eq_zero; intro t _; simp [phaseTangent, Ne.symm hb]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp only [Matrix.trace, Matrix.diag]
  rw [sum_fin6_blockIdx]
  simp_rw [hdiag, hM]
  have hnorm_eq : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp_rw [hnorm_eq]
  have hblock : ∀ a : Fin 3,
      ∑ r : Fin 2, Complex.I * (η a : ℂ) *
        (((‖v (blockIdx a r)‖ ^ 2 : ℝ) : ℂ) + ((‖K_op θ v (blockIdx a r)‖ ^ 2 : ℝ) : ℂ)) =
      2 * Complex.I * ((η a : ℂ) * ((∑ r : Fin 2, ‖v (blockIdx a r)‖ ^ 2 : ℝ) : ℂ)) := fun a => by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
      K_op_block_norm_sq]
    ring
  simp_rw [hblock, ← Finset.mul_sum]

private theorem trace_T'_P0_split (U T₀ P₀ A B : Matrix (Fin 6) (Fin 6) ℂ) (lam₁ : ℂ)
    (hTP : T₀ * P₀ = lam₁ • P₀) (hPT : P₀ * T₀ = lam₁ • P₀) :
    Matrix.trace ((star U * A * U * T₀ - T₀ * B) * P₀) =
      lam₁ * Matrix.trace (A * (U * P₀ * star U)) - lam₁ * Matrix.trace (B * P₀) := by
  rw [Matrix.sub_mul, Matrix.trace_sub]
  refine congrArg₂ Sub.sub ?_ ?_
  · calc
      Matrix.trace (star U * A * U * T₀ * P₀)
        = Matrix.trace (star U * A * U * (T₀ * P₀)) := by rw [Matrix.mul_assoc (star U * A * U)]
      _ = lam₁ * Matrix.trace (star U * A * U * P₀) := by
          rw [hTP, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = lam₁ * Matrix.trace (A * (U * P₀ * star U)) := by
          apply congrArg (lam₁ * ·)
          calc
            Matrix.trace (star U * A * U * P₀)
              = Matrix.trace (star U * (A * (U * P₀))) := by simp only [Matrix.mul_assoc]
            _ = Matrix.trace ((A * (U * P₀)) * star U) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace (A * (U * P₀ * star U)) := by simp only [Matrix.mul_assoc]
  · calc
      Matrix.trace (T₀ * B * P₀)
        = Matrix.trace (P₀ * T₀ * B) := Matrix.trace_mul_cycle _ _ _
      _ = lam₁ * Matrix.trace (P₀ * B) := by
          rw [hPT, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = lam₁ * Matrix.trace (B * P₀) := by rw [Matrix.trace_mul_comm]

/-! ### Lemma 4: Degenerate Hellmann–Feynman derivative formula and DXZ for all `U ∈ G` -/

theorem hasDerivAt_F_mid_line {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U)
    (p₀ v : Param4) {u : Fin 6 → ℂ} {Q : Matrix (Fin 6) (Fin 6) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin 6) ℂ)
    (hQ0 : ∀ i, Q i (blockIdx 1 0) = u i)
    (hQ1 : ∀ i, Q i (blockIdx 1 1) = K_op (phiVec p₀) u i)
    (hu_eig : T_param U p₀ *ᵥ u = lam_alcove hU hG p₀ 1 • u)
    (hT : T_param U p₀ = Q * blockDiagMat (fun k => lam_alcove hU hG p₀ k •
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q) :
    HasDerivAt (fun s : ℝ => F_alcove hU hG (p₀ + s • v) 1)
      ((∑ a : Fin 3, psiVec v a * ∑ r : Fin 2, ‖(U *ᵥ u) (blockIdx a r)‖ ^ 2) -
        (∑ b : Fin 3, phiVec v b * ∑ r : Fin 2, ‖u (blockIdx b r)‖ ^ 2)) 0 := by
  let T_line : ℝ → Matrix (Fin 6) (Fin 6) ℂ := fun s => T_param U (p₀ + s • v)
  let T' : Matrix (Fin 6) (Fin 6) ℂ :=
    star U * phaseTangent (psiVec v) * U * T_param U p₀ -
      T_param U p₀ * phaseTangent (phiVec v)
  have hT_deriv : HasMatDerivAt T_line T' 0 := hasMatDerivAt_T_param_line hU p₀ v
  have hw_deriv : HasDerivAt (fun s : ℝ => w_fn U (p₀ + s • v))
      ((1 / 2 : ℂ) * star (zeta0 U) * Matrix.trace T') 0 := by
    unfold w_fn
    exact (hT_deriv.trace).const_mul ((1 / 2 : ℂ) * star (zeta0 U))
  -- Every `F_k` and `lam_k` is differentiable along the line at `0`
  have hF_deriv : ∀ k : Fin 3, ∃ f' : ℝ,
      HasDerivAt (fun s : ℝ => F_alcove hU hG (p₀ + s • v) k) f' 0 := fun k =>
    ⟨_, hasDerivAt_F_alcove_line hU hG p₀ v k hw_deriv⟩
  choose f' hf' using hF_deriv
  have hlam_deriv : ∀ k : Fin 3,
      HasDerivAt (fun s : ℝ => lam_alcove hU hG (p₀ + s • v) k)
        (Complex.I * (f' k : ℂ) * lam_alcove hU hG p₀ k) 0 := fun k => by
    unfold lam_alcove
    have hl : HasDerivAt (fun s : ℝ => Complex.I * (F_alcove hU hG (p₀ + s • v) k : ℂ))
        (Complex.I * (f' k : ℂ)) 0 := (hf' k).ofReal_comp.const_mul Complex.I
    have hexp : HasDerivAt
        (fun s : ℝ => Complex.exp (Complex.I * (F_alcove hU hG (p₀ + s • v) k : ℂ)))
        (Complex.exp (Complex.I * (F_alcove hU hG (p₀ + (0 : ℝ) • v) k : ℂ)) *
          (Complex.I * (f' k : ℂ))) 0 :=
      (Complex.hasDerivAt_exp _).comp (0 : ℝ) hl
    have hm := hexp.const_mul (zeta0 U)
    have h0 : p₀ + (0 : ℝ) • v = p₀ := by simp
    rw [h0] at hm
    have heq : zeta0 U * (Complex.exp (Complex.I * (F_alcove hU hG p₀ k : ℂ)) *
        (Complex.I * (f' k : ℂ))) =
        Complex.I * (f' k : ℂ) * (zeta0 U * Complex.exp (Complex.I * (F_alcove hU hG p₀ k : ℂ))) := by
      ring
    rwa [heq] at hm
  -- Differentiate `P_mid (p₀ + s • v)` at `s = 0`
  let P_line : ℝ → Matrix (Fin 6) (Fin 6) ℂ := fun s => P_mid hU hG (p₀ + s • v)
  obtain ⟨hne10, hne12⟩ := lam_alcove_ne hU hG p₀
  have hden_ne : (lam_alcove hU hG p₀ 1 - lam_alcove hU hG p₀ 0) *
      (lam_alcove hU hG p₀ 1 - lam_alcove hU hG p₀ 2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hne10) (sub_ne_zero.mpr hne12)
  have hden_deriv : ∃ d' : ℂ,
      HasDerivAt (fun s : ℝ =>
        ((lam_alcove hU hG (p₀ + s • v) 1 - lam_alcove hU hG (p₀ + s • v) 0) *
          (lam_alcove hU hG (p₀ + s • v) 1 - lam_alcove hU hG (p₀ + s • v) 2))⁻¹) d' 0 := by
    have h1 := ((hlam_deriv 1).fun_sub (hlam_deriv 0)).fun_mul
      ((hlam_deriv 1).fun_sub (hlam_deriv 2))
    have h0 : p₀ + (0 : ℝ) • v = p₀ := by simp
    exact ⟨_, h1.inv (by simpa [h0] using hden_ne)⟩
  obtain ⟨d', hd'⟩ := hden_deriv
  have hP_deriv : ∃ P' : Matrix (Fin 6) (Fin 6) ℂ, HasMatDerivAt P_line P' 0 := by
    have hA : HasMatDerivAt
        (fun s => T_line s - lam_alcove hU hG (p₀ + s • v) 0 • (1 : Matrix (Fin 6) (Fin 6) ℂ))
        (T' - ((Complex.I * (f' 0 : ℂ) * lam_alcove hU hG p₀ 0) • (1 : Matrix (Fin 6) (Fin 6) ℂ) +
          lam_alcove hU hG (p₀ + (0 : ℝ) • v) 0 • (0 : Matrix (Fin 6) (Fin 6) ℂ))) 0 :=
      hT_deriv.sub (HasMatDerivAt.smul (hlam_deriv 0) (HasMatDerivAt.const 1 0))
    have hB : HasMatDerivAt
        (fun s => T_line s - lam_alcove hU hG (p₀ + s • v) 2 • (1 : Matrix (Fin 6) (Fin 6) ℂ))
        (T' - ((Complex.I * (f' 2 : ℂ) * lam_alcove hU hG p₀ 2) • (1 : Matrix (Fin 6) (Fin 6) ℂ) +
          lam_alcove hU hG (p₀ + (0 : ℝ) • v) 2 • (0 : Matrix (Fin 6) (Fin 6) ℂ))) 0 :=
      hT_deriv.sub (HasMatDerivAt.smul (hlam_deriv 2) (HasMatDerivAt.const 1 0))
    exact ⟨_, HasMatDerivAt.smul hd' (hA.mul hB)⟩
  obtain ⟨P', hP'⟩ := hP_deriv
  -- Prove `Tr(T₀ P') = 0` from `P² = P` and `Tr(P) = 2`
  let P₀ := P_mid hU hG p₀
  let T₀ := T_param U p₀
  let lam₁ := lam_alcove hU hG p₀ 1
  have hP0_eq : P_line 0 = P₀ := by simp [P_line, P₀]
  have hT0_eq : T_line 0 = T₀ := by simp [T_line, T₀]
  obtain ⟨hP_sq, hTP, hPT, hP_tr⟩ := P_mid_props hU hG p₀
  have hP'_eq : P' * P₀ + P₀ * P' = P' := by
    have h1 : HasMatDerivAt (fun s => P_line s * P_line s) (P' * P₀ + P₀ * P') 0 := by
      simpa [hP0_eq] using hP'.mul hP'
    have h2 : HasMatDerivAt (fun s => P_line s * P_line s) P' 0 := by
      have heq : (fun s => P_line s * P_line s) = P_line :=
        funext fun s => (P_mid_props hU hG (p₀ + s • v)).1
      rwa [heq]
    exact h1.unique h2
  have htr_P' : Matrix.trace P' = 0 := by
    have h1 := hP'.trace
    have h2 : HasDerivAt (fun s : ℝ => Matrix.trace (P_line s)) 0 0 := by
      have heq : (fun s : ℝ => Matrix.trace (P_line s)) = fun _ => (2 : ℂ) :=
        funext fun s => (P_mid_props hU hG (p₀ + s • v)).2.2.2
      rw [heq]; exact hasDerivAt_const 0 2
    exact h1.unique h2
  have htr_TP' : Matrix.trace (T₀ * P') = 0 := by
    have h1 : Matrix.trace (T₀ * P') =
        Matrix.trace (T₀ * (P' * P₀)) + Matrix.trace (T₀ * (P₀ * P')) := by
      conv_lhs => rw [← hP'_eq]
      rw [Matrix.mul_add, Matrix.trace_add]
    have h2 : Matrix.trace (T₀ * (P' * P₀)) = lam₁ * Matrix.trace (P₀ * P') := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, hPT, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul]
    have h3 : Matrix.trace (T₀ * (P₀ * P')) = lam₁ * Matrix.trace (P' * P₀) := by
      rw [← Matrix.mul_assoc, hTP, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_comm P₀ P']
    rw [h1, h2, h3, ← mul_add, ← Matrix.trace_add, add_comm (P₀ * P'), hP'_eq, htr_P', mul_zero]
  -- Differentiate `Tr(T_line s * P_line s) = 2 * lam_1(s)`
  have htr_TP_deriv : 2 * Complex.I * (f' 1 : ℂ) * lam₁ = Matrix.trace (T' * P₀) := by
    have hLHS : HasDerivAt (fun s => Matrix.trace (T_line s * P_line s))
        (Matrix.trace (T' * P₀ + T₀ * P')) 0 := by
      simpa [hP0_eq, hT0_eq] using (hT_deriv.mul hP').trace
    have hRHS : HasDerivAt (fun s => Matrix.trace (T_line s * P_line s))
        (2 * (Complex.I * (f' 1 : ℂ) * lam₁)) 0 := by
      have heq : (fun s => Matrix.trace (T_line s * P_line s)) =
          fun s => 2 * lam_alcove hU hG (p₀ + s • v) 1 := by
        funext s
        have hp := P_mid_props hU hG (p₀ + s • v)
        dsimp only [T_line, P_line]
        rw [hp.2.1, Matrix.trace_smul, hp.2.2.2, smul_eq_mul, mul_comm]
      rw [heq]
      exact (hlam_deriv 1).const_mul 2
    have heq := hRHS.unique hLHS
    rw [Matrix.trace_add, htr_TP', add_zero] at heq
    linear_combination heq
  -- Evaluate `Matrix.trace (T' * P₀)` via `P₀ = u uᴴ + (K u)(K u)ᴴ`
  have hP0_outer : ∀ i j, P₀ i j =
      u i * star (u j) + K_op (phiVec p₀) u i * star (K_op (phiVec p₀) u j) := by
    intro i j
    have hP0_conj := P_mid_eq_conj hU hG p₀ hQ hT
    change P_mid hU hG p₀ i j = _
    rw [hP0_conj, Matrix.mul_apply, sum_fin6_blockIdx]
    have hinner : ∀ (a : Fin 3) (r : Fin 2),
        (Q * blockDiagMat (fun k : Fin 3 => if k = 1 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0))
          i (blockIdx a r) = if a = 1 then Q i (blockIdx 1 r) else 0 := fun a r => by
      rw [Matrix.mul_apply, sum_fin6_blockIdx, Finset.sum_eq_single a]
      · simp only [blockDiagMat_apply, ↓reduceIte]
        by_cases ha1 : a = 1
        · subst ha1; simp [Matrix.one_apply]
        · simp [ha1]
      · intro c _ hc; apply Finset.sum_eq_zero; intro t _; simp [hc]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hinner]
    rw [Finset.sum_eq_single (1 : Fin 3)]
    · simp only [↓reduceIte, Fin.sum_univ_two, Matrix.star_apply, hQ0, hQ1]
    · intro a _ ha; simp [ha]
    · intro h1; exact absurd (Finset.mem_univ (1 : Fin 3)) h1
  have hUP0U_outer : ∀ i j, (U * P₀ * star U) i j =
      (U *ᵥ u) i * star ((U *ᵥ u) j) +
        K_op (psiVec p₀) (U *ᵥ u) i * star (K_op (psiVec p₀) (U *ᵥ u) j) := by
    have hUK : U *ᵥ K_op (phiVec p₀) u = star lam₁ • K_op (psiVec p₀) (U *ᵥ u) :=
      eigenvector_U_K_op hU hu_eig
    have hlam1_star : star lam₁ * lam₁ = 1 := by
      have h1 : ‖lam₁‖ = 1 := by
        simp only [lam₁, lam_alcove, norm_mul, norm_zeta0, one_mul]
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
      rw [mul_comm, RCLike.star_def, Complex.mul_conj', h1]; norm_num
    intro i j
    have hmul : (U * P₀ * star U) i j =
        ∑ k : Fin 6, ∑ l : Fin 6, U i k * P₀ k l * star (U j l) := by
      simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hmul]
    simp_rw [hP0_outer, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · calc
        ∑ k : Fin 6, ∑ l : Fin 6, U i k * (u k * star (u l)) * star (U j l)
          = (∑ k : Fin 6, U i k * u k) * (∑ l : Fin 6, star (U j l) * star (u l)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
        _ = (U *ᵥ u) i * star ((U *ᵥ u) j) := by
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    · calc
        ∑ k : Fin 6, ∑ l : Fin 6,
            U i k * (K_op (phiVec p₀) u k * star (K_op (phiVec p₀) u l)) * star (U j l)
          = (∑ k : Fin 6, U i k * K_op (phiVec p₀) u k) *
              (∑ l : Fin 6, star (U j l) * star (K_op (phiVec p₀) u l)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
        _ = (U *ᵥ K_op (phiVec p₀) u) i * star ((U *ᵥ K_op (phiVec p₀) u) j) := by
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
        _ = K_op (psiVec p₀) (U *ᵥ u) i * star (K_op (psiVec p₀) (U *ᵥ u) j) := by
            rw [hUK, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul', star_star]
            linear_combination (K_op (psiVec p₀) (U *ᵥ u) i * star (K_op (psiVec p₀) (U *ᵥ u) j)) *
              hlam1_star
  have htr_T'P0 : Matrix.trace (T' * P₀) =
      2 * Complex.I * lam₁ *
        (((∑ a : Fin 3, psiVec v a * ∑ r : Fin 2, ‖(U *ᵥ u) (blockIdx a r)‖ ^ 2) -
          (∑ b : Fin 3, phiVec v b * ∑ r : Fin 2, ‖u (blockIdx b r)‖ ^ 2) : ℝ) : ℂ) := by
    have hsplit : Matrix.trace (T' * P₀) =
        lam₁ * Matrix.trace (phaseTangent (psiVec v) * (U * P₀ * star U)) -
        lam₁ * Matrix.trace (phaseTangent (phiVec v) * P₀) :=
      trace_T'_P0_split U T₀ P₀ (phaseTangent (psiVec v)) (phaseTangent (phiVec v)) lam₁ hTP hPT
    rw [hsplit, trace_phaseTangent_outer (psiVec p₀) (U * P₀ * star U) hUP0U_outer (psiVec v),
      trace_phaseTangent_outer (phiVec p₀) P₀ hP0_outer (phiVec v)]
    have hcast1 : ((∑ a : Fin 3, psiVec v a * ∑ r : Fin 2, ‖(U *ᵥ u) (blockIdx a r)‖ ^ 2 : ℝ) : ℂ) =
        ∑ a : Fin 3, (psiVec v a : ℂ) * ((∑ r : Fin 2, ‖(U *ᵥ u) (blockIdx a r)‖ ^ 2 : ℝ) : ℂ) := by
      simp [Complex.ofReal_sum, Complex.ofReal_mul]
    have hcast2 : ((∑ b : Fin 3, phiVec v b * ∑ r : Fin 2, ‖u (blockIdx b r)‖ ^ 2 : ℝ) : ℂ) =
        ∑ b : Fin 3, (phiVec v b : ℂ) * ((∑ r : Fin 2, ‖u (blockIdx b r)‖ ^ 2 : ℝ) : ℂ) := by
      simp [Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Complex.ofReal_sub, hcast1, hcast2]
    ring
  have hf1_eq : f' 1 =
      (∑ a : Fin 3, psiVec v a * ∑ r : Fin 2, ‖(U *ᵥ u) (blockIdx a r)‖ ^ 2) -
        (∑ b : Fin 3, phiVec v b * ∑ r : Fin 2, ‖u (blockIdx b r)‖ ^ 2) := by
    have hlam1_ne : lam₁ ≠ 0 := by
      intro h0
      have h1 : ‖lam₁‖ = 1 := by
        simp only [lam₁, lam_alcove, norm_mul, norm_zeta0, one_mul]
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
      rw [h0, norm_zero] at h1; norm_num at h1
    have hcoeff_ne : 2 * Complex.I * lam₁ ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hlam1_ne
    have hEqC : (2 * Complex.I * lam₁) * (f' 1 : ℂ) =
        (2 * Complex.I * lam₁) *
          (((∑ a : Fin 3, psiVec v a * ∑ r : Fin 2, ‖(U *ᵥ u) (blockIdx a r)‖ ^ 2) -
            (∑ b : Fin 3, phiVec v b * ∑ r : Fin 2, ‖u (blockIdx b r)‖ ^ 2) : ℝ) : ℂ) := by
      rw [← htr_T'P0, ← htr_TP_deriv]; ring
    exact Complex.ofReal_injective (mul_left_cancel₀ hcoeff_ne hEqC)
  rw [← hf1_eq]
  exact hf' 1

/-- Lemma 4: Every non-degenerate unitary matrix `U ∈ G` admits an exact DXZ decomposition,
obtained at any global maximum of the continuous `2π`-periodic middle eigenphase `F₁` on `[0, 2π]⁴`. -/
theorem dxz_of_isNonDegen {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U) :
    DXZDecomp U := by
  let B : Set Param4 := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (2 * Real.pi)
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hB_nonempty : B.Nonempty := ⟨0, fun k _ => by
    change (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi)
    exact ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩
  have hcont : Continuous (fun p : Param4 => F_alcove hU hG p 1) :=
    (continuous_apply 1).comp (continuous_F_alcove hU hG)
  obtain ⟨p₀, _, hp₀_max⟩ := hB_compact.exists_isMaxOn hB_nonempty hcont.continuousOn
  -- Extend optimality from `[0, 2π]⁴` to all of `Param4` by `2π`-periodicity
  have hp₀_global : ∀ p : Param4, F_alcove hU hG p 1 ≤ F_alcove hU hG p₀ 1 := by
    intro p
    have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    let n : Fin 4 → ℤ := fun k => -⌊p k / (2 * Real.pi)⌋
    let q : Param4 := fun k => p k + 2 * Real.pi * n k
    have hqB : q ∈ B := by
      intro k _
      have hfl1 : (⌊p k / (2 * Real.pi)⌋ : ℝ) ≤ p k / (2 * Real.pi) := Int.floor_le _
      have hfl2 : p k / (2 * Real.pi) < (⌊p k / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hq_eq : q k = p k - 2 * Real.pi * (⌊p k / (2 * Real.pi)⌋ : ℝ) := by
        simp only [q, n, Int.cast_neg]; ring
      rw [hq_eq]
      constructor
      · have := (le_div_iff₀ h2pi).mp hfl1; linarith
      · have := (div_lt_iff₀ h2pi).mp hfl2; linarith
    have hper : F_alcove hU hG q 1 = F_alcove hU hG p 1 :=
      congrFun (F_alcove_periodic hU hG p n) 1
    rw [← hper]
    exact hp₀_max hqB
  -- Pick the middle Kramers eigenvector `u` at the global maximizer `p₀`
  obtain ⟨uAll, Q, hQ, hQ0, hQ1, hu_norm, hu_eig, _, hT⟩ :=
    exists_kramers_diag_alcove hU hG p₀
  let u := uAll 1
  have hderiv_zero : ∀ v : Param4,
      (∑ a : Fin 3, psiVec v a * ∑ r : Fin 2, ‖(U *ᵥ u) (blockIdx a r)‖ ^ 2) -
        (∑ b : Fin 3, phiVec v b * ∑ r : Fin 2, ‖u (blockIdx b r)‖ ^ 2) = 0 := fun v => by
    have hd := hasDerivAt_F_mid_line hU hG p₀ v hQ (hQ0 1) (hQ1 1) (hu_eig 1) hT
    have hmax : IsLocalMax (fun s : ℝ => F_alcove hU hG (p₀ + s • v) 1) 0 :=
      Filter.Eventually.of_forall fun s => by simpa using hp₀_global (p₀ + s • v)
    exact hmax.hasDerivAt_eq_zero hd
  -- Evaluate the directional derivative at the 4 coordinate directions
  let nu : Fin 3 → ℝ := fun b => ∑ r : Fin 2, ‖u (blockIdx b r)‖ ^ 2
  let nUu : Fin 3 → ℝ := fun a => ∑ r : Fin 2, ‖(U *ᵥ u) (blockIdx a r)‖ ^ 2
  have h0 : -(nu 0 - nu 2) = 0 := by
    have h := hderiv_zero ![1, 0, 0, 0]
    simp only [Fin.sum_univ_three, phiVec, psiVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    have h' : (0 : ℝ) * nUu 0 + 0 * nUu 1 + -(0 + 0) * nUu 2 -
        (1 * nu 0 + 0 * nu 1 + -(1 + 0) * nu 2) = 0 := h
    linarith
  have h1 : -(nu 1 - nu 2) = 0 := by
    have h := hderiv_zero ![0, 1, 0, 0]
    simp only [Fin.sum_univ_three, phiVec, psiVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    have h' : (0 : ℝ) * nUu 0 + 0 * nUu 1 + -(0 + 0) * nUu 2 -
        (0 * nu 0 + 1 * nu 1 + -(0 + 1) * nu 2) = 0 := h
    linarith
  have h2 : nUu 0 - nUu 2 = 0 := by
    have h := hderiv_zero ![0, 0, 1, 0]
    simp only [Fin.sum_univ_three, phiVec, psiVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    have h' : (1 : ℝ) * nUu 0 + 0 * nUu 1 + -(1 + 0) * nUu 2 -
        (0 * nu 0 + 0 * nu 1 + -(0 + 0) * nu 2) = 0 := h
    linarith
  have h3 : nUu 1 - nUu 2 = 0 := by
    have h := hderiv_zero ![0, 0, 0, 1]
    simp only [Fin.sum_univ_three, phiVec, psiVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    have h' : (0 : ℝ) * nUu 0 + 1 * nUu 1 + -(0 + 1) * nUu 2 -
        (0 * nu 0 + 0 * nu 1 + -(0 + 0) * nu 2) = 0 := h
    linarith
  have hnu_sum : nu 0 + nu 1 + nu 2 = 1 := by
    have hnorm : dotProduct (star u) u = 1 := hu_norm 1
    have hre := congrArg Complex.re hnorm
    have hLHS : (dotProduct (star u) u).re = ∑ i : Fin 6, ‖u i‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul : star (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [hmul, Complex.ofReal_re]
    rw [hLHS, sum_fin6_blockIdx, Fin.sum_univ_three] at hre
    simpa [nu] using hre
  have hnUu_sum : nUu 0 + nUu 1 + nUu 2 = 1 := by
    have hnorm : dotProduct (star (U *ᵥ u)) (U *ᵥ u) = 1 := by
      rw [dotProduct_star_unitary hU, hu_norm 1]
    have hre := congrArg Complex.re hnorm
    have hLHS : (dotProduct (star (U *ᵥ u)) (U *ᵥ u)).re = ∑ i : Fin 6, ‖(U *ᵥ u) i‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul : star ((U *ᵥ u) i) * (U *ᵥ u) i = ((‖(U *ᵥ u) i‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [hmul, Complex.ofReal_re]
    rw [hLHS, sum_fin6_blockIdx, Fin.sum_univ_three] at hre
    simpa [nUu] using hre
  have hu_eq : ∀ b : Fin 3, nu b = 1 / 3 := by
    intro b
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    rcases hb with rfl | rfl | rfl <;> linarith
  have hUu_eq : ∀ a : Fin 3, nUu a = 1 / 3 := by
    intro a
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    rcases ha with rfl | rfl | rfl <;> linarith
  exact dxz_of_kramers_equal_block_norms hU (hu_eig 1) hu_eq hUu_eq

end DxzUnitaryDecomp63
