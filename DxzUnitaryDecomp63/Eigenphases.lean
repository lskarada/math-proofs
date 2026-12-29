module

public import DxzUnitaryDecomp63.Kramers
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace DxzUnitaryDecomp63

open Matrix Filter Topology

/-! ### Concrete `ℝ⁴` parametrization of the zero-sum phase space `V₀` -/

/-- Concrete `ℝ⁴` coordinates `(φ₀, φ₁, ψ₀, ψ₁)` for `V₀ = {∑ φ = 0, ∑ ψ = 0}`. -/
abbrev Param4 := Fin 4 → ℝ

def phiVec (p : Param4) : Fin 3 → ℝ :=
  ![p 0, p 1, -(p 0 + p 1)]

def psiVec (p : Param4) : Fin 3 → ℝ :=
  ![p 2, p 3, -(p 2 + p 3)]

theorem sum_phiVec (p : Param4) : ∑ b : Fin 3, phiVec p b = 0 := by
  simp [phiVec, Fin.sum_univ_three]

theorem sum_psiVec (p : Param4) : ∑ a : Fin 3, psiVec p a = 0 := by
  simp [psiVec, Fin.sum_univ_three]

theorem phiVec_add (p q : Param4) : phiVec (p + q) = phiVec p + phiVec q := by
  ext b; fin_cases b <;> simp [phiVec, add_comm, add_left_comm, add_assoc]

theorem psiVec_add (p q : Param4) : psiVec (p + q) = psiVec p + psiVec q := by
  ext a; fin_cases a <;> simp [psiVec, add_comm, add_left_comm, add_assoc]

theorem phiVec_smul (s : ℝ) (p : Param4) : phiVec (s • p) = s • phiVec p := by
  ext b; fin_cases b <;> simp [phiVec, mul_add]

theorem psiVec_smul (s : ℝ) (p : Param4) : psiVec (s • p) = s • psiVec p := by
  ext a; fin_cases a <;> simp [psiVec, mul_add]

/-- The parametrized Kramers family `T_U(p)` for `p ∈ ℝ⁴ ≅ V₀`. -/
noncomputable def T_param (U : Matrix (Fin 6) (Fin 6) ℂ) (p : Param4) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  T_op U (phiVec p) (psiVec p)

theorem T_param_mem_unitaryGroup {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (p : Param4) :
    T_param U p ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
  T_op_mem_unitaryGroup hU (phiVec p) (psiVec p)

theorem det_T_param (U : Matrix (Fin 6) (Fin 6) ℂ) (p : Param4) :
    (T_param U p).det = (star U.det) ^ 2 := by
  rw [T_param, det_T_op]
  have h1 : ∑ a : Fin 3, (psiVec p a : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, sum_psiVec, Complex.ofReal_zero]
  have h2 : ∑ b : Fin 3, (phiVec p b : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, sum_phiVec, Complex.ofReal_zero]
  rw [h1, h2]
  simp

theorem exp_I_mul_two_pi_int (n : ℤ) :
    Complex.exp (Complex.I * ((2 * Real.pi * n : ℝ) : ℂ)) = 1 := by
  have h : Complex.I * ((2 * Real.pi * n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem phaseDiag_periodic_int (θ : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    phaseDiag (fun a => θ a + 2 * Real.pi * n a) = phaseDiag θ := by
  simp only [phaseDiag]
  congr 1
  funext a
  congr 1
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_two_pi_int, mul_one]

theorem T_param_periodic (U : Matrix (Fin 6) (Fin 6) ℂ) (p : Param4) (n : Fin 4 → ℤ) :
    T_param U (fun k => p k + 2 * Real.pi * n k) = T_param U p := by
  have hphi : phiVec (fun k => p k + 2 * Real.pi * n k) =
      fun b => phiVec p b + 2 * Real.pi * (![n 0, n 1, -(n 0 + n 1)] b) := by
    ext b; fin_cases b <;> simp [phiVec, mul_add]
    ring
  have hpsi : psiVec (fun k => p k + 2 * Real.pi * n k) =
      fun a => psiVec p a + 2 * Real.pi * (![n 2, n 3, -(n 2 + n 3)] a) := by
    ext a; fin_cases a <;> simp [psiVec, mul_add]
    ring
  simp only [T_param, T_op, hphi, hpsi, phaseDiag_periodic_int]

/-- The non-degenerate locus `G ⊆ U(6)` where `T_U(p)` has 3 distinct Kramers eigenvalues
at every `p ∈ V₀ ≅ ℝ⁴`. -/
def IsNonDegen (U : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  ∀ p : Param4,
    ∀ (lam : Fin 3 → ℂ) (Q : Matrix (Fin 6) (Fin 6) ℂ),
      Q ∈ Matrix.unitaryGroup (Fin 6) ℂ →
      T_param U p = Q * blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q →
      Function.Injective lam

/-! ### Continuity of `T_param`, Newton's identity, and constancy of `s₃` -/

theorem continuous_phaseDiag_comp {α : Type*} [TopologicalSpace α]
    (f : α → Fin 3 → ℝ) (hf : ∀ a, Continuous (fun x => f x a)) :
    Continuous (fun x => phaseDiag (f x)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
  change Continuous (fun x => phaseDiag (f x) (blockIdx a r) (blockIdx b s))
  simp only [phaseDiag, blockDiagMat_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte, mul_one]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (hf a)))
    · simp only [↓reduceIte, hrs, mul_zero]; exact continuous_const
  · simp only [hab, ↓reduceIte]; exact continuous_const

theorem continuous_T_param (U : Matrix (Fin 6) (Fin 6) ℂ) :
    Continuous (T_param U) := by
  have hphi : Continuous (fun p : Param4 => phaseDiag (phiVec p)) := by
    apply continuous_phaseDiag_comp
    intro b
    fin_cases b
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact ((continuous_apply 0).add (continuous_apply 1)).neg
  have hpsi : Continuous (fun p : Param4 => phaseDiag (psiVec p)) := by
    apply continuous_phaseDiag_comp
    intro a
    fin_cases a
    · exact continuous_apply 2
    · exact continuous_apply 3
    · exact ((continuous_apply 2).add (continuous_apply 3)).neg
  have hstar_phi : Continuous (fun p : Param4 => star (phaseDiag (phiVec p))) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun p => star (phaseDiag (phiVec p) j i))
    exact continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hphi))
  unfold T_param T_op
  exact ((continuous_const.mul hpsi).mul continuous_const).mul hstar_phi

/-- Newton elementary symmetric product `s₃(p) = (p₁³ - 3 p₁ p₂ + 2 p₃) / 6`. -/
noncomputable def s3_fn (U : Matrix (Fin 6) (Fin 6) ℂ) (p : Param4) : ℂ :=
  let p1 : ℂ := (1 / 2 : ℂ) * Matrix.trace (T_param U p)
  let p2 : ℂ := (1 / 2 : ℂ) * Matrix.trace (T_param U p ^ 2)
  let p3 : ℂ := (1 / 2 : ℂ) * Matrix.trace (T_param U p ^ 3)
  (p1 ^ 3 - 3 * p1 * p2 + 2 * p3) / 6

theorem continuous_matrix_trace : Continuous (Matrix.trace : Matrix (Fin 6) (Fin 6) ℂ → ℂ) := by
  unfold Matrix.trace Matrix.diag
  fun_prop

theorem continuous_s3_fn (U : Matrix (Fin 6) (Fin 6) ℂ) :
    Continuous (s3_fn U) := by
  have hT := continuous_T_param U
  have hp1 : Continuous (fun p => (1 / 2 : ℂ) * Matrix.trace (T_param U p)) :=
    continuous_const.mul (continuous_matrix_trace.comp hT)
  have hp2 : Continuous (fun p => (1 / 2 : ℂ) * Matrix.trace (T_param U p ^ 2)) :=
    continuous_const.mul (continuous_matrix_trace.comp (hT.pow 2))
  have hp3 : Continuous (fun p => (1 / 2 : ℂ) * Matrix.trace (T_param U p ^ 3)) :=
    continuous_const.mul (continuous_matrix_trace.comp (hT.pow 3))
  unfold s3_fn
  exact (((hp1.pow 3).sub ((continuous_const.mul hp1).mul hp2)).add
    (continuous_const.mul hp3)).div_const 6

theorem s3_fn_eq_prod {U : Matrix (Fin 6) (Fin 6) ℂ} {p : Param4}
    {lam : Fin 3 → ℂ} {Q : Matrix (Fin 6) (Fin 6) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin 6) ℂ)
    (hT : T_param U p = Q * blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q) :
    s3_fn U p = lam 0 * lam 1 * lam 2 := by
  have ht1 : Matrix.trace (T_param U p) = 2 * (lam 0 + lam 1 + lam 2) := by
    simpa [Fin.sum_univ_three] using kramers_trace_pow hQ hT 1
  have ht2 : Matrix.trace (T_param U p ^ 2) = 2 * (lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2) := by
    simpa [Fin.sum_univ_three] using kramers_trace_pow hQ hT 2
  have ht3 : Matrix.trace (T_param U p ^ 3) = 2 * (lam 0 ^ 3 + lam 1 ^ 3 + lam 2 ^ 3) := by
    simpa [Fin.sum_univ_three] using kramers_trace_pow hQ hT 3
  unfold s3_fn
  rw [ht1, ht2, ht3]
  ring

theorem s3_fn_const {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (p : Param4) :
    s3_fn U p = s3_fn U 0 := by
  have hsq : ∀ q : Param4, s3_fn U q ^ 2 = (star U.det) ^ 2 := fun q => by
    obtain ⟨lam, _, Q, hQ, _, _, _, _, _, hT⟩ :=
      exists_kramers_orthonormal_eigenvectors (T_param_mem_unitaryGroup hU q) (phiVec q)
        (T_op_mulVec_K_op U (phiVec q) (psiVec q))
    rw [s3_fn_eq_prod hQ hT, ← Fin.prod_univ_three, ← kramers_det hQ hT, det_T_param]
  let c0 := s3_fn U 0
  have hc0_sq : c0 ^ 2 = (star U.det) ^ 2 := hsq 0
  have hdet_ne : star U.det ≠ 0 := by
    intro h0
    have h1 : (U * star U).det = 1 := by rw [Matrix.mem_unitaryGroup_iff.mp hU, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose] at h1
    change U.det * star U.det = 1 at h1
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hc0_ne : c0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hc0_sq
    exact pow_ne_zero 2 hdet_ne hc0_sq.symm
  have hpm : ∀ q : Param4, s3_fn U q = c0 ∨ s3_fn U q = -c0 := fun q => by
    have hdiff : (s3_fn U q - c0) * (s3_fn U q + c0) = 0 := by
      have := (hsq q).trans hc0_sq.symm
      linear_combination this
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  let A : Set Param4 := {q | s3_fn U q = c0}
  let B : Set Param4 := {q | s3_fn U q = -c0}
  have hA_cl : IsClosed A := isClosed_eq (continuous_s3_fn U) continuous_const
  have hB_cl : IsClosed B := isClosed_eq (continuous_s3_fn U) continuous_const
  have hcover : (Set.univ : Set Param4) ⊆ A ∪ B := fun q _ => hpm q
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun q hqA hqB => by
    have hA : s3_fn U q = c0 := hqA
    have hB : s3_fn U q = -c0 := hqB
    have h2 : (2 : ℂ) * c0 = 0 := by linear_combination hB - hA
    exact hc0_ne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have h0A : (0 : Param4) ∈ A := rfl
  have hB_empty : B = ∅ := by
    by_contra hne
    obtain ⟨q0, hq0⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hconn := isPreconnected_univ (α := Param4)
    have hA_open : IsOpen A := by
      have : A = Bᶜ := by
        ext q
        constructor
        · intro hq hqB; exact Set.disjoint_left.mp hdisj hq hqB
        · intro hq; exact (hpm q).resolve_right hq
      rw [this]; exact hB_cl.isOpen_compl
    have hB_open : IsOpen B := by
      have : B = Aᶜ := by
        ext q
        constructor
        · intro hq hqA; exact Set.disjoint_left.mp hdisj hqA hq
        · intro hq; exact (hpm q).resolve_left hq
      rw [this]; exact hA_cl.isOpen_compl
    obtain ⟨q, -, hqA, hqB⟩ := hconn A B hA_open hB_open hcover ⟨0, trivial, h0A⟩ ⟨q0, trivial, hq0⟩
    exact Set.disjoint_left.mp hdisj hqA hqB
  rcases hpm p with hp | hp
  · exact hp
  · exact absurd (show p ∈ B from hp) (by rw [hB_empty]; exact Set.notMem_empty p)

theorem norm_s3_fn {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (p : Param4) :
    ‖s3_fn U p‖ = 1 := by
  obtain ⟨lam, _, Q, hQ, _, _, hlam, _, _, hT⟩ :=
    exists_kramers_orthonormal_eigenvectors (T_param_mem_unitaryGroup hU p) (phiVec p)
      (T_op_mulVec_K_op U (phiVec p) (psiVec p))
  rw [s3_fn_eq_prod hQ hT, norm_mul, norm_mul, hlam 0, hlam 1, hlam 2, mul_one, mul_one]

/-- Fixed unit cube root `ζ₀` of the constant `c₀ = s₃(0)`. -/
noncomputable def zeta0 (U : Matrix (Fin 6) (Fin 6) ℂ) : ℂ :=
  Complex.exp (Complex.I * ((Complex.arg (s3_fn U 0) / 3 : ℝ) : ℂ))

theorem norm_zeta0 (U : Matrix (Fin 6) (Fin 6) ℂ) : ‖zeta0 U‖ = 1 := by
  rw [zeta0, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem star_zeta0_mul_self (U : Matrix (Fin 6) (Fin 6) ℂ) :
    star (zeta0 U) * zeta0 U = 1 := by
  rw [mul_comm]
  exact exp_I_mul_ofReal_mul_star _

theorem zeta0_pow_three {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) :
    zeta0 U ^ 3 = s3_fn U 0 := by
  rw [zeta0, ← Complex.exp_nat_mul]
  have h1 : (3 : ℕ) * (Complex.I * ((Complex.arg (s3_fn U 0) / 3 : ℝ) : ℂ)) =
      (Complex.arg (s3_fn U 0) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1]
  have h2 := Complex.norm_mul_exp_arg_mul_I (s3_fn U 0)
  rw [norm_s3_fn hU 0, Complex.ofReal_one, one_mul] at h2
  exact h2

/-- Normalized Kramers trace `w(p) = (1/2) conj(ζ₀) Tr(T_U(p)) = μ₀ + μ₁ + μ₂`. -/
noncomputable def w_fn (U : Matrix (Fin 6) (Fin 6) ℂ) (p : Param4) : ℂ :=
  (1 / 2 : ℂ) * star (zeta0 U) * Matrix.trace (T_param U p)

theorem continuous_w_fn (U : Matrix (Fin 6) (Fin 6) ℂ) : Continuous (w_fn U) :=
  continuous_const.mul (continuous_matrix_trace.comp (continuous_T_param U))

theorem w_fn_periodic (U : Matrix (Fin 6) (Fin 6) ℂ) (p : Param4) (n : Fin 4 → ℤ) :
    w_fn U (fun k => p k + 2 * Real.pi * n k) = w_fn U p := by
  simp [w_fn, T_param_periodic]

/-- The real spectral equation `Q(w, t) = sin(3t/2) - Im(w e^{it/2})`. -/
noncomputable def Q_real (w : ℂ) (t : ℝ) : ℝ :=
  Real.sin (3 * t / 2) - (w * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))).im

/-- The `t`-derivative `∂_t Q(w, t) = (3/2) cos(3t/2) - (1/2) Re(w e^{it/2})`. -/
noncomputable def Q_real_dt (w : ℂ) (t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Real.cos (3 * t / 2) -
    (1 / 2 : ℝ) * (w * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))).re

theorem hasDerivAt_Q_real (w : ℂ) (t : ℝ) :
    HasDerivAt (Q_real w) (Q_real_dt w t) t := by
  have h1 : HasDerivAt (fun x : ℝ => Real.sin (3 * x / 2))
      (Real.cos (3 * t / 2) * (3 / 2)) t := by
    have hl : HasDerivAt (fun x : ℝ => 3 * x / 2) (3 / 2) t := by
      have := ((hasDerivAt_id t).const_mul (3 : ℝ)).div_const (2 : ℝ)
      simpa using this
    exact (Real.hasDerivAt_sin (3 * t / 2)).comp t hl
  have h2 : HasDerivAt (fun x : ℝ => w * Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)))
      (w * (Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * (Complex.I * (1 / 2 : ℂ)))) t := by
    have hl : HasDerivAt (fun x : ℝ => Complex.I * ((x / 2 : ℝ) : ℂ)) (Complex.I * (1 / 2 : ℂ)) t := by
      have hr : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id t).div_const (2 : ℝ)
      have hc : HasDerivAt (fun x : ℝ => ((x / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) t :=
        hr.ofReal_comp
      simpa using hc.const_mul Complex.I
    have hexp := (Complex.hasDerivAt_exp _).comp t hl
    exact hexp.const_mul w
  have h2_im : HasDerivAt (fun x : ℝ => (w * Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ))).im)
      ((1 / 2 : ℝ) * (w * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))).re) t := by
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h2
    have hval : Complex.imCLM
        (w * (Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * (Complex.I * (1 / 2 : ℂ)))) =
        (1 / 2 : ℝ) * (w * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))).re := by
      change (w * (Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * (Complex.I * (1 / 2 : ℂ)))).im = _
      have heq : w * (Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * (Complex.I * (1 / 2 : ℂ))) =
          ((1 / 2 : ℝ) : ℂ) * (Complex.I * (w * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)))) := by
        push_cast; ring
      rw [heq]
      simp [Complex.mul_im, Complex.mul_re]
    rw [hval] at him
    exact him
  have hsub := h1.sub h2_im
  have heq : Real.cos (3 * t / 2) * (3 / 2) -
      (1 / 2 : ℝ) * (w * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))).re = Q_real_dt w t := by
    unfold Q_real_dt; ring
  rw [heq] at hsub
  exact hsub

/-- Exact algebraic relation between the cubic `z³ - w z² + conj(w) z - 1` on `S¹` and `Q_real`. -/
theorem cubic_eq_Q_real (w : ℂ) (t : ℝ) :
    let z := Complex.exp (Complex.I * (t : ℂ))
    z ^ 3 - w * z ^ 2 + star w * z - 1 =
      2 * Complex.I * Complex.exp (Complex.I * ((3 * t / 2 : ℝ) : ℂ)) * (Q_real w t : ℂ) := by
  intro z
  have hsin : 2 * Complex.I * (Real.sin (3 * t / 2) : ℂ) =
      Complex.exp (Complex.I * ((3 * t / 2 : ℝ) : ℂ)) -
        Complex.exp (-(Complex.I * ((3 * t / 2 : ℝ) : ℂ))) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have ha : ((3 * t / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((3 * t / 2 : ℝ) : ℂ) := mul_comm _ _
    rw [ha]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  have him : 2 * Complex.I * ((w * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))).im : ℂ) =
      w * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) -
        star (w * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))) := by
    have h := Complex.sub_conj (w * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)))
    rw [RCLike.star_def, h]
    push_cast
    ring
  have hstar_half : star (w * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))) =
      star w * Complex.exp (-(Complex.I * ((t / 2 : ℝ) : ℂ))) := by
    rw [star_mul', star_exp_I_mul_ofReal]
    have he : Complex.I * ((-(t / 2) : ℝ) : ℂ) = -(Complex.I * ((t / 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [he, mul_comm]
  have hmul_sub : 2 * Complex.I * (Q_real w t : ℂ) =
      (Complex.exp (Complex.I * ((3 * t / 2 : ℝ) : ℂ)) -
        Complex.exp (-(Complex.I * ((3 * t / 2 : ℝ) : ℂ)))) -
      (w * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) -
        star w * Complex.exp (-(Complex.I * ((t / 2 : ℝ) : ℂ)))) := by
    rw [Q_real, Complex.ofReal_sub, mul_sub, hsin, him, hstar_half]
  calc
    z ^ 3 - w * z ^ 2 + star w * z - 1
      = Complex.exp (Complex.I * ((3 * t / 2 : ℝ) : ℂ)) *
        ((Complex.exp (Complex.I * ((3 * t / 2 : ℝ) : ℂ)) -
          Complex.exp (-(Complex.I * ((3 * t / 2 : ℝ) : ℂ)))) -
        (w * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) -
          star w * Complex.exp (-(Complex.I * ((t / 2 : ℝ) : ℂ))))) := by
        simp only [z, ← Complex.exp_nat_mul, mul_sub, ← Complex.exp_add]
        have e3 : Complex.I * ((3 * t / 2 : ℝ) : ℂ) + Complex.I * ((3 * t / 2 : ℝ) : ℂ) =
            (3 : ℕ) * (Complex.I * (t : ℂ)) := by push_cast; ring
        have e0 : Complex.I * ((3 * t / 2 : ℝ) : ℂ) + -(Complex.I * ((3 * t / 2 : ℝ) : ℂ)) = 0 := by
          ring
        have e2 : Complex.I * ((3 * t / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) =
            (2 : ℕ) * (Complex.I * (t : ℂ)) := by push_cast; ring
        have e1 : Complex.I * ((3 * t / 2 : ℝ) : ℂ) + -(Complex.I * ((t / 2 : ℝ) : ℂ)) =
            Complex.I * (t : ℂ) := by push_cast; ring
        rw [mul_left_comm (Complex.exp _) w, mul_left_comm (Complex.exp _) (star w),
          ← Complex.exp_add, ← Complex.exp_add, e3, e0, e2, e1, Complex.exp_zero]
        ring
    _ = Complex.exp (Complex.I * ((3 * t / 2 : ℝ) : ℂ)) * (2 * Complex.I * (Q_real w t : ℂ)) := by
        rw [← hmul_sub]
    _ = 2 * Complex.I * Complex.exp (Complex.I * ((3 * t / 2 : ℝ) : ℂ)) * (Q_real w t : ℂ) := by
        ring

theorem cubic_factor_of_unit_prod {μ : Fin 3 → ℂ}
    (hnorm : ∀ k, ‖μ k‖ = 1) (hprod : μ 0 * μ 1 * μ 2 = 1) (z : ℂ) :
    let w := μ 0 + μ 1 + μ 2
    z ^ 3 - w * z ^ 2 + star w * z - 1 = (z - μ 0) * (z - μ 1) * (z - μ 2) := by
  intro w
  have hstar_mul : ∀ k, star (μ k) * μ k = 1 := fun k => by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj', hnorm k]
    norm_num
  have h0 : star (μ 0) = μ 1 * μ 2 := by
    calc
      star (μ 0) = star (μ 0) * (μ 0 * μ 1 * μ 2) := by rw [hprod, mul_one]
      _ = (star (μ 0) * μ 0) * (μ 1 * μ 2) := by ring
      _ = μ 1 * μ 2 := by rw [hstar_mul 0, one_mul]
  have h1 : star (μ 1) = μ 0 * μ 2 := by
    calc
      star (μ 1) = star (μ 1) * (μ 0 * μ 1 * μ 2) := by rw [hprod, mul_one]
      _ = (star (μ 1) * μ 1) * (μ 0 * μ 2) := by ring
      _ = μ 0 * μ 2 := by rw [hstar_mul 1, one_mul]
  have h2 : star (μ 2) = μ 0 * μ 1 := by
    calc
      star (μ 2) = star (μ 2) * (μ 0 * μ 1 * μ 2) := by rw [hprod, mul_one]
      _ = (star (μ 2) * μ 2) * (μ 0 * μ 1) := by ring
      _ = μ 0 * μ 1 := by rw [hstar_mul 2, one_mul]
  have hsw : star w = μ 0 * μ 1 + μ 1 * μ 2 + μ 2 * μ 0 := by
    simp only [w, star_add, h0, h1, h2]
    ring
  rw [hsw]
  calc
    z ^ 3 - w * z ^ 2 + (μ 0 * μ 1 + μ 1 * μ 2 + μ 2 * μ 0) * z - 1
      = z ^ 3 - (μ 0 + μ 1 + μ 2) * z ^ 2 + (μ 0 * μ 1 + μ 1 * μ 2 + μ 2 * μ 0) * z -
        (μ 0 * μ 1 * μ 2) := by rw [hprod]
    _ = (z - μ 0) * (z - μ 1) * (z - μ 2) := by ring

theorem Q_real_eq_zero_iff_mem {μ : Fin 3 → ℂ}
    (hnorm : ∀ k, ‖μ k‖ = 1) (hprod : μ 0 * μ 1 * μ 2 = 1) (t : ℝ) :
    Q_real (μ 0 + μ 1 + μ 2) t = 0 ↔
      ∃ k : Fin 3, Complex.exp (Complex.I * (t : ℂ)) = μ k := by
  have hEq := (cubic_eq_Q_real (μ 0 + μ 1 + μ 2) t).symm.trans
    (cubic_factor_of_unit_prod hnorm hprod (Complex.exp (Complex.I * (t : ℂ))))
  have hne : 2 * Complex.I * Complex.exp (Complex.I * ((3 * t / 2 : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.exp_ne_zero _)
  constructor
  · intro hQ
    rw [hQ, Complex.ofReal_zero, mul_zero] at hEq
    rcases mul_eq_zero.mp hEq.symm with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact ⟨0, sub_eq_zero.mp h0⟩
      · exact ⟨1, sub_eq_zero.mp h1⟩
    · exact ⟨2, sub_eq_zero.mp h2⟩
  · rintro ⟨k, hk⟩
    have hzero : (Complex.exp (Complex.I * (t : ℂ)) - μ 0) *
        (Complex.exp (Complex.I * (t : ℂ)) - μ 1) *
        (Complex.exp (Complex.I * (t : ℂ)) - μ 2) = 0 := by
      fin_cases k <;> simp [hk]
    rw [hzero] at hEq
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_left hne)

private theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

theorem Q_real_dt_ne_zero_of_distinct {μ : Fin 3 → ℂ}
    (hnorm : ∀ k, ‖μ k‖ = 1) (hprod : μ 0 * μ 1 * μ 2 = 1)
    (hinj : Function.Injective μ) {t : ℝ} {k : Fin 3}
    (ht : Complex.exp (Complex.I * (t : ℂ)) = μ k) :
    Q_real_dt (μ 0 + μ 1 + μ 2) t ≠ 0 := by
  let w := μ 0 + μ 1 + μ 2
  let f : ℝ → ℂ := fun x =>
    (Complex.exp (Complex.I * (x : ℂ)) - μ 0) *
    (Complex.exp (Complex.I * (x : ℂ)) - μ 1) *
    (Complex.exp (Complex.I * (x : ℂ)) - μ 2)
  have hf_eq : f = fun x =>
      2 * Complex.I * Complex.exp (Complex.I * ((3 * x / 2 : ℝ) : ℂ)) * (Q_real w x : ℂ) := by
    funext x
    exact (cubic_factor_of_unit_prod hnorm hprod _).symm.trans (cubic_eq_Q_real w x)
  have hQ0 : Q_real w t = 0 := (Q_real_eq_zero_iff_mem hnorm hprod t).mpr ⟨k, ht⟩
  have hderiv_rhs : HasDerivAt f
      (2 * Complex.I * Complex.exp (Complex.I * ((3 * t / 2 : ℝ) : ℂ)) * (Q_real_dt w t : ℂ)) t := by
    rw [hf_eq]
    have h1 : HasDerivAt (fun x : ℝ => 2 * Complex.I *
        Complex.exp (Complex.I * ((3 * x / 2 : ℝ) : ℂ)))
        (2 * Complex.I * (Complex.exp (Complex.I * ((3 * t / 2 : ℝ) : ℂ)) *
          (Complex.I * (3 / 2 : ℂ)))) t := by
      have hl : HasDerivAt (fun x : ℝ => Complex.I * ((3 * x / 2 : ℝ) : ℂ))
          (Complex.I * (3 / 2 : ℂ)) t := by
        have hr : HasDerivAt (fun x : ℝ => 3 * x / 2) (3 / 2 : ℝ) t := by
          simpa using ((hasDerivAt_id t).const_mul (3 : ℝ)).div_const (2 : ℝ)
        simpa using hr.ofReal_comp.const_mul Complex.I
      exact ((Complex.hasDerivAt_exp _).comp t hl).const_mul _
    have h2 : HasDerivAt (fun x : ℝ => (Q_real w x : ℂ)) (Q_real_dt w t : ℂ) t :=
      (hasDerivAt_Q_real w t).ofReal_comp
    have hm := h1.fun_mul h2
    simpa [hQ0] using hm
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    have hl : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul Complex.I
    have h : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t :=
      (Complex.hasDerivAt_exp _).comp t hl
    simpa [mul_comm] using h
  have hderiv_lhs : HasDerivAt f
      (((Complex.I * μ k * (μ k - μ 1) + (μ k - μ 0) * (Complex.I * μ k)) * (μ k - μ 2)) +
        (μ k - μ 0) * (μ k - μ 1) * (Complex.I * μ k)) t := by
    have h0 := hexp.sub_const (μ 0)
    have h1 := hexp.sub_const (μ 1)
    have h2 := hexp.sub_const (μ 2)
    have hm := (h0.fun_mul h1).fun_mul h2
    simpa [f, ht] using hm
  have hEq := hderiv_rhs.unique hderiv_lhs
  intro hdt0
  rw [hdt0, Complex.ofReal_zero, mul_zero] at hEq
  have hmu_ne : μ k ≠ 0 := by
    intro h0; have := hnorm k; rw [h0, norm_zero] at this; norm_num at this
  have hne01 : μ 0 ≠ μ 1 := fun h => by have := hinj h; exact absurd this (by decide)
  have hne02 : μ 0 ≠ μ 2 := fun h => by have := hinj h; exact absurd this (by decide)
  have hne12 : μ 1 ≠ μ 2 := fun h => by have := hinj h; exact absurd this (by decide)
  rcases fin3_cases k with rfl | rfl | rfl
  · simp only [sub_self, zero_mul, add_zero] at hEq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hmu_ne)
      (sub_ne_zero.mpr hne01)) (sub_ne_zero.mpr hne02) hEq.symm
  · simp only [sub_self, mul_zero, zero_add, zero_mul, add_zero] at hEq
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne01.symm)
      (mul_ne_zero Complex.I_ne_zero hmu_ne)) (sub_ne_zero.mpr hne12) hEq.symm
  · simp only [sub_self, mul_zero, zero_add] at hEq
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne02.symm)
      (sub_ne_zero.mpr hne12.symm)) (mul_ne_zero Complex.I_ne_zero hmu_ne) hEq.symm

/-! ### Unique Weyl-alcove eigenphase lifts `F₀ < F₁ < F₂ < F₀ + 2π`, `F₀ + F₁ + F₂ = 0` -/

/-- The Weyl-alcove specification for a sorted eigenphase triple of a unit-product 3-set `{μ_j}`. -/
def IsWeylAlcove (μ : Fin 3 → ℂ) (F : Fin 3 → ℝ) : Prop :=
  F 0 < F 1 ∧ F 1 < F 2 ∧ F 2 < F 0 + 2 * Real.pi ∧
  F 0 + F 1 + F 2 = 0 ∧
  ∀ k : Fin 3, ∃ j : Fin 3, Complex.exp (Complex.I * (F k : ℂ)) = μ j

theorem weylAlcove_bounds {μ : Fin 3 → ℂ} {F : Fin 3 → ℝ} (hF : IsWeylAlcove μ F) :
    ∀ k : Fin 3, F k ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi) := by
  obtain ⟨h01, h12, h20, hsum, _⟩ := hF
  have hpi : 0 < Real.pi := Real.pi_pos
  intro k
  rcases fin3_cases k with rfl | rfl | rfl <;> constructor <;> linarith

private theorem exp_I_eq_iff_exists_int {x y : ℝ} :
    Complex.exp (Complex.I * (x : ℂ)) = Complex.exp (Complex.I * (y : ℂ)) ↔
      ∃ m : ℤ, x = y + 2 * Real.pi * m := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 : Complex.I * ((x - y - 2 * Real.pi * m : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination hm
    have h2 : ((x - y - 2 * Real.pi * m : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
    linarith [Complex.ofReal_eq_zero.mp h2]
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast; ring

theorem existsUnique_weylAlcove {μ : Fin 3 → ℂ}
    (hnorm : ∀ k, ‖μ k‖ = 1) (hprod : μ 0 * μ 1 * μ 2 = 1) (hinj : Function.Injective μ) :
    ∃! F : Fin 3 → ℝ, IsWeylAlcove μ F := by
  -- Existence via lifts in `[0, 2π)`
  have hexist : ∃ F : Fin 3 → ℝ, IsWeylAlcove μ F := by
    let α : Fin 3 → ℝ := fun j =>
      if 0 ≤ Complex.arg (μ j) then Complex.arg (μ j) else Complex.arg (μ j) + 2 * Real.pi
    have hα_range : ∀ j, 0 ≤ α j ∧ α j < 2 * Real.pi := fun j => by
      dsimp only [α]
      have h1 := Complex.neg_pi_lt_arg (μ j)
      have h2 := Complex.arg_le_pi (μ j)
      split_ifs with h <;> constructor <;> linarith [Real.pi_pos]
    have hα_exp : ∀ j, Complex.exp (Complex.I * (α j : ℂ)) = μ j := fun j => by
      have hbase : Complex.exp (Complex.I * (Complex.arg (μ j) : ℂ)) = μ j := by
        have h := Complex.norm_mul_exp_arg_mul_I (μ j)
        rw [hnorm j, Complex.ofReal_one, one_mul, mul_comm] at h
        exact h
      dsimp only [α]
      split_ifs with h
      · exact hbase
      · rw [Complex.ofReal_add, mul_add, Complex.exp_add, hbase]
        have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
          simpa using exp_I_mul_two_pi_int 1
        rw [h2pi, mul_one]
    have hα_inj : Function.Injective α := fun i j hij => by
      apply hinj
      rw [← hα_exp i, ← hα_exp j, hij]
    -- Sort `α 0, α 1, α 2` into `a0 < a1 < a2`
    let s : Finset ℝ := Finset.image α Finset.univ
    have hs_card : s.card = 3 := by
      rw [Finset.card_image_of_injective _ hα_inj, Finset.card_univ, Fintype.card_fin]
    let e := s.orderEmbOfFin hs_card
    let a : Fin 3 → ℝ := fun k => e k
    have ha_lt01 : a 0 < a 1 := e.strictMono (by decide)
    have ha_lt12 : a 1 < a 2 := e.strictMono (by decide)
    have ha_mem : ∀ k, ∃ j, a k = α j := fun k => by
      have hm : a k ∈ s := Finset.orderEmbOfFin_mem s hs_card k
      rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
      exact ⟨j, hj.symm⟩
    choose σ hσ using ha_mem
    have hσ_inj : Function.Injective σ := fun i j hij => by
      have : a i = a j := by rw [hσ i, hσ j, hij]
      exact e.injective this
    have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
    have ha_range : ∀ k, 0 ≤ a k ∧ a k < 2 * Real.pi := fun k => by
      rw [hσ k]; exact hα_range (σ k)
    have ha_exp : ∀ k, Complex.exp (Complex.I * (a k : ℂ)) = μ (σ k) := fun k => by
      rw [hσ k]; exact hα_exp (σ k)
    have hsum_exp : Complex.exp (Complex.I * ((a 0 + a 1 + a 2 : ℝ) : ℂ)) = 1 := by
      have h1 : Complex.exp (Complex.I * ((a 0 + a 1 + a 2 : ℝ) : ℂ)) =
          ∏ k : Fin 3, Complex.exp (Complex.I * (a k : ℂ)) := by
        rw [Fin.prod_univ_three, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [h1]
      simp_rw [ha_exp]
      rw [Fintype.prod_equiv (Equiv.ofBijective σ hσ_bij) (fun k => μ (σ k)) μ (fun _ => rfl),
        Fin.prod_univ_three]
      exact hprod
    have hsum_int : ∃ m : ℤ, a 0 + a 1 + a 2 = 2 * Real.pi * m := by
      have h := exp_I_eq_iff_exists_int.mp (by simpa using hsum_exp :
        Complex.exp (Complex.I * ((a 0 + a 1 + a 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * ((0 : ℝ) : ℂ)))
      rcases h with ⟨m, hm⟩
      exact ⟨m, by linarith⟩
    rcases hsum_int with ⟨m, hm⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    have hm_gt : (0 : ℝ) < m := by nlinarith [(ha_range 0).1, ha_lt01, ha_lt12]
    have hm_lt : (m : ℝ) < 3 := by nlinarith [(ha_range 0).2, (ha_range 1).2, (ha_range 2).2]
    have hm_cases : m = 1 ∨ m = 2 := by
      have h1 : (0 : ℤ) < m := by exact_mod_cast hm_gt
      have h2 : m < (3 : ℤ) := by exact_mod_cast hm_lt
      omega
    rcases hm_cases with rfl | rfl
    · refine ⟨![a 2 - 2 * Real.pi, a 0, a 1], ?_, ?_, ?_, ?_, ?_⟩
      · simp; linarith [(ha_range 2).2, (ha_range 0).1]
      · simp [ha_lt01]
      · simp [ha_lt12]
      · simp; push_cast at hm; linarith [hm]
      · intro k
        rcases fin3_cases k with rfl | rfl | rfl
        · refine ⟨σ 2, ?_⟩
          simp only [Matrix.cons_val_zero, ← ha_exp 2]
          exact exp_I_eq_iff_exists_int.mpr ⟨-1, by push_cast; ring⟩
        · exact ⟨σ 0, by simpa using ha_exp 0⟩
        · exact ⟨σ 1, by simpa using ha_exp 1⟩
    · refine ⟨![a 1 - 2 * Real.pi, a 2 - 2 * Real.pi, a 0], ?_, ?_, ?_, ?_, ?_⟩
      · simp [ha_lt12]
      · simp; linarith [(ha_range 2).2, (ha_range 0).1]
      · simp [ha_lt01]
      · simp; push_cast at hm; linarith [hm]
      · intro k
        rcases fin3_cases k with rfl | rfl | rfl
        · refine ⟨σ 1, ?_⟩
          simp only [Matrix.cons_val_zero, ← ha_exp 1]
          exact exp_I_eq_iff_exists_int.mpr ⟨-1, by push_cast; ring⟩
        · refine ⟨σ 2, ?_⟩
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← ha_exp 2]
          exact exp_I_eq_iff_exists_int.mpr ⟨-1, by push_cast; ring⟩
        · exact ⟨σ 0, by simpa using ha_exp 0⟩
  -- Uniqueness
  obtain ⟨F, hF⟩ := hexist
  refine ⟨F, hF, fun G hG => ?_⟩
  obtain ⟨hF01, hF12, hF20, hFsum, hFmem⟩ := hF
  obtain ⟨hG01, hG12, hG20, hGsum, hGmem⟩ := hG
  have hF_inj : Function.Injective (fun k => Complex.exp (Complex.I * (F k : ℂ))) := by
    intro a b hab
    obtain ⟨m, hm⟩ := exp_I_eq_iff_exists_int.mp hab
    have hpi := Real.pi_pos
    have hlt : |F a - F b| < 2 * Real.pi := by
      rw [abs_lt]
      rcases fin3_cases a with rfl | rfl | rfl <;>
        rcases fin3_cases b with rfl | rfl | rfl <;> constructor <;> linarith
    have hm0 : m = 0 := by
      have habs : |(m : ℝ)| < 1 := by
        have h1 : |2 * Real.pi * (m : ℝ)| < 2 * Real.pi := by
          have : F a - F b = 2 * Real.pi * m := by linarith
          rwa [← this]
        rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.pi)] at h1
        nlinarith
      have h1 : -(1 : ℤ) < m := by exact_mod_cast (abs_lt.mp habs).1
      have h2 : m < (1 : ℤ) := by exact_mod_cast (abs_lt.mp habs).2
      omega
    subst hm0
    have hEq : F a = F b := by simp only [Int.cast_zero, mul_zero, add_zero] at hm; exact hm
    by_contra hne
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;> first | exact hne rfl | linarith
  have hG_inj : Function.Injective (fun k => Complex.exp (Complex.I * (G k : ℂ))) := by
    intro a b hab
    obtain ⟨m, hm⟩ := exp_I_eq_iff_exists_int.mp hab
    have hpi := Real.pi_pos
    have hlt : |G a - G b| < 2 * Real.pi := by
      rw [abs_lt]
      rcases fin3_cases a with rfl | rfl | rfl <;>
        rcases fin3_cases b with rfl | rfl | rfl <;> constructor <;> linarith
    have hm0 : m = 0 := by
      have habs : |(m : ℝ)| < 1 := by
        have h1 : |2 * Real.pi * (m : ℝ)| < 2 * Real.pi := by
          have : G a - G b = 2 * Real.pi * m := by linarith
          rwa [← this]
        rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.pi)] at h1
        nlinarith
      have h1 : -(1 : ℤ) < m := by exact_mod_cast (abs_lt.mp habs).1
      have h2 : m < (1 : ℤ) := by exact_mod_cast (abs_lt.mp habs).2
      omega
    subst hm0
    have hEq : G a = G b := by simp only [Int.cast_zero, mul_zero, add_zero] at hm; exact hm
    by_contra hne
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;> first | exact hne rfl | linarith
  -- Map each `k` to the matching index `τ k` in `F`
  have hF_surj : ∀ j : Fin 3, ∃ k : Fin 3, Complex.exp (Complex.I * (F k : ℂ)) = μ j := by
    choose ρ hρ using hFmem
    have hρ_inj : Function.Injective ρ := fun a b hab => by
      apply hF_inj
      dsimp only
      rw [hρ a, hρ b, hab]
    have hρ_surj : Function.Surjective ρ := (Finite.injective_iff_bijective.mp hρ_inj).2
    intro j
    obtain ⟨k, rfl⟩ := hρ_surj j
    exact ⟨k, hρ k⟩
  have hmatch : ∀ k : Fin 3, ∃ r : Fin 3, ∃ m : ℤ, G k = F r + 2 * Real.pi * m := fun k => by
    obtain ⟨j, hj⟩ := hGmem k
    obtain ⟨r, hr⟩ := hF_surj j
    obtain ⟨m, hm⟩ := exp_I_eq_iff_exists_int.mp (hj.trans hr.symm)
    exact ⟨r, m, hm⟩
  choose τ m hGm using hmatch
  have hτ_inj : Function.Injective τ := fun a b hab => by
    apply hG_inj
    dsimp only
    have ha : Complex.exp (Complex.I * (G a : ℂ)) = Complex.exp (Complex.I * (F (τ a) : ℂ)) :=
      exp_I_eq_iff_exists_int.mpr ⟨m a, hGm a⟩
    have hb : Complex.exp (Complex.I * (G b : ℂ)) = Complex.exp (Complex.I * (F (τ b) : ℂ)) :=
      exp_I_eq_iff_exists_int.mpr ⟨m b, hGm b⟩
    rw [ha, hb, hab]
  have hτ_bij : Function.Bijective τ := Finite.injective_iff_bijective.mp hτ_inj
  have hFτ_sum : ∑ k : Fin 3, F (τ k) = 0 := by
    rw [Fintype.sum_equiv (Equiv.ofBijective τ hτ_bij) (fun k => F (τ k)) F (fun _ => rfl),
      Fin.sum_univ_three]
    exact hFsum
  have hm_sum : m 0 + m 1 + m 2 = 0 := by
    have h1 : (∑ k : Fin 3, G k) = (∑ k : Fin 3, F (τ k)) + 2 * Real.pi * ∑ k : Fin 3, (m k : ℝ) := by
      simp_rw [hGm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Fin.sum_univ_three, hGsum, hFτ_sum, zero_add] at h1
    have h2 : ∑ k : Fin 3, (m k : ℝ) = 0 := by nlinarith [Real.pi_pos]
    rw [Fin.sum_univ_three] at h2
    exact_mod_cast h2
  have hm_rel : ∀ k : Fin 3,
      (τ 0 ≤ τ k → m k = m 0) ∧ (τ k < τ 0 → m k = m 0 + 1) := fun k => by
    have hdiff : G k - G 0 = (F (τ k) - F (τ 0)) + 2 * Real.pi * ((m k - m 0 : ℤ) : ℝ) := by
      rw [hGm k, hGm 0]; push_cast; ring
    have hG_ge : 0 ≤ G k - G 0 := by rcases fin3_cases k with rfl | rfl | rfl <;> linarith
    have hG_lt : G k - G 0 < 2 * Real.pi := by rcases fin3_cases k with rfl | rfl | rfl <;> linarith
    have hpi := Real.pi_pos
    constructor
    · intro hle
      have hF_ge : 0 ≤ F (τ k) - F (τ 0) := by
        rcases fin3_cases (τ 0) with h1 | h1 | h1 <;> rcases fin3_cases (τ k) with h2 | h2 | h2 <;>
          rw [h1, h2] at hle ⊢ <;> first | linarith | (exfalso; revert hle; decide)
      have hF_lt : F (τ k) - F (τ 0) < 2 * Real.pi := by
        rcases fin3_cases (τ 0) with h1 | h1 | h1 <;> rcases fin3_cases (τ k) with h2 | h2 | h2 <;>
          rw [h1, h2] <;> linarith
      have hd1 : -1 < ((m k - m 0 : ℤ) : ℝ) := by nlinarith
      have hd2 : ((m k - m 0 : ℤ) : ℝ) < 1 := by nlinarith
      have h1 : (-1 : ℤ) < m k - m 0 := by exact_mod_cast hd1
      have h2 : m k - m 0 < (1 : ℤ) := by exact_mod_cast hd2
      omega
    · intro hlt
      have hF_neg : F (τ k) - F (τ 0) < 0 := by
        rcases fin3_cases (τ 0) with h1 | h1 | h1 <;> rcases fin3_cases (τ k) with h2 | h2 | h2 <;>
          rw [h1, h2] at hlt ⊢ <;> first | linarith | (exfalso; revert hlt; decide)
      have hF_gt : -(2 * Real.pi) < F (τ k) - F (τ 0) := by
        rcases fin3_cases (τ 0) with h1 | h1 | h1 <;> rcases fin3_cases (τ k) with h2 | h2 | h2 <;>
          rw [h1, h2] <;> linarith
      have hd1 : (0 : ℝ) < ((m k - m 0 : ℤ) : ℝ) := by nlinarith
      have hd2 : ((m k - m 0 : ℤ) : ℝ) < 2 := by nlinarith
      have h1 : (0 : ℤ) < m k - m 0 := by exact_mod_cast hd1
      have h2 : m k - m 0 < (2 : ℤ) := by exact_mod_cast hd2
      omega
  have hτ0_eq : τ 0 = 0 := by
    have h01 : τ 0 ≠ τ 1 := fun h => absurd (hτ_inj h) (by decide)
    have h02 : τ 0 ≠ τ 2 := fun h => absurd (hτ_inj h) (by decide)
    have h12 : τ 1 ≠ τ 2 := fun h => absurd (hτ_inj h) (by decide)
    have hm1 := hm_rel 1
    have hm2 := hm_rel 2
    rcases fin3_cases (τ 0) with h0 | h0 | h0 <;>
      rcases fin3_cases (τ 1) with h1 | h1 | h1 <;>
      rcases fin3_cases (τ 2) with h2 | h2 | h2
    all_goals try exact h0
    all_goals simp only [h0, h1, h2] at h01 h02 h12 hm1 hm2
    all_goals first
      | exact absurd rfl h01
      | exact absurd rfl h02
      | exact absurd rfl h12
      | (exfalso; have := hm1.1 (by decide); have := hm2.2 (by decide); omega)
      | (exfalso; have := hm1.2 (by decide); have := hm2.1 (by decide); omega)
      | (exfalso; have := hm1.2 (by decide); have := hm2.2 (by decide); omega)
  have hm1_eq : m 1 = m 0 := (hm_rel 1).1 (by rw [hτ0_eq]; exact Fin.zero_le _)
  have hm2_eq : m 2 = m 0 := (hm_rel 2).1 (by rw [hτ0_eq]; exact Fin.zero_le _)
  have hm0 : m 0 = 0 := by omega
  have hm1 : m 1 = 0 := by omega
  have hm2 : m 2 = 0 := by omega
  have hG_eq_Fτ : ∀ k, G k = F (τ k) := fun k => by
    rcases fin3_cases k with rfl | rfl | rfl <;> simp [hGm, hm0, hm1, hm2]
  have hτ_id : ∀ k, τ k = k := by
    have hτ1 : τ 1 = 1 := by
      have h01 : τ 0 ≠ τ 1 := fun h => absurd (hτ_inj h) (by decide)
      have h02 : τ 0 ≠ τ 2 := fun h => absurd (hτ_inj h) (by decide)
      have h12 : τ 1 ≠ τ 2 := fun h => absurd (hτ_inj h) (by decide)
      have hlt12 : F (τ 1) < F (τ 2) := by rw [← hG_eq_Fτ 1, ← hG_eq_Fτ 2]; exact hG12
      rw [hτ0_eq] at h01 h02
      rcases fin3_cases (τ 1) with h1 | h1 | h1 <;> rcases fin3_cases (τ 2) with h2 | h2 | h2 <;>
        simp only [h1, h2] at h01 h02 h12 hlt12 ⊢ <;>
        first | exact absurd rfl h01.symm | exact absurd rfl h02.symm | exact absurd rfl h12 | linarith
    have hτ2 : τ 2 = 2 := by
      have h02 : τ 0 ≠ τ 2 := fun h => absurd (hτ_inj h) (by decide)
      have h12 : τ 1 ≠ τ 2 := fun h => absurd (hτ_inj h) (by decide)
      rw [hτ0_eq] at h02; rw [hτ1] at h12
      rcases fin3_cases (τ 2) with h2 | h2 | h2 <;>
        simp only [h2] at h02 h12 ⊢ <;>
        first | exact absurd rfl h02.symm | exact absurd rfl h12.symm
    intro k
    rcases fin3_cases k with rfl | rfl | rfl <;> assumption
  ext k
  rw [hG_eq_Fτ k, hτ_id k]

/-! ### Global Weyl-alcove eigenphase functions `F_alcove` for `U ∈ G` -/

/-- At each `p ∈ Param4`, for `U ∈ G`, extract the unique Weyl-alcove eigenphase triple
`F₀(p) < F₁(p) < F₂(p) < F₀(p) + 2π` with `F₀ + F₁ + F₂ = 0`. -/
theorem existsUnique_weylAlcove_at {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U) (p : Param4) :
    ∃! F : Fin 3 → ℝ,
      F 0 < F 1 ∧ F 1 < F 2 ∧ F 2 < F 0 + 2 * Real.pi ∧
      F 0 + F 1 + F 2 = 0 ∧
      ∀ k : Fin 3, Q_real (w_fn U p) (F k) = 0 := by
  obtain ⟨lam, _, Q, hQ, _, _, hlam_norm, _, _, hT⟩ :=
    exists_kramers_orthonormal_eigenvectors (T_param_mem_unitaryGroup hU p) (phiVec p)
      (T_op_mulVec_K_op U (phiVec p) (psiVec p))
  have hlam_inj : Function.Injective lam := hG p lam Q hQ hT
  let μ : Fin 3 → ℂ := fun k => star (zeta0 U) * lam k
  have hμ_norm : ∀ k, ‖μ k‖ = 1 := fun k => by
    simp only [μ, norm_mul, norm_star, norm_zeta0, hlam_norm k, mul_one]
  have hμ_prod : μ 0 * μ 1 * μ 2 = 1 := by
    have hs3 : lam 0 * lam 1 * lam 2 = s3_fn U 0 :=
      (s3_fn_eq_prod hQ hT).symm.trans (s3_fn_const hU p)
    calc
      μ 0 * μ 1 * μ 2 = (star (zeta0 U) ^ 3) * (lam 0 * lam 1 * lam 2) := by
        simp only [μ]; ring
      _ = (star (zeta0 U) ^ 3) * (zeta0 U ^ 3) := by rw [hs3, zeta0_pow_three hU]
      _ = (star (zeta0 U) * zeta0 U) ^ 3 := by ring
      _ = 1 := by rw [star_zeta0_mul_self, one_pow]
  have hμ_inj : Function.Injective μ := fun a b hab => by
    apply hlam_inj
    have hne : star (zeta0 U) ≠ 0 := by
      intro h0; have := norm_zeta0 U; rw [← norm_star, h0, norm_zero] at this; norm_num at this
    exact mul_left_cancel₀ hne hab
  have hw_eq : w_fn U p = μ 0 + μ 1 + μ 2 := by
    have htr := kramers_trace_pow hQ hT 1
    simp only [pow_one, Fin.sum_univ_three] at htr
    rw [w_fn, htr]
    simp only [μ]; ring
  obtain ⟨F, hF, hFuniq⟩ := existsUnique_weylAlcove hμ_norm hμ_prod hμ_inj
  refine ⟨F, ?_, ?_⟩
  · refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, fun k => ?_⟩
    rw [hw_eq]
    exact (Q_real_eq_zero_iff_mem hμ_norm hμ_prod (F k)).mpr (hF.2.2.2.2 k)
  · intro G hG'
    apply hFuniq
    refine ⟨hG'.1, hG'.2.1, hG'.2.2.1, hG'.2.2.2.1, fun k => ?_⟩
    have hQ := hG'.2.2.2.2 k
    rw [hw_eq] at hQ
    exact (Q_real_eq_zero_iff_mem hμ_norm hμ_prod (G k)).mp hQ

/-- The globally defined Weyl-alcove eigenphases `F_alcove U hU hG : Param4 → Fin 3 → ℝ`. -/
noncomputable def F_alcove {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U) (p : Param4) : Fin 3 → ℝ :=
  (existsUnique_weylAlcove_at hU hG p).choose

theorem F_alcove_spec {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U) (p : Param4) :
    let F := F_alcove hU hG p
    F 0 < F 1 ∧ F 1 < F 2 ∧ F 2 < F 0 + 2 * Real.pi ∧
    F 0 + F 1 + F 2 = 0 ∧
    ∀ k : Fin 3, Q_real (w_fn U p) (F k) = 0 :=
  (existsUnique_weylAlcove_at hU hG p).choose_spec.1

theorem F_alcove_unique {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U) (p : Param4)
    {G : Fin 3 → ℝ}
    (h01 : G 0 < G 1) (h12 : G 1 < G 2) (h20 : G 2 < G 0 + 2 * Real.pi)
    (hsum : G 0 + G 1 + G 2 = 0) (hQ : ∀ k : Fin 3, Q_real (w_fn U p) (G k) = 0) :
    G = F_alcove hU hG p :=
  (existsUnique_weylAlcove_at hU hG p).choose_spec.2 G ⟨h01, h12, h20, hsum, hQ⟩

/-- The ordered Kramers eigenvalues `λ_j(p) = ζ₀ e^{i F_j(p)}` for `U ∈ G`. -/
noncomputable def lam_alcove {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U) (p : Param4) (k : Fin 3) : ℂ :=
  zeta0 U * Complex.exp (Complex.I * (F_alcove hU hG p k : ℂ))

theorem F_alcove_periodic {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U) (p : Param4) (n : Fin 4 → ℤ) :
    F_alcove hU hG (fun k => p k + 2 * Real.pi * n k) = F_alcove hU hG p := by
  have hs := F_alcove_spec hU hG (fun k => p k + 2 * Real.pi * n k)
  apply F_alcove_unique hU hG p hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  intro k
  have hk := hs.2.2.2.2 k
  rwa [w_fn_periodic] at hk

/-- Each `F_alcove hU hG p` produces the exact set of 3 distinct eigenvalues of `T_param U p`,
and gives a `K_{φ(p)}`-paired unitary diagonalization ordered by `lam_alcove`. -/
theorem exists_kramers_diag_alcove {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U) (p : Param4) :
    ∃ (u : Fin 3 → (Fin 6 → ℂ)) (Q : Matrix (Fin 6) (Fin 6) ℂ),
      Q ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      (∀ k i, Q i (blockIdx k 0) = u k i) ∧
      (∀ k i, Q i (blockIdx k 1) = K_op (phiVec p) (u k) i) ∧
      (∀ k, dotProduct (star (u k)) (u k) = 1) ∧
      (∀ k, T_param U p *ᵥ u k = lam_alcove hU hG p k • u k) ∧
      (∀ k, T_param U p *ᵥ K_op (phiVec p) (u k) = lam_alcove hU hG p k • K_op (phiVec p) (u k)) ∧
      T_param U p = Q * blockDiagMat (fun k => lam_alcove hU hG p k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q := by
  obtain ⟨lam, u0, Q0, hQ0, hQ0_0, hQ0_1, hlam_norm, hu0_e, hKu0_e, hT0⟩ :=
    exists_kramers_orthonormal_eigenvectors (T_param_mem_unitaryGroup hU p) (phiVec p)
      (T_op_mulVec_K_op U (phiVec p) (psiVec p))
  have hlam_inj : Function.Injective lam := hG p lam Q0 hQ0 hT0
  let μ : Fin 3 → ℂ := fun k => star (zeta0 U) * lam k
  have hμ_norm : ∀ k, ‖μ k‖ = 1 := fun k => by
    simp only [μ, norm_mul, norm_star, norm_zeta0, hlam_norm k, mul_one]
  have hμ_prod : μ 0 * μ 1 * μ 2 = 1 := by
    have hs3 : lam 0 * lam 1 * lam 2 = s3_fn U 0 :=
      (s3_fn_eq_prod hQ0 hT0).symm.trans (s3_fn_const hU p)
    calc
      μ 0 * μ 1 * μ 2 = (star (zeta0 U) ^ 3) * (lam 0 * lam 1 * lam 2) := by simp only [μ]; ring
      _ = (star (zeta0 U) ^ 3) * (zeta0 U ^ 3) := by rw [hs3, zeta0_pow_three hU]
      _ = (star (zeta0 U) * zeta0 U) ^ 3 := by ring
      _ = 1 := by rw [star_zeta0_mul_self, one_pow]
  have hw_eq : w_fn U p = μ 0 + μ 1 + μ 2 := by
    have htr := kramers_trace_pow hQ0 hT0 1
    simp only [pow_one, Fin.sum_univ_three] at htr
    rw [w_fn, htr]; simp only [μ]; ring
  have hFspec := F_alcove_spec hU hG p
  have hmatch : ∀ k : Fin 3, ∃ j : Fin 3, lam_alcove hU hG p k = lam j := fun k => by
    have hQ := hFspec.2.2.2.2 k
    rw [hw_eq] at hQ
    obtain ⟨j, hj⟩ := (Q_real_eq_zero_iff_mem hμ_norm hμ_prod _).mp hQ
    refine ⟨j, ?_⟩
    rw [lam_alcove, hj]
    simp only [μ]
    have hzz : zeta0 U * star (zeta0 U) = 1 := by
      rw [mul_comm]; exact star_zeta0_mul_self U
    calc
      zeta0 U * (star (zeta0 U) * lam j) = (zeta0 U * star (zeta0 U)) * lam j := by ring
      _ = lam j := by rw [hzz, one_mul]
  choose σ hσ using hmatch
  have hlam_alcove_inj : Function.Injective (lam_alcove hU hG p) := by
    intro a b hab
    have hne : zeta0 U ≠ 0 := by
      intro h0; have := norm_zeta0 U; rw [h0, norm_zero] at this; norm_num at this
    have hexp : Complex.exp (Complex.I * (F_alcove hU hG p a : ℂ)) =
        Complex.exp (Complex.I * (F_alcove hU hG p b : ℂ)) := mul_left_cancel₀ hne hab
    obtain ⟨m, hm⟩ := exp_I_eq_iff_exists_int.mp hexp
    have hpi := Real.pi_pos
    have h01 := hFspec.1; have h12 := hFspec.2.1; have h20 := hFspec.2.2.1
    have hlt : |F_alcove hU hG p a - F_alcove hU hG p b| < 2 * Real.pi := by
      rw [abs_lt]
      rcases fin3_cases a with rfl | rfl | rfl <;>
        rcases fin3_cases b with rfl | rfl | rfl <;> constructor <;> linarith
    have hm0 : m = 0 := by
      have habs : |(m : ℝ)| < 1 := by
        have h1 : |2 * Real.pi * (m : ℝ)| < 2 * Real.pi := by
          have : F_alcove hU hG p a - F_alcove hU hG p b = 2 * Real.pi * m := by linarith
          rwa [← this]
        rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.pi)] at h1; nlinarith
      have h1 : (-1 : ℤ) < m := by exact_mod_cast (abs_lt.mp habs).1
      have h2 : m < (1 : ℤ) := by exact_mod_cast (abs_lt.mp habs).2
      omega
    subst hm0
    have hEq : F_alcove hU hG p a = F_alcove hU hG p b := by
      simp only [Int.cast_zero, mul_zero, add_zero] at hm; exact hm
    by_contra hne'
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;> first | exact hne' rfl | linarith
  have hσ_inj : Function.Injective σ := fun a b hab => by
    apply hlam_alcove_inj
    rw [hσ a, hσ b, hab]
  let σe : Equiv.Perm (Fin 3) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  -- Permute the 2×2 blocks of Q0 by σe
  let P : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i j =>
    if i.1 / 2 = (σe ⟨j.1 / 2, by omega⟩).1 ∧ i.1 % 2 = j.1 % 2 then 1 else 0
  have hP_apply : ∀ (a b : Fin 3) (r s : Fin 2),
      P (blockIdx a r) (blockIdx b s) = if a = σ b ∧ r = s then 1 else 0 := by
    intro a b r s
    have h1 : (blockIdx a r).1 / 2 = a.1 := by simp [blockIdx]; omega
    have h2 : (blockIdx b s).1 / 2 = b.1 := by simp [blockIdx]; omega
    have h3 : (blockIdx a r).1 % 2 = r.1 := by simp [blockIdx]; omega
    have h4 : (blockIdx b s).1 % 2 = s.1 := by simp [blockIdx]; omega
    simp only [P, Matrix.of_apply, h1, h2, h3, h4, Fin.eta]
    have heq1 : (a.1 = (σe b).1) ↔ (a = σ b) := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; exact congrArg Fin.val h
    have heq2 : (r.1 = s.1) ↔ (r = s) := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; exact congrArg Fin.val h
    simp only [heq1, heq2]
  have hP_mem : P ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    change (star P * P) (blockIdx a r) (blockIdx b s) =
      (1 : Matrix (Fin 6) (Fin 6) ℂ) (blockIdx a r) (blockIdx b s)
    rw [Matrix.mul_apply, sum_fin6_blockIdx, Finset.sum_eq_single (σ a)]
    · rw [Finset.sum_eq_single r]
      · simp [Matrix.star_apply, hP_apply, Matrix.one_apply, blockIdx_eq_iff', hσ_inj.eq_iff]
      · intro t _ ht
        simp [Matrix.star_apply, hP_apply, ht]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · intro c _ hc
      apply Finset.sum_eq_zero
      intro t _
      simp [Matrix.star_apply, hP_apply, hc]
    · intro ha; exact absurd (Finset.mem_univ (σ a)) ha
  let Q := Q0 * P
  have hQ_mem : Q ∈ Matrix.unitaryGroup (Fin 6) ℂ := Submonoid.mul_mem _ hQ0 hP_mem
  have hQ_col : ∀ k r i, Q i (blockIdx k r) = Q0 i (blockIdx (σ k) r) := by
    intro k r i
    dsimp only [Q]
    rw [Matrix.mul_apply, sum_fin6_blockIdx, Finset.sum_eq_single (σ k)]
    · rw [Finset.sum_eq_single r]
      · simp [hP_apply]
      · intro t _ ht; simp [hP_apply, ht]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · intro c _ hc
      apply Finset.sum_eq_zero
      intro t _
      simp [hP_apply, hc]
    · intro hk; exact absurd (Finset.mem_univ (σ k)) hk
  have hconj_diag : P * blockDiagMat (fun k => lam_alcove hU hG p k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star P =
      blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    change (P * blockDiagMat (fun k => lam_alcove hU hG p k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        star P) (blockIdx a r) (blockIdx b s) =
      blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (blockIdx a r) (blockIdx b s)
    let k0 := σe.symm a
    have hk0 : σ k0 = a := σe.apply_symm_apply a
    rw [Matrix.mul_apply, sum_fin6_blockIdx, Finset.sum_eq_single k0]
    · rw [Finset.sum_eq_single r]
      · have hL : (P * blockDiagMat (fun k => lam_alcove hU hG p k •
            (1 : Matrix (Fin 2) (Fin 2) ℂ))) (blockIdx a r) (blockIdx k0 r) =
            lam a := by
          rw [Matrix.mul_apply, sum_fin6_blockIdx, Finset.sum_eq_single k0]
          · rw [Finset.sum_eq_single r]
            · simp [hP_apply, hk0, hσ k0]
            · intro t _ ht; simp [hP_apply, Ne.symm ht]
            · intro hr; exact absurd (Finset.mem_univ r) hr
          · intro c _ hc
            apply Finset.sum_eq_zero
            intro t _
            have hne : a ≠ σ c := by
              intro heq; apply hc; exact hσ_inj (heq.symm.trans hk0.symm)
            simp [hP_apply, hne]
          · intro hk; exact absurd (Finset.mem_univ k0) hk
        rw [hL]
        simp only [Matrix.star_apply, hP_apply, hk0, blockDiagMat_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        by_cases hab : a = b
        · subst hab
          by_cases hrs : r = s <;> simp [hrs, eq_comm]
        · have hne : b ≠ a := Ne.symm hab
          simp [hab, hne]
      · intro t _ ht
        have hL0 : (P * blockDiagMat (fun k => lam_alcove hU hG p k •
            (1 : Matrix (Fin 2) (Fin 2) ℂ))) (blockIdx a r) (blockIdx k0 t) = 0 := by
          rw [Matrix.mul_apply, sum_fin6_blockIdx]
          apply Finset.sum_eq_zero; intro c _
          apply Finset.sum_eq_zero; intro q _
          by_cases hc : c = k0
          · subst hc
            by_cases hqr : q = r
            · subst hqr; simp [Ne.symm ht]
            · simp [hP_apply, Ne.symm hqr]
          · simp [hc]
        rw [hL0, zero_mul]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · intro c _ hc
      apply Finset.sum_eq_zero
      intro t _
      have hL0 : (P * blockDiagMat (fun k => lam_alcove hU hG p k •
          (1 : Matrix (Fin 2) (Fin 2) ℂ))) (blockIdx a r) (blockIdx c t) = 0 := by
        rw [Matrix.mul_apply, sum_fin6_blockIdx]
        apply Finset.sum_eq_zero; intro d _
        apply Finset.sum_eq_zero; intro q _
        by_cases hd : d = c
        · subst hd
          have hne : a ≠ σ d := fun heq => hc (hσ_inj (heq.symm.trans hk0.symm))
          simp [hP_apply, hne]
        · simp [hd]
      rw [hL0, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k0) hk
  refine ⟨fun k => u0 (σ k), Q, hQ_mem, fun k i => ?_, fun k i => ?_, fun k => ?_,
    fun k => ?_, fun k => ?_, ?_⟩
  · rw [hQ_col, hQ0_0]
  · rw [hQ_col, hQ0_1]
  · have hQ1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hQ_mem)
      (blockIdx k 0)) (blockIdx k 0)
    simp only [Matrix.mul_apply, Matrix.star_apply, hQ_col, hQ0_0, Matrix.one_apply,
      ↓reduceIte] at hQ1
    exact hQ1
  · rw [hσ k]; exact hu0_e (σ k)
  · rw [hσ k]; exact hKu0_e (σ k)
  · calc
      T_param U p = Q0 * blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q0 := hT0
      _ = Q0 * (P * blockDiagMat (fun k => lam_alcove hU hG p k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            star P) * star Q0 := by rw [hconj_diag]
      _ = Q * blockDiagMat (fun k => lam_alcove hU hG p k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            star Q := by simp [Q, star_mul, Matrix.mul_assoc]

/-! ### Global continuity of `F_alcove` via compactness + uniqueness -/

theorem continuous_Q_real : Continuous (fun x : ℂ × ℝ => Q_real x.1 x.2) := by
  unfold Q_real
  have h1 : Continuous (fun x : ℂ × ℝ => Real.sin (3 * x.2 / 2)) :=
    Real.continuous_sin.comp ((continuous_const.mul continuous_snd).div_const 2)
  have h2 : Continuous (fun x : ℂ × ℝ =>
      (x.1 * Complex.exp (Complex.I * ((x.2 / 2 : ℝ) : ℂ))).im) :=
    Complex.continuous_im.comp (continuous_fst.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.div_const 2)))))
  exact h1.sub h2

theorem continuous_F_alcove {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U) :
    Continuous (F_alcove hU hG) := by
  let K : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-2 * Real.pi) (2 * Real.pi)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ p : Param4, F_alcove hU hG p ∈ K := fun p k _ => by
    obtain ⟨h01, h12, h20, hsum, _⟩ := F_alcove_spec hU hG p
    have hpi := Real.pi_pos
    rcases fin3_cases k with rfl | rfl | rfl <;> constructor <;> linarith
  rw [continuous_iff_continuousAt]
  intro p₀
  -- Show any cluster point along `map (F_alcove hU hG) (𝓝 p₀)` equals `F_alcove hU hG p₀`
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall hmem) ?_
  intro y _ hy
  -- Extract `y` as limit of a filter `l ≤ 𝓝 p₀` with `NeBot l` and `Tendsto (F_alcove) l (𝓝 y)`
  rw [mapClusterPt_iff_ultrafilter] at hy
  obtain ⟨u, hu_le, hu_y⟩ := hy
  have hw_lim : Tendsto (w_fn U) u (𝓝 (w_fn U p₀)) :=
    (continuous_w_fn U).continuousAt.tendsto.mono_left hu_le
  have hy_k : ∀ k : Fin 3, Tendsto (fun p => F_alcove hU hG p k) u (𝓝 (y k)) := fun k =>
    (continuous_apply k).continuousAt.tendsto.comp hu_y
  have hy01 : y 0 ≤ y 1 :=
    le_of_tendsto_of_tendsto (hy_k 0) (hy_k 1) (Eventually.of_forall fun p => le_of_lt (F_alcove_spec hU hG p).1)
  have hy12 : y 1 ≤ y 2 :=
    le_of_tendsto_of_tendsto (hy_k 1) (hy_k 2) (Eventually.of_forall fun p => le_of_lt (F_alcove_spec hU hG p).2.1)
  have hy20 : y 2 ≤ y 0 + 2 * Real.pi :=
    le_of_tendsto_of_tendsto (hy_k 2) ((hy_k 0).add tendsto_const_nhds)
      (Eventually.of_forall fun p => le_of_lt (F_alcove_spec hU hG p).2.2.1)
  have hysum : y 0 + y 1 + y 2 = 0 := by
    have ht : Tendsto (fun p => F_alcove hU hG p 0 + F_alcove hU hG p 1 + F_alcove hU hG p 2) u
        (𝓝 (y 0 + y 1 + y 2)) := ((hy_k 0).add (hy_k 1)).add (hy_k 2)
    have ht0 : Tendsto (fun p => F_alcove hU hG p 0 + F_alcove hU hG p 1 + F_alcove hU hG p 2) u
        (𝓝 0) := by
      have : (fun p => F_alcove hU hG p 0 + F_alcove hU hG p 1 + F_alcove hU hG p 2) = fun _ => 0 :=
        funext fun p => (F_alcove_spec hU hG p).2.2.2.1
      rw [this]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht ht0
  have hyQ : ∀ k : Fin 3, Q_real (w_fn U p₀) (y k) = 0 := fun k => by
    have ht : Tendsto (fun p => Q_real (w_fn U p) (F_alcove hU hG p k)) u
        (𝓝 (Q_real (w_fn U p₀) (y k))) := by
      unfold Q_real
      have h1 : Tendsto (fun p => Real.sin (3 * F_alcove hU hG p k / 2)) u
          (𝓝 (Real.sin (3 * y k / 2))) :=
        Real.continuous_sin.continuousAt.tendsto.comp
          ((tendsto_const_nhds.mul (hy_k k)).div_const 2)
      have h2 : Tendsto (fun p => (w_fn U p *
          Complex.exp (Complex.I * ((F_alcove hU hG p k / 2 : ℝ) : ℂ))).im) u
          (𝓝 ((w_fn U p₀ * Complex.exp (Complex.I * ((y k / 2 : ℝ) : ℂ))).im)) :=
        Complex.continuous_im.continuousAt.tendsto.comp
          (hw_lim.mul (Complex.continuous_exp.continuousAt.tendsto.comp
            (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
              ((hy_k k).div_const 2)))))
      exact h1.sub h2
    have ht0 : Tendsto (fun p => Q_real (w_fn U p) (F_alcove hU hG p k)) u (𝓝 0) := by
      have : (fun p => Q_real (w_fn U p) (F_alcove hU hG p k)) = fun _ => 0 :=
        funext fun p => (F_alcove_spec hU hG p).2.2.2.2 k
      rw [this]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht ht0
  -- Show `e^{i y 0} + e^{i y 1} + e^{i y 2} = w_fn U p₀` to rule out boundary collisions
  have hy_sum_exp : Complex.exp (Complex.I * (y 0 : ℂ)) + Complex.exp (Complex.I * (y 1 : ℂ)) +
      Complex.exp (Complex.I * (y 2 : ℂ)) = w_fn U p₀ := by
    have hF_sum_exp : ∀ p : Param4,
        Complex.exp (Complex.I * (F_alcove hU hG p 0 : ℂ)) +
        Complex.exp (Complex.I * (F_alcove hU hG p 1 : ℂ)) +
        Complex.exp (Complex.I * (F_alcove hU hG p 2 : ℂ)) = w_fn U p := fun p => by
      obtain ⟨_, Q, hQ, _, _, _, _, _, hT⟩ := exists_kramers_diag_alcove hU hG p
      have htr := kramers_trace_pow hQ hT 1
      simp only [pow_one, Fin.sum_univ_three, lam_alcove] at htr
      rw [w_fn, htr]
      have hzz : star (zeta0 U) * zeta0 U = 1 := star_zeta0_mul_self U
      linear_combination -(Complex.exp (Complex.I * (F_alcove hU hG p 0 : ℂ)) +
        Complex.exp (Complex.I * (F_alcove hU hG p 1 : ℂ)) +
        Complex.exp (Complex.I * (F_alcove hU hG p 2 : ℂ))) * hzz
    have hexp_lim : ∀ k : Fin 3,
        Tendsto (fun p => Complex.exp (Complex.I * (F_alcove hU hG p k : ℂ))) u
          (𝓝 (Complex.exp (Complex.I * (y k : ℂ)))) := fun k =>
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt.tendsto.comp
        (hy_k k)
    have hL := ((hexp_lim 0).add (hexp_lim 1)).add (hexp_lim 2)
    have hR : Tendsto (fun p =>
        Complex.exp (Complex.I * (F_alcove hU hG p 0 : ℂ)) +
        Complex.exp (Complex.I * (F_alcove hU hG p 1 : ℂ)) +
        Complex.exp (Complex.I * (F_alcove hU hG p 2 : ℂ))) u (𝓝 (w_fn U p₀)) := by
      simpa [hF_sum_exp] using hw_lim
    exact tendsto_nhds_unique hL hR
  -- Deduce `e^{i y 0}, e^{i y 1}, e^{i y 2}` are pairwise distinct (hence strict inequalities)
  have hy_distinct : Function.Injective (fun k : Fin 3 => Complex.exp (Complex.I * (y k : ℂ))) := by
    let ν : Fin 3 → ℂ := fun k => Complex.exp (Complex.I * (y k : ℂ))
    have hν_norm : ∀ k, ‖ν k‖ = 1 := fun k => by
      dsimp only [ν]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have hν_prod : ν 0 * ν 1 * ν 2 = 1 := by
      simp only [ν, ← Complex.exp_add]
      have : Complex.I * (y 0 : ℂ) + Complex.I * (y 1 : ℂ) + Complex.I * (y 2 : ℂ) = 0 := by
        have := congrArg (fun r : ℝ => Complex.I * (r : ℂ)) hysum
        push_cast at this; linear_combination this
      rw [this, Complex.exp_zero]
    -- Every `μ_j(p₀)` is a root of `(z - ν 0)(z - ν 1)(z - ν 2) = 0`
    obtain ⟨lam, _, Q, hQ, _, _, hlam_norm, _, _, hT⟩ :=
      exists_kramers_orthonormal_eigenvectors (T_param_mem_unitaryGroup hU p₀) (phiVec p₀)
        (T_op_mulVec_K_op U (phiVec p₀) (psiVec p₀))
    have hlam_inj := hG p₀ lam Q hQ hT
    let μ : Fin 3 → ℂ := fun k => star (zeta0 U) * lam k
    have hμ_inj : Function.Injective μ := fun a b hab => by
      apply hlam_inj
      have hne : star (zeta0 U) ≠ 0 := by
        intro h0; have := norm_zeta0 U; rw [← norm_star, h0, norm_zero] at this; norm_num at this
      exact mul_left_cancel₀ hne hab
    have hμ_norm : ∀ k, ‖μ k‖ = 1 := fun k => by
      simp only [μ, norm_mul, norm_star, norm_zeta0, hlam_norm k, mul_one]
    have hμ_prod : μ 0 * μ 1 * μ 2 = 1 := by
      have hs3 : lam 0 * lam 1 * lam 2 = s3_fn U 0 :=
        (s3_fn_eq_prod hQ hT).symm.trans (s3_fn_const hU p₀)
      calc
        μ 0 * μ 1 * μ 2 = (star (zeta0 U) ^ 3) * (lam 0 * lam 1 * lam 2) := by simp only [μ]; ring
        _ = (star (zeta0 U) ^ 3) * (zeta0 U ^ 3) := by rw [hs3, zeta0_pow_three hU]
        _ = (star (zeta0 U) * zeta0 U) ^ 3 := by ring
        _ = 1 := by rw [star_zeta0_mul_self, one_pow]
    have hμ_sum : μ 0 + μ 1 + μ 2 = ν 0 + ν 1 + ν 2 := by
      have htr := kramers_trace_pow hQ hT 1
      simp only [pow_one, Fin.sum_univ_three] at htr
      have hw1 : w_fn U p₀ = μ 0 + μ 1 + μ 2 := by rw [w_fn, htr]; simp only [μ]; ring
      exact hw1.symm.trans hy_sum_exp.symm
    have hcov : ∀ j : Fin 3, ∃ k : Fin 3, μ j = ν k := fun j => by
      have hcub : (μ j - ν 0) * (μ j - ν 1) * (μ j - ν 2) =
          (μ j - μ 0) * (μ j - μ 1) * (μ j - μ 2) := by
        rw [← cubic_factor_of_unit_prod hν_norm hν_prod (μ j), ← hμ_sum,
          cubic_factor_of_unit_prod hμ_norm hμ_prod (μ j)]
      have hz : (μ j - μ 0) * (μ j - μ 1) * (μ j - μ 2) = 0 := by
        rcases fin3_cases j with rfl | rfl | rfl <;> simp
      rw [hz] at hcub
      rcases mul_eq_zero.mp hcub with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0 | h1
        · exact ⟨0, sub_eq_zero.mp h0⟩
        · exact ⟨1, sub_eq_zero.mp h1⟩
      · exact ⟨2, sub_eq_zero.mp h2⟩
    choose σ hσ using hcov
    have hσ_inj : Function.Injective σ := fun i j hij => hμ_inj (by rw [hσ i, hσ j, hij])
    have hσ_surj : Function.Surjective σ := (Finite.injective_iff_bijective.mp hσ_inj).2
    intro a b hab
    obtain ⟨i, rfl⟩ := hσ_surj a
    obtain ⟨j, rfl⟩ := hσ_surj b
    exact congrArg σ (hμ_inj (by rw [hσ i, hσ j]; exact hab))
  have hlt01 : y 0 < y 1 := lt_of_le_of_ne hy01 fun h => by
    have := hy_distinct (show Complex.exp (Complex.I * (y 0 : ℂ)) =
      Complex.exp (Complex.I * (y 1 : ℂ)) by rw [h])
    exact absurd this (by decide)
  have hlt12 : y 1 < y 2 := lt_of_le_of_ne hy12 fun h => by
    have := hy_distinct (show Complex.exp (Complex.I * (y 1 : ℂ)) =
      Complex.exp (Complex.I * (y 2 : ℂ)) by rw [h])
    exact absurd this (by decide)
  have hlt20 : y 2 < y 0 + 2 * Real.pi := lt_of_le_of_ne hy20 fun h => by
    have hexp : Complex.exp (Complex.I * (y 2 : ℂ)) = Complex.exp (Complex.I * (y 0 : ℂ)) :=
      exp_I_eq_iff_exists_int.mpr ⟨1, by push_cast; linarith⟩
    exact absurd (hy_distinct hexp) (by decide)
  exact F_alcove_unique hU hG p₀ hlt01 hlt12 hlt20 hysum hyQ

/-! ### Directional `HasDerivAt` of `F_alcove` along any line (zero IFT!) -/

/-- Along any line `s ↦ p₀ + s • v`, `g(s) = F_alcove(p₀ + s • v) k` is differentiable at `0`
directly from `Q_real (w(p₀ + s • v)) (g s) = 0`, continuity of `g`, and `∂_t Q ≠ 0`! -/
theorem hasDerivAt_F_alcove_line {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (hG : IsNonDegen U)
    (p₀ v : Param4) (k : Fin 3) {w' : ℂ}
    (hw' : HasDerivAt (fun s : ℝ => w_fn U (p₀ + s • v)) w' 0) :
    HasDerivAt (fun s : ℝ => F_alcove hU hG (p₀ + s • v) k)
      ((w' * Complex.exp (Complex.I * ((F_alcove hU hG p₀ k / 2 : ℝ) : ℂ))).im /
        Q_real_dt (w_fn U p₀) (F_alcove hU hG p₀ k)) 0 := by
  let g : ℝ → ℝ := fun s => F_alcove hU hG (p₀ + s • v) k
  let w : ℝ → ℂ := fun s => w_fn U (p₀ + s • v)
  let t₀ : ℝ := F_alcove hU hG p₀ k
  let d₀ : ℝ := Q_real_dt (w_fn U p₀) t₀
  have hg0 : g 0 = t₀ := by simp [g, t₀]
  have hw0 : w 0 = w_fn U p₀ := by simp [w]
  have hd0_ne : d₀ ≠ 0 := by
    obtain ⟨lam, _, Q, hQ, _, _, hlam_norm, _, _, hT⟩ :=
      exists_kramers_orthonormal_eigenvectors (T_param_mem_unitaryGroup hU p₀) (phiVec p₀)
        (T_op_mulVec_K_op U (phiVec p₀) (psiVec p₀))
    have hlam_inj := hG p₀ lam Q hQ hT
    let μ : Fin 3 → ℂ := fun j => star (zeta0 U) * lam j
    have hμ_norm : ∀ j, ‖μ j‖ = 1 := fun j => by
      simp only [μ, norm_mul, norm_star, norm_zeta0, hlam_norm j, mul_one]
    have hμ_prod : μ 0 * μ 1 * μ 2 = 1 := by
      have hs3 : lam 0 * lam 1 * lam 2 = s3_fn U 0 :=
        (s3_fn_eq_prod hQ hT).symm.trans (s3_fn_const hU p₀)
      calc
        μ 0 * μ 1 * μ 2 = (star (zeta0 U) ^ 3) * (lam 0 * lam 1 * lam 2) := by simp only [μ]; ring
        _ = (star (zeta0 U) ^ 3) * (zeta0 U ^ 3) := by rw [hs3, zeta0_pow_three hU]
        _ = (star (zeta0 U) * zeta0 U) ^ 3 := by ring
        _ = 1 := by rw [star_zeta0_mul_self, one_pow]
    have hμ_inj : Function.Injective μ := fun a b hab => by
      apply hlam_inj
      have hne : star (zeta0 U) ≠ 0 := by
        intro h0; have := norm_zeta0 U; rw [← norm_star, h0, norm_zero] at this; norm_num at this
      exact mul_left_cancel₀ hne hab
    have hw_eq : w_fn U p₀ = μ 0 + μ 1 + μ 2 := by
      have htr := kramers_trace_pow hQ hT 1
      simp only [pow_one, Fin.sum_univ_three] at htr
      rw [w_fn, htr]; simp only [μ]; ring
    have hQ0 := (F_alcove_spec hU hG p₀).2.2.2.2 k
    rw [hw_eq] at hQ0
    obtain ⟨j, hj⟩ := (Q_real_eq_zero_iff_mem hμ_norm hμ_prod t₀).mp hQ0
    change Q_real_dt (w_fn U p₀) t₀ ≠ 0
    rw [hw_eq]
    exact Q_real_dt_ne_zero_of_distinct hμ_norm hμ_prod hμ_inj hj
  have hg_cont : ContinuousAt g 0 := by
    have hline : Continuous (fun s : ℝ => p₀ + s • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact ((continuous_apply k).comp ((continuous_F_alcove hU hG).comp hline)).continuousAt
  let q : ℝ → ℝ := fun t =>
    if t = t₀ then d₀ else (Q_real (w_fn U p₀) t - Q_real (w_fn U p₀) t₀) / (t - t₀)
  have hq_tendsto : Tendsto q (𝓝 t₀) (𝓝 d₀) := by
    have hev := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_Q_real (w_fn U p₀) t₀)
    rw [Metric.tendsto_nhdsWithin_nhds] at hev
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hev ε hε
    refine ⟨δ, hδ, fun t ht => ?_⟩
    by_cases hteq : t = t₀
    · simp [q, hteq, hε]
    · have h1 := hball hteq ht
      simpa [q, hteq, slope_def_field] using h1
  have hq_mul : ∀ t : ℝ, q t * (t - t₀) = Q_real (w_fn U p₀) t - Q_real (w_fn U p₀) t₀ := fun t => by
    by_cases hteq : t = t₀
    · simp [hteq]
    · simp only [q, hteq, ↓reduceIte]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr hteq)
  have hq_g : Tendsto (fun s => q (g s)) (𝓝[≠] 0) (𝓝 d₀) :=
    (hq_tendsto.comp (by simpa [hg0] using hg_cont.tendsto)).mono_left nhdsWithin_le_nhds
  -- Numerator: `(Q_real (w 0) (g s) - Q_real (w 0) t₀) / s = Im(((w s - w 0) / s) * e^{i (g s) / 2})`
  have hnum_eq : ∀ s : ℝ, s ≠ 0 →
      (Q_real (w_fn U p₀) (g s) - Q_real (w_fn U p₀) t₀) / s =
        (((s⁻¹ : ℝ) • (w s - w 0)) * Complex.exp (Complex.I * ((g s / 2 : ℝ) : ℂ))).im := by
    intro s hs
    have hQs : Q_real (w s) (g s) = 0 := (F_alcove_spec hU hG (p₀ + s • v)).2.2.2.2 k
    have hQ0 : Q_real (w_fn U p₀) t₀ = 0 := (F_alcove_spec hU hG p₀).2.2.2.2 k
    have hdiff : Q_real (w_fn U p₀) (g s) - Q_real (w_fn U p₀) t₀ =
        ((w s - w 0) * Complex.exp (Complex.I * ((g s / 2 : ℝ) : ℂ))).im := by
      have h1 : Q_real (w_fn U p₀) (g s) - Q_real (w s) (g s) =
          ((w s - w 0) * Complex.exp (Complex.I * ((g s / 2 : ℝ) : ℂ))).im := by
        simp only [Q_real, hw0, sub_mul, Complex.sub_im]
        ring
      linarith
    rw [hdiff, Complex.real_smul, mul_assoc]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  have hnum_tendsto : Tendsto (fun s => (Q_real (w_fn U p₀) (g s) - Q_real (w_fn U p₀) t₀) / s)
      (𝓝[≠] 0) (𝓝 (w' * Complex.exp (Complex.I * ((t₀ / 2 : ℝ) : ℂ))).im) := by
    have hslope_w : Tendsto (fun s : ℝ => (s⁻¹ : ℝ) • (w s - w 0)) (𝓝[≠] 0) (𝓝 w') := by
      have h := hasDerivAt_iff_tendsto_slope.mp hw'
      exact h.congr fun s => by simp [slope_def_module, w]
    have hexp_g : Tendsto (fun s : ℝ => Complex.exp (Complex.I * ((g s / 2 : ℝ) : ℂ)))
        (𝓝[≠] 0) (𝓝 (Complex.exp (Complex.I * ((t₀ / 2 : ℝ) : ℂ)))) := by
      have hc : Continuous (fun t : ℝ => Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const 2)))
      exact (hc.continuousAt.tendsto.comp (by simpa [hg0] using hg_cont.tendsto)).mono_left
        nhdsWithin_le_nhds
    have hprod := Complex.continuous_im.continuousAt.tendsto.comp (hslope_w.mul hexp_g)
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hnum_eq s hs).symm
  rw [hasDerivAt_iff_tendsto_slope]
  have hdiv : Tendsto (fun s => ((Q_real (w_fn U p₀) (g s) - Q_real (w_fn U p₀) t₀) / s) / q (g s))
      (𝓝[≠] 0) (𝓝 ((w' * Complex.exp (Complex.I * ((t₀ / 2 : ℝ) : ℂ))).im / d₀)) :=
    hnum_tendsto.div hq_g hd0_ne
  refine hdiv.congr' ?_
  have hq_ne : ∀ᶠ s in 𝓝[≠] 0, q (g s) ≠ 0 :=
    hq_g.eventually (isOpen_ne.mem_nhds hd0_ne)
  filter_upwards [self_mem_nhdsWithin, hq_ne] with s hs hqs
  simp only [slope_def_field, sub_zero]
  rw [← hq_mul (g s)]
  have hg_zero : F_alcove hU hG (p₀ + (0 : ℝ) • v) k = t₀ := by simp [t₀]
  rw [hg_zero]
  change (q (g s) * (g s - t₀)) / s / q (g s) = (g s - t₀) / s
  field_simp [hs, hqs]

end DxzUnitaryDecomp63
