module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Elementary Contraction Lemma (`Claim 4`)

Proves that if a multivariate polynomial `h(w, y, ξ) = A(ξ) + B(ξ) w + C(ξ) y + D(ξ) w y`
over `ℂ` is nonvanishing on the open upper half-plane `ℍ_+^{m+2}`, then `B + C` is either
identically zero or nonvanishing on `ℍ_+^m`. Uses only elementary complex arithmetic,
polynomial continuity at `0`, and the quadratic formula — no Hurwitz or Grace–Walsh–Szegő theorem.
-/

@[expose] public section

open MvPolynomial

namespace Lyons1406DppMixture

/-- Every complex number has a square root in `ℂ` (elementary real-parts construction). -/
lemma complex_exists_sq (u : ℂ) : ∃ ζ : ℂ, ζ ^ 2 = u := by
  let r : ℝ := Real.sqrt (u.re ^ 2 + u.im ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = u.re ^ 2 + u.im ^ 2 := Real.sq_sqrt (by positivity)
  have hre_le : u.re ≤ r := by
    have : u.re ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg u.im]
    nlinarith [abs_le.mp (sq_le_sq.mp this)]
  have hneg_re_le : -u.re ≤ r := by
    have : (-u.re) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg u.im]
    nlinarith [abs_le.mp (sq_le_sq.mp this)]
  let x : ℝ := Real.sqrt ((r + u.re) / 2)
  let s : ℝ := if 0 ≤ u.im then 1 else -1
  let y : ℝ := s * Real.sqrt ((r - u.re) / 2)
  have hx_sq : x ^ 2 = (r + u.re) / 2 := Real.sq_sqrt (by linarith)
  have hs_sq : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
  have hy_sq : y ^ 2 = (r - u.re) / 2 := by
    calc y ^ 2 = s ^ 2 * (Real.sqrt ((r - u.re) / 2)) ^ 2 := by ring
      _ = 1 * ((r - u.re) / 2) := by rw [hs_sq, Real.sq_sqrt (by linarith)]
      _ = (r - u.re) / 2 := one_mul _
  refine ⟨⟨x, y⟩, Complex.ext ?_ ?_⟩
  · simp only [sq, Complex.mul_re]
    nlinarith
  · simp only [sq, Complex.mul_im]
    have hprod_sq : (2 * (x * y)) ^ 2 = u.im ^ 2 := by
      have : (2 * (x * y)) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
      rw [this, hx_sq, hy_sq]
      nlinarith
    have hxy_abs : |2 * (x * y)| = |u.im| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hprod_sq]
    have hnn_prod : 0 ≤ x * Real.sqrt ((r - u.re) / 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    by_cases him : 0 ≤ u.im
    · have hy_nn : 0 ≤ 2 * (x * y) := by
        have hs1 : s = 1 := by simp [s, him]
        have h2 : 2 * (x * y) = 2 * (x * Real.sqrt ((r - u.re) / 2)) := by simp [y, hs1]
        linarith
      rw [abs_of_nonneg hy_nn, abs_of_nonneg him] at hxy_abs
      linarith
    · push Not at him
      have hy_np : 2 * (x * y) ≤ 0 := by
        have hs1 : s = -1 := by simp [s, not_le.mpr him]
        have h2 : 2 * (x * y) = -(2 * (x * Real.sqrt ((r - u.re) / 2))) := by
          simp only [y, hs1]; ring
        linarith
      rw [abs_of_nonpos hy_np, abs_of_neg him] at hxy_abs
      linarith

/-- A nonzero multivariate polynomial over `ℂ` does not vanish identically on `ℍ_+^n` (`Fin n`). -/
private lemma mvPoly_exists_uhp_ne_zero_fin :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ), P ≠ 0 →
      ∃ ξ : Fin n → ℂ, (∀ j, 0 < (ξ j).im) ∧ eval ξ P ≠ 0
  | 0, P, hP => by
      refine ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩
      intro h0
      apply hP
      have hC : P = C (eval Fin.elim0 P) := by
        clear hP h0
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq =>
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) hp hq
        | mul_X _ i _ => exact Fin.elim0 i
      rw [hC, h0, map_zero]
  | n + 1, P, hP => by
      let Q : Polynomial (MvPolynomial (Fin n) ℂ) := finSuccEquiv ℂ n P
      have hQ : Q ≠ 0 := by
        intro h0
        exact hP ((finSuccEquiv ℂ n).injective (by simpa [Q] using h0))
      have hk : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
      let k : ℕ := Q.natDegree
      rcases mvPoly_exists_uhp_ne_zero_fin n (Q.coeff k) hk with ⟨ξ', hξ'im, hξ'ne⟩
      let q : Polynomial ℂ := Polynomial.map (eval ξ') Q
      have hq : q ≠ 0 := by
        intro h0
        have hc : q.coeff k = 0 := by simp [h0]
        rw [MvPolynomial.coeff_eval_eq_eval_coeff] at hc
        exact hξ'ne hc
      -- Choose an integer `t : ℕ` such that `(t + 1) * I` is not a root of `q`.
      let f : ℕ → ℂ := fun t => ((t + 1 : ℕ) : ℂ) * Complex.I
      have hf_inj : Function.Injective f := by
        intro a b hab
        have him := congrArg Complex.im hab
        simp [f] at him
        exact Nat.cast_injective him
      have hnot_all : ¬ ∀ t : ℕ, f t ∈ q.roots.toFinset := by
        intro hall
        have hinf : Set.Infinite (Set.range f) := Set.infinite_range_of_injective hf_inj
        have hsub : Set.range f ⊆ (q.roots.toFinset : Set ℂ) := by
          rintro _ ⟨t, rfl⟩
          exact hall t
        exact hinf (q.roots.toFinset.finite_toSet.subset hsub)
      push Not at hnot_all
      rcases hnot_all with ⟨t, ht⟩
      have hqeval : q.eval (f t) ≠ 0 := by
        intro h0
        exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0))
      refine ⟨Fin.cons (f t) ξ', ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_zero, f, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
            Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
          positivity
        · intro i
          simpa only [Fin.cons_succ] using hξ'im i
      · rw [MvPolynomial.eval_eq_eval_mv_eval']
        exact hqeval

/-- A nonzero multivariate polynomial over `ℂ` on any finite type does not vanish on `ℍ_+^σ`. -/
lemma mvPoly_exists_uhp_ne_zero {σ : Type*} [Fintype σ] {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    ∃ ξ : σ → ℂ, (∀ j, 0 < (ξ j).im) ∧ eval ξ P ≠ 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let P' : MvPolynomial (Fin (Fintype.card σ)) ℂ := rename e P
  have hP' : P' ≠ 0 := by
    intro h0
    apply hP
    have := congrArg (rename e.symm) h0
    simpa [P', rename_rename] using this
  rcases mvPoly_exists_uhp_ne_zero_fin (Fintype.card σ) P' hP' with ⟨ξ, hξim, hξne⟩
  refine ⟨ξ ∘ e, fun j => hξim (e j), ?_⟩
  simpa [P', eval_rename] using hξne

/-- Every nonzero univariate polynomial over `ℂ` factors as `X^k * q` with `q(0) ≠ 0`. -/
private lemma poly_factor_X_pow_aux :
    ∀ (N : ℕ) (p : Polynomial ℂ), p ≠ 0 → p.natDegree ≤ N →
      ∃ (k : ℕ) (q : Polynomial ℂ), p = Polynomial.X ^ k * q ∧ q.eval 0 ≠ 0
  | 0, p, hp, hdeg => by
      refine ⟨0, p, by simp, ?_⟩
      have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
      rw [hC, Polynomial.eval_C]
      intro h0
      exact hp (by rw [hC, h0, map_zero])
  | N + 1, p, hp, hdeg => by
      by_cases h0 : p.eval 0 = 0
      · have hdvd : Polynomial.X ∣ p := by
          have := Polynomial.dvd_iff_isRoot.mpr h0
          simpa using this
        rcases hdvd with ⟨r, hr⟩
        have hr0 : r ≠ 0 := by
          intro h; exact hp (by simp [hr, h])
        have hdeg_r : r.natDegree ≤ N := by
          have h1 : p.natDegree = r.natDegree + 1 := by
            rw [hr, Polynomial.natDegree_X_mul hr0]
          omega
        rcases poly_factor_X_pow_aux N r hr0 hdeg_r with ⟨k, q, hrq, hq0⟩
        refine ⟨k + 1, q, ?_, hq0⟩
        rw [hr, hrq, pow_succ', mul_assoc]
      · exact ⟨0, p, by simp, h0⟩

lemma poly_factor_X_pow {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∃ (k : ℕ) (q : Polynomial ℂ), p = Polynomial.X ^ k * q ∧ q.eval 0 ≠ 0 :=
  poly_factor_X_pow_aux p.natDegree p hp le_rfl

private lemma exists_unit_phase_pos_I {c : ℂ} {d : ℕ} (hd : 0 < d) :
    ∃ θ : ℝ, Complex.exp (-(↑θ * Complex.I)) ^ d * c = (‖c‖ : ℂ) * Complex.I := by
  let θ : ℝ := (Complex.arg c - Real.pi / 2) / (d : ℝ)
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  refine ⟨θ, ?_⟩
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
  rw [← Complex.exp_nat_mul]
  have h1 : Complex.exp ((d : ℂ) * -(↑θ * Complex.I)) * ((‖c‖ : ℂ) * Complex.exp (↑(Complex.arg c) * Complex.I)) =
      (‖c‖ : ℂ) * Complex.exp ((d : ℂ) * -(↑θ * Complex.I) + ↑(Complex.arg c) * Complex.I) := by
    rw [Complex.exp_add]; ring
  rw [h1]
  have hexp : (d : ℂ) * -(↑θ * Complex.I) + ↑(Complex.arg c) * Complex.I =
      ↑(Real.pi / 2) * Complex.I := by
    have hreal : -((d : ℝ) * θ) + Complex.arg c = Real.pi / 2 := by
      dsimp [θ]; field_simp [hdR]; ring
    have hcast : (↑(-((d : ℝ) * θ) + Complex.arg c) : ℂ) = ↑(Real.pi / 2) := by exact_mod_cast hreal
    push_cast at hcast ⊢
    linear_combination hcast * Complex.I
  rw [hexp, Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma exists_unit_phase_neg_I {c : ℂ} {d : ℕ} (hd : 0 < d) :
    ∃ θ : ℝ, Complex.exp (↑θ * Complex.I) ^ d * c = -((‖c‖ : ℂ) * Complex.I) := by
  let θ : ℝ := (-Real.pi / 2 - Complex.arg c) / (d : ℝ)
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  refine ⟨θ, ?_⟩
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
  rw [← Complex.exp_nat_mul]
  have h1 : Complex.exp ((d : ℂ) * (↑θ * Complex.I)) * ((‖c‖ : ℂ) * Complex.exp (↑(Complex.arg c) * Complex.I)) =
      (‖c‖ : ℂ) * Complex.exp ((d : ℂ) * (↑θ * Complex.I) + ↑(Complex.arg c) * Complex.I) := by
    rw [Complex.exp_add]; ring
  rw [h1]
  have hexp : (d : ℂ) * (↑θ * Complex.I) + ↑(Complex.arg c) * Complex.I =
      ↑(-(Real.pi / 2)) * Complex.I := by
    have hreal : (d : ℝ) * θ + Complex.arg c = -(Real.pi / 2) := by
      dsimp [θ]; field_simp [hdR]; ring
    have hcast : (↑((d : ℝ) * θ + Complex.arg c) : ℂ) = ↑(-(Real.pi / 2)) := by exact_mod_cast hreal
    push_cast at hcast ⊢
    linear_combination hcast * Complex.I
  rw [hexp, Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma exists_unit_phase_neg_I_inv {c : ℂ} {d : ℕ} (hd : 0 < d) :
    ∃ θ : ℝ, Complex.exp (-(↑θ * Complex.I)) ^ d * c = -((‖c‖ : ℂ) * Complex.I) := by
  let θ : ℝ := (Complex.arg c + Real.pi / 2) / (d : ℝ)
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  refine ⟨θ, ?_⟩
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
  rw [← Complex.exp_nat_mul]
  have h1 : Complex.exp ((d : ℂ) * -(↑θ * Complex.I)) * ((‖c‖ : ℂ) * Complex.exp (↑(Complex.arg c) * Complex.I)) =
      (‖c‖ : ℂ) * Complex.exp ((d : ℂ) * -(↑θ * Complex.I) + ↑(Complex.arg c) * Complex.I) := by
    rw [Complex.exp_add]; ring
  rw [h1]
  have hexp : (d : ℂ) * -(↑θ * Complex.I) + ↑(Complex.arg c) * Complex.I =
      ↑(-(Real.pi / 2)) * Complex.I := by
    have hreal : -((d : ℝ) * θ) + Complex.arg c = -(Real.pi / 2) := by
      dsimp [θ]; field_simp [hdR]; ring
    have hcast : (↑(-((d : ℝ) * θ) + Complex.arg c) : ℂ) = ↑(-(Real.pi / 2)) := by exact_mod_cast hreal
    push_cast at hcast ⊢
    linear_combination hcast * Complex.I
  rw [hexp, Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma exists_unit_phase_pos_one {c : ℂ} {d : ℕ} (hd : 0 < d) :
    ∃ θ : ℝ, Complex.exp (-(↑θ * Complex.I)) ^ d * c = (‖c‖ : ℂ) := by
  let θ : ℝ := Complex.arg c / (d : ℝ)
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  refine ⟨θ, ?_⟩
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
  rw [← Complex.exp_nat_mul]
  have h1 : Complex.exp ((d : ℂ) * -(↑θ * Complex.I)) * ((‖c‖ : ℂ) * Complex.exp (↑(Complex.arg c) * Complex.I)) =
      (‖c‖ : ℂ) * Complex.exp ((d : ℂ) * -(↑θ * Complex.I) + ↑(Complex.arg c) * Complex.I) := by
    rw [Complex.exp_add]; ring
  rw [h1]
  have hexp : (d : ℂ) * -(↑θ * Complex.I) + ↑(Complex.arg c) * Complex.I = 0 := by
    have hreal : -((d : ℝ) * θ) + Complex.arg c = 0 := by
      dsimp [θ]; field_simp [hdR]; ring
    have hcast : (↑(-((d : ℝ) * θ) + Complex.arg c) : ℂ) = 0 := by exact_mod_cast hreal
    push_cast at hcast
    linear_combination hcast * Complex.I
  rw [hexp, Complex.exp_zero, mul_one]

/-- Helper: evaluating an affine line slice `P(ξ₀ + t • (ξ₁ - ξ₀))` as a univariate polynomial. -/
private noncomputable def lineSlice {m : Type*} (ξ₀ ξ₁ : m → ℂ) (P : MvPolynomial m ℂ) :
    Polynomial ℂ :=
  MvPolynomial.aeval (fun j => Polynomial.C (ξ₀ j) + Polynomial.X * Polynomial.C (ξ₁ j - ξ₀ j)) P

private lemma lineSlice_eval {m : Type*} (ξ₀ ξ₁ : m → ℂ) (P : MvPolynomial m ℂ) (t : ℂ) :
    (lineSlice ξ₀ ξ₁ P).eval t = eval (fun j => ξ₀ j + t * (ξ₁ j - ξ₀ j)) P := by
  have h : (Polynomial.aeval t).comp
      (MvPolynomial.aeval (fun j => Polynomial.C (ξ₀ j) + Polynomial.X * Polynomial.C (ξ₁ j - ξ₀ j))) =
      MvPolynomial.aeval (fun j => ξ₀ j + t * (ξ₁ j - ξ₀ j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  have hP := AlgHom.congr_fun h P
  simpa [lineSlice, Polynomial.coe_aeval_eq_eval] using hP

/-- **Claim 4 (Elementary Contraction Lemma):**
If `h(w, y, ξ) = A(ξ) + B(ξ) w + C(ξ) y + D(ξ) w y` is nonvanishing on `ℍ_+^{m+2}`,
then `B + C` is either identically `0` or nonvanishing on `ℍ_+^m`. -/
theorem contraction_lemma {m : Type*} [Fintype m] (A B C D : MvPolynomial m ℂ)
    (hstable : ∀ (w y : ℂ) (ξ : m → ℂ), 0 < w.im → 0 < y.im → (∀ j, 0 < (ξ j).im) →
      eval ξ A + eval ξ B * w + eval ξ C * y + eval ξ D * (w * y) ≠ 0) :
    B + C = 0 ∨ ∀ ξ : m → ℂ, (∀ j, 0 < (ξ j).im) → eval ξ (B + C) ≠ 0 := by
  by_cases hE0 : B + C = 0
  · exact Or.inl hE0
  right
  intro ξ₀ hξ₀_im hE_ξ₀
  rcases mvPoly_exists_uhp_ne_zero hE0 with ⟨ξ₁, hξ₁_im, hE_ξ₁⟩
  -- Pick `δ > 0` so that `ξ(t) = ξ₀ + t (ξ₁ - ξ₀) ∈ ℍ_+^m` for all `‖t‖ < δ`.
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℂ, ‖t‖ < δ → ∀ j : m, 0 < (ξ₀ j + t * (ξ₁ j - ξ₀ j)).im := by
    by_cases hm : IsEmpty m
    · exact ⟨1, one_pos, fun _ _ j => hm.elim j⟩
    · rw [not_isEmpty_iff] at hm
      have hne : (Finset.univ : Finset m).Nonempty := Finset.univ_nonempty
      let η : ℝ := Finset.univ.inf' hne (fun j => (ξ₀ j).im)
      have hη_pos : 0 < η := (Finset.lt_inf'_iff hne).mpr (fun j _ => hξ₀_im j)
      let M : ℝ := Finset.univ.sup' hne (fun j => ‖ξ₁ j - ξ₀ j‖)
      have hM_nn : 0 ≤ M := by
        obtain ⟨j₀⟩ := hm
        exact le_trans (norm_nonneg _) (Finset.le_sup' (fun j => ‖ξ₁ j - ξ₀ j‖) (Finset.mem_univ j₀))
      refine ⟨η / (M + 1), by positivity, fun t ht j => ?_⟩
      have hη_le : η ≤ (ξ₀ j).im := Finset.inf'_le (fun j => (ξ₀ j).im) (Finset.mem_univ j)
      have hM_le : ‖ξ₁ j - ξ₀ j‖ ≤ M := Finset.le_sup' (fun j => ‖ξ₁ j - ξ₀ j‖) (Finset.mem_univ j)
      have hterm : |(t * (ξ₁ j - ξ₀ j)).im| ≤ ‖t‖ * M := by
        calc |(t * (ξ₁ j - ξ₀ j)).im| ≤ ‖t * (ξ₁ j - ξ₀ j)‖ := Complex.abs_im_le_norm _
          _ = ‖t‖ * ‖ξ₁ j - ξ₀ j‖ := norm_mul _ _
          _ ≤ ‖t‖ * M := mul_le_mul_of_nonneg_left hM_le (norm_nonneg t)
      have hlt : ‖t‖ * M < η := by
        calc ‖t‖ * M ≤ ‖t‖ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg t)
          _ < (η / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right ht (by linarith)
          _ = η := div_mul_cancel₀ η (by linarith)
      have hneg := neg_le_of_abs_le hterm
      simp only [Complex.add_im]
      linarith
  rcases hδ_ex with ⟨δ, hδ_pos, hξ_uhp⟩
  let a : Polynomial ℂ := lineSlice ξ₀ ξ₁ A
  let e : Polynomial ℂ := lineSlice ξ₀ ξ₁ (B + C)
  let d : Polynomial ℂ := lineSlice ξ₀ ξ₁ D
  -- Diagonal stability `(*)` along `ξ(t)` for `‖t‖ < δ`:
  have hquad : ∀ t : ℂ, ‖t‖ < δ → ∀ w : ℂ, 0 < w.im →
      a.eval t + e.eval t * w + d.eval t * w ^ 2 ≠ 0 := by
    intro t ht w hw
    have hst := hstable w w (fun j => ξ₀ j + t * (ξ₁ j - ξ₀ j)) hw hw (hξ_uhp t ht)
    have ha : a.eval t = eval (fun j => ξ₀ j + t * (ξ₁ j - ξ₀ j)) A := lineSlice_eval ξ₀ ξ₁ A t
    have he : e.eval t = eval (fun j => ξ₀ j + t * (ξ₁ j - ξ₀ j)) B +
        eval (fun j => ξ₀ j + t * (ξ₁ j - ξ₀ j)) C := by
      rw [lineSlice_eval, map_add]
    have hd : d.eval t = eval (fun j => ξ₀ j + t * (ξ₁ j - ξ₀ j)) D := lineSlice_eval ξ₀ ξ₁ D t
    rw [ha, he, hd]
    convert hst using 1
    ring
  have he0 : e.eval 0 = 0 := by
    rw [lineSlice_eval]
    simpa using hE_ξ₀
  have he1 : e.eval 1 ≠ 0 := by
    rw [lineSlice_eval]
    simpa using hE_ξ₁
  have he_ne : e ≠ 0 := by
    intro h0; exact he1 (by simp [h0])
  rcases poly_factor_X_pow he_ne with ⟨k, et, he_fac, het0⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hk_eq
    have : e.eval 0 = et.eval 0 := by simp [he_fac]
    exact het0 (this ▸ he0)
  -- Split on whether `d = 0`.
  by_cases hd0 : d = 0
  · -- Case 1: `d = 0`.
    have ha0 : a.eval 0 ≠ 0 := by
      have hq := hquad 0 (by simpa using hδ_pos) Complex.I (by simp)
      simpa [he0, hd0] using hq
    let f : ℂ → ℂ := fun t => -(a.eval t) / et.eval t
    have hf0_ne : f 0 ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha0) het0
    have hf_cont : ContinuousAt f 0 :=
      (a.continuous.continuousAt.neg).div et.continuous.continuousAt het0
    have het_cont : ContinuousAt (fun t => et.eval t) 0 := et.continuous.continuousAt
    rcases Metric.continuousAt_iff.mp hf_cont (‖f 0‖ / 2) (by positivity) with ⟨δf, hδf_pos, hδf⟩
    rcases Metric.continuousAt_iff.mp het_cont (‖et.eval 0‖ / 2) (by positivity) with ⟨δe, hδe_pos, hδe⟩
    let δ₁ : ℝ := min δ (min δf δe)
    have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos (lt_min hδf_pos hδe_pos)
    rcases exists_unit_phase_pos_I (c := f 0) hk_pos with ⟨θ, hθ⟩
    let ρ : ℝ := δ₁ / 2
    have hρ_pos : 0 < ρ := by positivity
    have hρ_lt : ρ < δ₁ := half_lt_self hδ₁_pos
    let t : ℂ := (ρ : ℂ) * Complex.exp (↑θ * Complex.I)
    have ht_norm : ‖t‖ = ρ := by
      simp [t, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ_pos]
    have ht_lt_δ : ‖t‖ < δ := lt_of_lt_of_le (by rw [ht_norm]; exact hρ_lt) (min_le_left _ _)
    have ht_lt_δf : ‖t‖ < δf :=
      lt_of_lt_of_le (by rw [ht_norm]; exact hρ_lt) (le_trans (min_le_right _ _) (min_le_left _ _))
    have ht_lt_δe : ‖t‖ < δe :=
      lt_of_lt_of_le (by rw [ht_norm]; exact hρ_lt) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hett_ne : et.eval t ≠ 0 := by
      intro h0
      have hdist := hδe (by simpa [dist_eq_norm] using ht_lt_δe)
      rw [dist_eq_norm, h0, zero_sub, norm_neg] at hdist
      linarith [norm_pos_iff.mpr het0]
    have ht_ne : t ≠ 0 := by
      rw [← norm_ne_zero_iff, ht_norm]; exact ne_of_gt hρ_pos
    have het_ne : e.eval t ≠ 0 := by
      rw [he_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_ne_zero (pow_ne_zero k ht_ne) hett_ne
    let w : ℂ := -(a.eval t) / e.eval t
    have hw_zero : a.eval t + e.eval t * w + d.eval t * w ^ 2 = 0 := by
      simp only [w, hd0, Polynomial.eval_zero, zero_mul, add_zero]
      field_simp [het_ne]
      ring
    have hw_im : 0 < w.im := by
      have hw_eq : w = (((ρ ^ k)⁻¹ : ℝ) : ℂ) * (Complex.exp (-(↑θ * Complex.I)) ^ k * f t) := by
        have htk : (t ^ k)⁻¹ = (((ρ ^ k)⁻¹ : ℝ) : ℂ) * Complex.exp (-(↑θ * Complex.I)) ^ k := by
          simp only [t, mul_pow, mul_inv, ← Complex.exp_neg, ← inv_pow]
          push_cast
          ring
        have he_t : e.eval t = t ^ k * et.eval t := by
          rw [he_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
        dsimp only [w, f]
        rw [he_t, div_mul_eq_div_div_swap, div_eq_inv_mul, htk]
        ring
      have hsplit : Complex.exp (-(↑θ * Complex.I)) ^ k * f t =
          (‖f 0‖ : ℂ) * Complex.I + Complex.exp (-(↑θ * Complex.I)) ^ k * (f t - f 0) := by
        rw [mul_sub, hθ]; ring
      have herr : ‖Complex.exp (-(↑θ * Complex.I)) ^ k * (f t - f 0)‖ < ‖f 0‖ / 2 := by
        rw [norm_mul, norm_pow]
        have hunit : ‖Complex.exp (-(↑θ * Complex.I))‖ = 1 := by
          have : -(↑θ * Complex.I) = ↑(-θ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hunit, one_pow, one_mul]
        have hdist := hδf (by simpa [dist_eq_norm] using ht_lt_δf)
        simpa [dist_eq_norm] using hdist
      have herr_im : -(‖f 0‖ / 2) < (Complex.exp (-(↑θ * Complex.I)) ^ k * (f t - f 0)).im := by
        have h1 := Complex.abs_im_le_norm (Complex.exp (-(↑θ * Complex.I)) ^ k * (f t - f 0))
        linarith [(abs_le.mp h1).1]
      have hinner_im : 0 < (Complex.exp (-(↑θ * Complex.I)) ^ k * f t).im := by
        have him_main : ((‖f 0‖ : ℂ) * Complex.I).im = ‖f 0‖ := by simp
        rw [hsplit, Complex.add_im, him_main]
        have hf0_pos : 0 < ‖f 0‖ := norm_pos_iff.mpr hf0_ne
        linarith
      rw [hw_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos (inv_pos.mpr (pow_pos hρ_pos k)) hinner_im
    exact hquad t ht_lt_δ w hw_im hw_zero
  · -- Case 2: `d ≠ 0`.
    rcases poly_factor_X_pow hd0 with ⟨l, dt, hd_fac, hdt0⟩
    by_cases hkl : k = l
    · -- Subcase 2b: `k = l` (hence `l = k ≥ 1` and `a(0) ≠ 0`).
      subst hkl
      have hd_zero0 : d.eval 0 = 0 := by
        rw [hd_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow (Nat.pos_iff_ne_zero.mp hk_pos), zero_mul]
      have ha0 : a.eval 0 ≠ 0 := by
        have hq := hquad 0 (by simpa using hδ_pos) Complex.I (by simp)
        simpa [he0, hd_zero0] using hq
      let c₁ : ℂ := et.eval 0 / (2 * dt.eval 0)
      let c₂ : ℂ := a.eval 0 / dt.eval 0
      let M₁ : ℝ := ‖c₁‖ + 1
      have hM₁_pos : 0 < M₁ := by positivity
      have hc₂_ne : c₂ ≠ 0 := div_ne_zero ha0 hdt0
      have hc₂_pos : 0 < ‖c₂‖ := norm_pos_iff.mpr hc₂_ne
      have hb_cont : ContinuousAt (fun t => et.eval t / (2 * dt.eval t)) 0 :=
        et.continuous.continuousAt.div (continuousAt_const.mul dt.continuous.continuousAt)
          (mul_ne_zero two_ne_zero hdt0)
      have ha_cont : ContinuousAt (fun t => a.eval t / dt.eval t) 0 :=
        a.continuous.continuousAt.div dt.continuous.continuousAt hdt0
      have hdt_cont : ContinuousAt (fun t => dt.eval t) 0 := dt.continuous.continuousAt
      rcases Metric.continuousAt_iff.mp hb_cont 1 one_pos with ⟨δb, hδb_pos, hδb⟩
      rcases Metric.continuousAt_iff.mp ha_cont (‖c₂‖ / 2) (by positivity) with ⟨δa, hδa_pos, hδa⟩
      rcases Metric.continuousAt_iff.mp hdt_cont (‖dt.eval 0‖ / 2) (by positivity) with ⟨δd, hδd_pos, hδd⟩
      let δ₁ : ℝ := min δ (min δb (min δa δd))
      have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos (lt_min hδb_pos (lt_min hδa_pos hδd_pos))
      rcases exists_unit_phase_pos_one (c := c₂) hk_pos with ⟨θ, hθ⟩
      let ρ : ℝ := min (δ₁ / 2) (min (1 / 2) (‖c₂‖ / (5 * M₁ ^ 2)))
      have hρ_pos : 0 < ρ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
      have hρ_lt_δ₁ : ρ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hρ_le_half : ρ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hρ_le_bound : ρ ≤ ‖c₂‖ / (5 * M₁ ^ 2) := le_trans (min_le_right _ _) (min_le_right _ _)
      have hρ_pow_le : ρ ^ k ≤ ρ := by
        have h1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
        rw [h1, pow_succ]
        exact mul_le_of_le_one_left (le_of_lt hρ_pos) (pow_le_one₀ (le_of_lt hρ_pos) (by linarith))
      let t : ℂ := (ρ : ℂ) * Complex.exp (↑θ * Complex.I)
      have ht_norm : ‖t‖ = ρ := by
        simp [t, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ_pos]
      have ht_lt_δ : ‖t‖ < δ := lt_of_lt_of_le (by rw [ht_norm]; exact hρ_lt_δ₁) (min_le_left _ _)
      have ht_lt_δb : ‖t‖ < δb := lt_of_lt_of_le (by rw [ht_norm]; exact hρ_lt_δ₁)
        (le_trans (min_le_right _ _) (min_le_left _ _))
      have ht_lt_δa : ‖t‖ < δa := lt_of_lt_of_le (by rw [ht_norm]; exact hρ_lt_δ₁)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have ht_lt_δd : ‖t‖ < δd := lt_of_lt_of_le (by rw [ht_norm]; exact hρ_lt_δ₁)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hdtt_ne : dt.eval t ≠ 0 := by
        intro h0
        have hdist := hδd (by simpa [dist_eq_norm] using ht_lt_δd)
        rw [dist_eq_norm, h0, zero_sub, norm_neg] at hdist
        linarith [norm_pos_iff.mpr hdt0]
      have ht_ne : t ≠ 0 := by rw [← norm_ne_zero_iff, ht_norm]; exact ne_of_gt hρ_pos
      have hdt_ne : d.eval t ≠ 0 := by
        rw [hd_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
        exact mul_ne_zero (pow_ne_zero k ht_ne) hdtt_ne
      let b : ℂ := e.eval t / (2 * d.eval t)
      have hb_eq : b = et.eval t / (2 * dt.eval t) := by
        have he_t : e.eval t = t ^ k * et.eval t := by
          rw [he_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
        have hd_t : d.eval t = t ^ k * dt.eval t := by
          rw [hd_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
        dsimp only [b]
        rw [he_t, hd_t]
        have htk_ne : t ^ k ≠ 0 := pow_ne_zero k ht_ne
        field_simp [htk_ne, hdtt_ne]
      have hb_norm : ‖b‖ ≤ M₁ := by
        have hdist := hδb (by simpa [dist_eq_norm] using ht_lt_δb)
        rw [dist_eq_norm] at hdist
        rw [hb_eq]
        calc ‖et.eval t / (2 * dt.eval t)‖ = ‖(et.eval t / (2 * dt.eval t) - c₁) + c₁‖ := by ring_nf
          _ ≤ ‖et.eval t / (2 * dt.eval t) - c₁‖ + ‖c₁‖ := norm_add_le _ _
          _ ≤ 1 + ‖c₁‖ := by linarith
          _ = M₁ := by ring
      have hb_sq_re : (b ^ 2).re ≤ M₁ ^ 2 := by
        calc (b ^ 2).re ≤ ‖b ^ 2‖ := Complex.re_le_norm _
          _ = ‖b‖ ^ 2 := norm_pow b 2
          _ ≤ M₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg b) hb_norm 2
      have hneg_b_im : -M₁ ≤ (-b).im := by
        have h1 := Complex.abs_im_le_norm (-b)
        rw [norm_neg] at h1
        linarith [(abs_le.mp h1).1]
      -- Estimate `Re(a(t)/d(t)) > 2 * M₁^2`.
      have had_re : 2 * M₁ ^ 2 < (a.eval t / d.eval t).re := by
        have htk_inv : (t ^ k)⁻¹ = (((ρ ^ k)⁻¹ : ℝ) : ℂ) * Complex.exp (-(↑θ * Complex.I)) ^ k := by
          simp only [t, mul_pow, mul_inv, ← Complex.exp_neg, ← inv_pow]
          push_cast
          ring
        have had_eq : a.eval t / d.eval t =
            (((ρ ^ k)⁻¹ : ℝ) : ℂ) * (Complex.exp (-(↑θ * Complex.I)) ^ k * (a.eval t / dt.eval t)) := by
          have hd_t : d.eval t = t ^ k * dt.eval t := by
            rw [hd_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          rw [hd_t, div_mul_eq_div_div_swap, div_eq_inv_mul, htk_inv]
          ring
        have hsplit : Complex.exp (-(↑θ * Complex.I)) ^ k * (a.eval t / dt.eval t) =
            (‖c₂‖ : ℂ) + Complex.exp (-(↑θ * Complex.I)) ^ k * (a.eval t / dt.eval t - c₂) := by
          rw [mul_sub, hθ]; ring
        have herr : ‖Complex.exp (-(↑θ * Complex.I)) ^ k * (a.eval t / dt.eval t - c₂)‖ < ‖c₂‖ / 2 := by
          rw [norm_mul, norm_pow]
          have hunit : ‖Complex.exp (-(↑θ * Complex.I))‖ = 1 := by
            have : -(↑θ * Complex.I) = ↑(-θ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hunit, one_pow, one_mul]
          have hdist := hδa (by simpa [dist_eq_norm] using ht_lt_δa)
          simpa [dist_eq_norm] using hdist
        have hinner_re : ‖c₂‖ / 2 < (Complex.exp (-(↑θ * Complex.I)) ^ k * (a.eval t / dt.eval t)).re := by
          rw [hsplit, Complex.add_re, Complex.ofReal_re]
          have h1 := Complex.abs_re_le_norm (Complex.exp (-(↑θ * Complex.I)) ^ k * (a.eval t / dt.eval t - c₂))
          linarith [(abs_le.mp h1).1]
        rw [had_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hρk_pos : 0 < ρ ^ k := pow_pos hρ_pos k
        have hstep1 : (ρ ^ k)⁻¹ * (‖c₂‖ / 2) <
            (ρ ^ k)⁻¹ * (Complex.exp (-(↑θ * Complex.I)) ^ k * (a.eval t / dt.eval t)).re :=
          mul_lt_mul_of_pos_left hinner_re (inv_pos.mpr hρk_pos)
        have hstep2 : 2 * M₁ ^ 2 < (ρ ^ k)⁻¹ * (‖c₂‖ / 2) := by
          rw [inv_mul_eq_div, lt_div_iff₀ hρk_pos]
          have hρk_le : ρ ^ k ≤ ‖c₂‖ / (5 * M₁ ^ 2) := le_trans hρ_pow_le hρ_le_bound
          have hmul : 2 * M₁ ^ 2 * ρ ^ k ≤ 2 * M₁ ^ 2 * (‖c₂‖ / (5 * M₁ ^ 2)) :=
            mul_le_mul_of_nonneg_left hρk_le (by positivity)
          have hsimp : 2 * M₁ ^ 2 * (‖c₂‖ / (5 * M₁ ^ 2)) = 2 / 5 * ‖c₂‖ := by
            field_simp [ne_of_gt hM₁_pos]
          linarith
        exact lt_trans hstep2 hstep1
      let u : ℂ := b ^ 2 - a.eval t / d.eval t
      have hu_re : u.re < -(M₁ ^ 2) := by
        simp only [u, Complex.sub_re]
        linarith
      rcases complex_exists_sq u with ⟨ζ, hζ⟩
      have hζ_im_sq : M₁ ^ 2 < ζ.im ^ 2 := by
        have hre : u.re = ζ.re ^ 2 - ζ.im ^ 2 := by
          rw [← hζ, sq, Complex.mul_re]; ring
        nlinarith [sq_nonneg ζ.re]
      have hζ_abs : M₁ < |ζ.im| := by
        have h1 : M₁ ^ 2 < |ζ.im| ^ 2 := by simpa [sq_abs] using hζ_im_sq
        nlinarith [abs_nonneg ζ.im]
      let s : ℝ := if 0 ≤ ζ.im then 1 else -1
      have hs_sq : (s : ℂ) ^ 2 = 1 := by
        simp only [s]; split_ifs <;> norm_num
      have hs_mul : s * ζ.im = |ζ.im| := by
        simp only [s]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      let r : ℂ := -b + (s : ℂ) * ζ
      have hr_zero : a.eval t + e.eval t * r + d.eval t * r ^ 2 = 0 := by
        have h1 : (r + b) ^ 2 = u := by
          calc (r + b) ^ 2 = ((s : ℂ) * ζ) ^ 2 := by ring
            _ = (s : ℂ) ^ 2 * ζ ^ 2 := by ring
            _ = 1 * u := by rw [hs_sq, hζ]
            _ = u := one_mul u
        have h2 : a.eval t + e.eval t * r + d.eval t * r ^ 2 =
            d.eval t * ((r + b) ^ 2 - u) := by
          dsimp only [u, b]
          field_simp [hdt_ne]
          ring
        rw [h2, h1, sub_self, mul_zero]
      have hr_im : 0 < r.im := by
        simp only [r, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        linarith
      exact hquad t ht_lt_δ r hr_im hr_zero
    · -- Subcase 2a: `k ≠ l`.
      let g : ℂ → ℂ := fun t => et.eval t / dt.eval t
      have hg0_ne : g 0 ≠ 0 := div_ne_zero het0 hdt0
      have hg_cont : ContinuousAt g 0 := et.continuous.continuousAt.div dt.continuous.continuousAt hdt0
      have hdt_cont : ContinuousAt (fun t => dt.eval t) 0 := dt.continuous.continuousAt
      rcases Metric.continuousAt_iff.mp hg_cont (‖g 0‖ / 2) (by positivity) with ⟨δg, hδg_pos, hδg⟩
      rcases Metric.continuousAt_iff.mp hdt_cont (‖dt.eval 0‖ / 2) (by positivity) with ⟨δd, hδd_pos, hδd⟩
      let δ₁ : ℝ := min δ (min δg δd)
      have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos (lt_min hδg_pos hδd_pos)
      -- For every `0 < ‖t‖ < δ₁`, stability forces `Im(e(t)/d(t)) ≥ 0`.
      have hed_im_nonneg : ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ₁ → 0 ≤ (e.eval t / d.eval t).im := by
        intro t ht_pos ht_lt
        have ht_lt_δ : ‖t‖ < δ := lt_of_lt_of_le ht_lt (min_le_left _ _)
        have ht_lt_δd : ‖t‖ < δd :=
          lt_of_lt_of_le ht_lt (le_trans (min_le_right _ _) (min_le_right _ _))
        have hdtt_ne : dt.eval t ≠ 0 := by
          intro h0
          have hdist := hδd (by simpa [dist_eq_norm] using ht_lt_δd)
          rw [dist_eq_norm, h0, zero_sub, norm_neg] at hdist
          linarith [norm_pos_iff.mpr hdt0]
        have ht_ne : t ≠ 0 := norm_pos_iff.mp ht_pos
        have hdt_ne : d.eval t ≠ 0 := by
          rw [hd_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          exact mul_ne_zero (pow_ne_zero l ht_ne) hdtt_ne
        let b : ℂ := e.eval t / (2 * d.eval t)
        rcases complex_exists_sq (b ^ 2 - a.eval t / d.eval t) with ⟨ζ, hζ⟩
        let r₁ : ℂ := -b + ζ
        let r₂ : ℂ := -b - ζ
        have hr₁_zero : a.eval t + e.eval t * r₁ + d.eval t * r₁ ^ 2 = 0 := by
          have h2 : a.eval t + e.eval t * r₁ + d.eval t * r₁ ^ 2 =
              d.eval t * (ζ ^ 2 - (b ^ 2 - a.eval t / d.eval t)) := by
            dsimp only [r₁, b]; field_simp [hdt_ne]; ring
          rw [h2, hζ, sub_self, mul_zero]
        have hr₂_zero : a.eval t + e.eval t * r₂ + d.eval t * r₂ ^ 2 = 0 := by
          have h2 : a.eval t + e.eval t * r₂ + d.eval t * r₂ ^ 2 =
              d.eval t * (ζ ^ 2 - (b ^ 2 - a.eval t / d.eval t)) := by
            dsimp only [r₂, b]; field_simp [hdt_ne]; ring
          rw [h2, hζ, sub_self, mul_zero]
        have hr₁_le : r₁.im ≤ 0 := not_lt.mp fun h => hquad t ht_lt_δ r₁ h hr₁_zero
        have hr₂_le : r₂.im ≤ 0 := not_lt.mp fun h => hquad t ht_lt_δ r₂ h hr₂_zero
        have hsum : r₁ + r₂ = -(e.eval t / d.eval t) := by
          dsimp only [r₁, r₂, b]; ring
        have hsum_im := congrArg Complex.im hsum
        simp only [Complex.add_im, Complex.neg_im] at hsum_im
        linarith
      -- Now split `k > l` vs `k < l` to construct `t` with `Im(e(t)/d(t)) < 0`.
      rcases lt_or_gt_of_ne hkl with hlt | hgt
      · -- `k < l`: set `m' = l - k > 0`, `e(t)/d(t) = (t^{m'})⁻¹ * g(t)`.
        let m' : ℕ := l - k
        have hm'_pos : 0 < m' := Nat.sub_pos_of_lt hlt
        rcases exists_unit_phase_neg_I_inv (c := g 0) hm'_pos with ⟨θ, hθ⟩
        let ρ : ℝ := δ₁ / 2
        have hρ_pos : 0 < ρ := by positivity
        have hρ_lt : ρ < δ₁ := half_lt_self hδ₁_pos
        let t : ℂ := (ρ : ℂ) * Complex.exp (↑θ * Complex.I)
        have ht_norm : ‖t‖ = ρ := by
          simp [t, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ_pos]
        have ht_lt_δ₁ : ‖t‖ < δ₁ := by rw [ht_norm]; exact hρ_lt
        have ht_lt_δg : ‖t‖ < δg :=
          lt_of_lt_of_le ht_lt_δ₁ (le_trans (min_le_right _ _) (min_le_left _ _))
        have ht_ne : t ≠ 0 := by rw [← norm_ne_zero_iff, ht_norm]; exact ne_of_gt hρ_pos
        have hge : 0 ≤ (e.eval t / d.eval t).im := hed_im_nonneg t (by rw [ht_norm]; exact hρ_pos) ht_lt_δ₁
        have hed_eq : e.eval t / d.eval t =
            (((ρ ^ m')⁻¹ : ℝ) : ℂ) * (Complex.exp (-(↑θ * Complex.I)) ^ m' * g t) := by
          have he_t : e.eval t = t ^ k * et.eval t := by
            rw [he_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          have hd_t : d.eval t = t ^ l * dt.eval t := by
            rw [hd_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          have hpow : t ^ l = t ^ k * t ^ m' := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
          have htm_inv : (t ^ m')⁻¹ = (((ρ ^ m')⁻¹ : ℝ) : ℂ) * Complex.exp (-(↑θ * Complex.I)) ^ m' := by
            simp only [t, mul_pow, mul_inv, ← Complex.exp_neg, ← inv_pow]
            push_cast
            ring
          have htk_ne : t ^ k ≠ 0 := pow_ne_zero k ht_ne
          dsimp only [g]
          rw [he_t, hd_t, hpow]
          calc t ^ k * et.eval t / (t ^ k * t ^ m' * dt.eval t)
              = (t ^ m')⁻¹ * (et.eval t / dt.eval t) := by
                rw [mul_assoc, mul_div_mul_left _ _ htk_ne, div_mul_eq_div_div_swap, div_eq_inv_mul]
            _ = (((ρ ^ m')⁻¹ : ℝ) : ℂ) * (Complex.exp (-(↑θ * Complex.I)) ^ m' * (et.eval t / dt.eval t)) := by
                rw [htm_inv]; ring
        have hsplit : Complex.exp (-(↑θ * Complex.I)) ^ m' * g t =
            -((‖g 0‖ : ℂ) * Complex.I) + Complex.exp (-(↑θ * Complex.I)) ^ m' * (g t - g 0) := by
          rw [mul_sub, hθ]; ring
        have herr : ‖Complex.exp (-(↑θ * Complex.I)) ^ m' * (g t - g 0)‖ < ‖g 0‖ / 2 := by
          rw [norm_mul, norm_pow]
          have hunit : ‖Complex.exp (-(↑θ * Complex.I))‖ = 1 := by
            have : -(↑θ * Complex.I) = ↑(-θ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hunit, one_pow, one_mul]
          have hdist := hδg (by simpa [dist_eq_norm] using ht_lt_δg)
          simpa [dist_eq_norm] using hdist
        have hinner_im : (Complex.exp (-(↑θ * Complex.I)) ^ m' * g t).im < 0 := by
          have him_main : (-((‖g 0‖ : ℂ) * Complex.I)).im = -‖g 0‖ := by simp
          rw [hsplit, Complex.add_im, him_main]
          have h1 := Complex.abs_im_le_norm (Complex.exp (-(↑θ * Complex.I)) ^ m' * (g t - g 0))
          have hg0_pos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0_ne
          linarith [(abs_le.mp h1).2]
        have hlt_im : (e.eval t / d.eval t).im < 0 := by
          rw [hed_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_neg_of_pos_of_neg (inv_pos.mpr (pow_pos hρ_pos m')) hinner_im
        linarith
      · -- `k > l`: set `m' = k - l > 0`, `e(t)/d(t) = t^{m'} * g(t)`.
        let m' : ℕ := k - l
        have hm'_pos : 0 < m' := Nat.sub_pos_of_lt hgt
        rcases exists_unit_phase_neg_I (c := g 0) hm'_pos with ⟨θ, hθ⟩
        let ρ : ℝ := δ₁ / 2
        have hρ_pos : 0 < ρ := by positivity
        have hρ_lt : ρ < δ₁ := half_lt_self hδ₁_pos
        let t : ℂ := (ρ : ℂ) * Complex.exp (↑θ * Complex.I)
        have ht_norm : ‖t‖ = ρ := by
          simp [t, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ_pos]
        have ht_lt_δ₁ : ‖t‖ < δ₁ := by rw [ht_norm]; exact hρ_lt
        have ht_lt_δg : ‖t‖ < δg :=
          lt_of_lt_of_le ht_lt_δ₁ (le_trans (min_le_right _ _) (min_le_left _ _))
        have ht_ne : t ≠ 0 := by rw [← norm_ne_zero_iff, ht_norm]; exact ne_of_gt hρ_pos
        have hge : 0 ≤ (e.eval t / d.eval t).im := hed_im_nonneg t (by rw [ht_norm]; exact hρ_pos) ht_lt_δ₁
        have hed_eq : e.eval t / d.eval t =
            ((ρ ^ m' : ℝ) : ℂ) * (Complex.exp (↑θ * Complex.I) ^ m' * g t) := by
          have he_t : e.eval t = t ^ k * et.eval t := by
            rw [he_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          have hd_t : d.eval t = t ^ l * dt.eval t := by
            rw [hd_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          have hpow : t ^ k = t ^ l * t ^ m' := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
          have htm : t ^ m' = ((ρ ^ m' : ℝ) : ℂ) * Complex.exp (↑θ * Complex.I) ^ m' := by
            simp only [t, mul_pow]
            push_cast
            ring
          have htl_ne : t ^ l ≠ 0 := pow_ne_zero l ht_ne
          dsimp only [g]
          rw [he_t, hd_t, hpow]
          calc t ^ l * t ^ m' * et.eval t / (t ^ l * dt.eval t)
              = t ^ m' * (et.eval t / dt.eval t) := by
                rw [mul_assoc, mul_div_mul_left _ _ htl_ne, mul_div_assoc]
            _ = ((ρ ^ m' : ℝ) : ℂ) * (Complex.exp (↑θ * Complex.I) ^ m' * (et.eval t / dt.eval t)) := by
                rw [htm]; ring
        have hsplit : Complex.exp (↑θ * Complex.I) ^ m' * g t =
            -((‖g 0‖ : ℂ) * Complex.I) + Complex.exp (↑θ * Complex.I) ^ m' * (g t - g 0) := by
          rw [mul_sub, hθ]; ring
        have herr : ‖Complex.exp (↑θ * Complex.I) ^ m' * (g t - g 0)‖ < ‖g 0‖ / 2 := by
          rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
          have hdist := hδg (by simpa [dist_eq_norm] using ht_lt_δg)
          simpa [dist_eq_norm] using hdist
        have hinner_im : (Complex.exp (↑θ * Complex.I) ^ m' * g t).im < 0 := by
          have him_main : (-((‖g 0‖ : ℂ) * Complex.I)).im = -‖g 0‖ := by simp
          rw [hsplit, Complex.add_im, him_main]
          have h1 := Complex.abs_im_le_norm (Complex.exp (↑θ * Complex.I) ^ m' * (g t - g 0))
          have hg0_pos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0_ne
          linarith [(abs_le.mp h1).2]
        have hlt_im : (e.eval t / d.eval t).im < 0 := by
          rw [hed_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_neg_of_pos_of_neg (pow_pos hρ_pos m') hinner_im
        linarith

end Lyons1406DppMixture
