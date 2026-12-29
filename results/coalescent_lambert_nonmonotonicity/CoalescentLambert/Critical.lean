module

public import CoalescentLambert.Defs
import CoalescentLambert.Proof
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open LambertEuler (y1 y2 criticalRoot uCrit tParam gammaParam gammaCrit tCrit tGel y1Deriv y2Deriv)
open LambertEulerProof
open Filter Set
open scoped Topology ContDiff

namespace LambertCritical

private noncomputable def R (γ t : ℝ) : ℝ :=
  y1 γ t / (t * (1 - y1 γ t * y2 γ t))

private noncomputable def F (γ t : ℝ) : ℝ :=
  (1 - t) + y2 γ t * (1 - γ * t)

private theorem da {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    HasDerivAt (y1 γ) (R γ t * F γ t) t :=
  hasDerivAt_y1 hγ ht

private theorem db {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    HasDerivAt (y2 γ) (y2Deriv γ t) t :=
  hasDerivAt_y2 hγ ht

private theorem denom_pos {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    0 < t * (1 - y1 γ t * y2 γ t) :=
  mul_pos ((gt_tGel_iff hγ).mp ht).1 (sub_pos.mpr (y1_mul_y2_lt_one hγ ht))

private theorem regular_rhs {γ : ℝ} (hγ : 0 < γ) {n : ℕ∞ω}
    (ha : ContDiffOn ℝ n (y1 γ) (Ioi (tGel γ)))
    (hb : ContDiffOn ℝ n (y2 γ) (Ioi (tGel γ))) :
    ContDiffOn ℝ n (R γ) (Ioi (tGel γ)) ∧
    ContDiffOn ℝ n (deriv (y1 γ)) (Ioi (tGel γ)) ∧
    ContDiffOn ℝ n (deriv (y2 γ)) (Ioi (tGel γ)) := by
  have hi : ContDiffOn ℝ n (fun t : ℝ => t) (Ioi (tGel γ)) := contDiffOn_id
  have ho : ContDiffOn ℝ n (fun _ : ℝ => (1 : ℝ)) (Ioi (tGel γ)) := contDiffOn_const
  have hg : ContDiffOn ℝ n (fun _ : ℝ => γ) (Ioi (tGel γ)) := contDiffOn_const
  have hd := hi.mul (ho.sub (ha.mul hb))
  have hn : ∀ x ∈ Ioi (tGel γ), x * (1 - y1 γ x * y2 γ x) ≠ 0 :=
    fun _ hx => (denom_pos hγ hx).ne'
  have hr : ContDiffOn ℝ n (R γ) (Ioi (tGel γ)) := ha.div hd hn
  have hf : ContDiffOn ℝ n (F γ) (Ioi (tGel γ)) :=
    (ho.sub hi).add (hb.mul (ho.sub (hg.mul hi)))
  have hs : ContDiffOn ℝ n (y2Deriv γ) (Ioi (tGel γ)) :=
    (hb.div hd hn).mul ((ho.sub (hg.mul hi)).add
      (ha.mul (ho.sub hi)))
  exact ⟨hr, (hr.mul hf).congr (fun _ ht => (da hγ ht).deriv),
    hs.congr (fun _ ht => (db hγ ht).deriv)⟩

/-- On the open interval both rational derivative formulas gain one order jointly. -/
private theorem regular_pair {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ContDiffOn ℝ n (y1 γ) (Ioi (tGel γ)) ∧ ContDiffOn ℝ n (y2 γ) (Ioi (tGel γ)) := by
  have ha : DifferentiableOn ℝ (y1 γ) (Ioi (tGel γ)) :=
    fun _ ht => (da hγ ht).differentiableAt.differentiableWithinAt
  have hb : DifferentiableOn ℝ (y2 γ) (Ioi (tGel γ)) :=
    fun _ ht => (db hγ ht).differentiableAt.differentiableWithinAt
  induction n with
  | zero =>
    exact ⟨contDiffOn_zero.mpr ha.continuousOn, contDiffOn_zero.mpr hb.continuousOn⟩
  | succ n ih =>
    have h := (regular_rhs hγ ih.1 ih.2).2
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨⟨ha, by simp, h.1⟩, ⟨hb, by simp, h.2⟩⟩

private theorem regular_a {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    DifferentiableAt ℝ (y1 γ) t ∧ DifferentiableAt ℝ (deriv (y1 γ)) t ∧
    DifferentiableAt ℝ (deriv (deriv (y1 γ))) t := by
  have h3 : ContDiffOn ℝ (2 + 1) (y1 γ) (Ioi (tGel γ)) := (regular_pair hγ 3).1
  have h2 : ContDiffOn ℝ (1 + 1) (deriv (y1 γ)) (Ioi (tGel γ)) :=
    h3.deriv_of_isOpen isOpen_Ioi le_rfl
  have h1 : ContDiffOn ℝ 1 (deriv (deriv (y1 γ))) (Ioi (tGel γ)) :=
    h2.deriv_of_isOpen isOpen_Ioi le_rfl
  exact ⟨(da hγ ht).differentiableAt,
    (h2.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds ht),
    h1.differentiableOn_one.differentiableAt (Ioi_mem_nhds ht)⟩

private theorem regular_R {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    DifferentiableAt ℝ (R γ) t ∧ DifferentiableAt ℝ (deriv (R γ)) t := by
  have h := regular_pair hγ 2
  have h2 : ContDiffOn ℝ (1 + 1) (R γ) (Ioi (tGel γ)) := (regular_rhs hγ h.1 h.2).1
  have h1 : ContDiffOn ℝ 1 (deriv (R γ)) (Ioi (tGel γ)) :=
    h2.deriv_of_isOpen isOpen_Ioi le_rfl
  exact ⟨(h2.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds ht),
    h1.differentiableOn_one.differentiableAt (Ioi_mem_nhds ht)⟩

private theorem db_formula {γ t a b : ℝ} (ht : 0 < t) (hd : 0 < 1 - a * b) :
    b / (t * (1 - a * b)) * ((1 - γ * t) + a * (1 - t)) =
      b * (t⁻¹ - γ + a / (t * (1 - a * b)) * ((1 - t) + b * (1 - γ * t))) := by
  generalize hD : 1 - a * b = d at hd ⊢
  field_simp [ht.ne', hd.ne']
  rw [← hD]
  ring

private theorem db_eq {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    deriv (y2 γ) t = y2 γ t * (t⁻¹ - γ + deriv (y1 γ) t) := by
  rw [(db hγ ht).deriv, (da hγ ht).deriv]
  exact db_formula ((gt_tGel_iff hγ).mp ht).1 (sub_pos.mpr (y1_mul_y2_lt_one hγ ht))

private theorem dlinear (γ t : ℝ) : HasDerivAt (fun s : ℝ => 1 - γ * s) (-γ) t := by
  have hi : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  simpa only [mul_one] using (hi.const_mul γ).const_sub 1

private theorem dF {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    HasDerivAt (F γ) (-1 + (deriv (y2 γ) t * (1 - γ * t) + y2 γ t * (-γ))) t := by
  have hb := (db hγ ht).differentiableAt.hasDerivAt
  have hi : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  exact (hi.const_sub 1).fun_add (hb.fun_mul (dlinear γ t))

private theorem dda {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t) :
    HasDerivAt (deriv (y1 γ)) (deriv (R γ) t * F γ t + R γ t * deriv (F γ) t) t := by
  have hr := (regular_R hγ ht).1.hasDerivAt
  have hf := (dF hγ ht).differentiableAt.hasDerivAt
  apply (hr.fun_mul hf).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs using (da hγ hs).deriv

private theorem ddb {γ t : ℝ} (hγ : 0 < γ) (ht : tGel γ < t)
    (ha : HasDerivAt (y1 γ) 0 t) (haa : HasDerivAt (deriv (y1 γ)) 0 t) :
    HasDerivAt (deriv (y2 γ))
      (deriv (y2 γ) t * (t⁻¹ - γ) + y2 γ t * (-(t ^ 2)⁻¹)) t := by
  have hi := hasDerivAt_inv ((gt_tGel_iff hγ).mp ht).1.ne'
  have h := (db hγ ht).differentiableAt.hasDerivAt.fun_mul ((hi.sub_const γ).fun_add haa)
  simp only [ha.deriv, add_zero] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs using db_eq hγ hs

private theorem ddF {γ t b₂ : ℝ} (hγ : 0 < γ) (ht : tGel γ < t)
    (hbb : HasDerivAt (deriv (y2 γ)) b₂ t) :
    HasDerivAt (deriv (F γ))
      ((b₂ * (1 - γ * t) + deriv (y2 γ) t * (-γ)) + deriv (y2 γ) t * (-γ)) t := by
  have hb := (db hγ ht).differentiableAt.hasDerivAt
  have h := ((hbb.fun_mul (dlinear γ t)).fun_add (hb.mul_const (-γ))).const_add (-1)
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs using (dF hγ hs).deriv

/-- At a double zero of the numerator only the term R F'' survives. -/
private theorem ddda {γ t z : ℝ} (hγ : 0 < γ) (ht : tGel γ < t)
    (hf : F γ t = 0) (hf' : HasDerivAt (F γ) 0 t)
    (hf'' : HasDerivAt (deriv (F γ)) z t) :
    HasDerivAt (deriv (deriv (y1 γ))) (R γ t * z) t := by
  obtain ⟨hr, hr'⟩ := regular_R hγ ht
  have h := (hr'.hasDerivAt.fun_mul hf').fun_add (hr.hasDerivAt.fun_mul hf'')
  simp only [hf, hf'.deriv, mul_zero, zero_add, add_zero] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs using (dda hγ hs).deriv

/-- Algebra at a stationary point in the critical parametrization.
Here b is the second coordinate and v is its time derivative. -/
private theorem critical_eval {u t γ b v : ℝ} (hu : 4 < u) (ht : 0 < t)
    (htp : t = tParam u) (hp : γ * t = u)
    (hf : 1 - t + b * (1 - γ * t) = 0) (hv : v = b * (t⁻¹ - γ)) :
    -1 + (v * (1 - γ * t) + b * (-γ)) = 0 ∧
    v * (t⁻¹ - γ) + b * (-(t ^ 2)⁻¹) = (t ^ 2)⁻¹ ∧
    ((t ^ 2)⁻¹ * (1 - γ * t) + v * (-γ)) + v * (-γ) =
      -((u - 1) * (u - 4)) / ((u - 2) * t ^ 2) := by
  have hu0 : 0 < u := by linarith
  have hu2 : 0 < u - 2 := by linarith
  have htpoly : t * (u * (u - 2)) = u ^ 2 - 3 * u + 1 :=
    (eq_div_iff (mul_pos hu0 hu2).ne').mp htp
  rw [hp] at hf
  have hb : b = 1 / (u * (u - 2)) := by
    apply mul_right_cancel₀ (show 1 - u ≠ 0 by linarith)
    calc
      b * (1 - u) = t - 1 := by linarith only [hf]
      _ = 1 / (u * (u - 2)) * (1 - u) := by
        rw [htp]
        unfold tParam
        field_simp [hu0.ne', hu2.ne']
        ring
  have hg : γ = u / t := (eq_div_iff ht.ne').mpr hp
  rw [hp, hv, hg, hb]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [ht.ne', hu0.ne', hu2.ne']
    linarith only [htpoly]
  · field_simp [ht.ne', hu0.ne', hu2.ne']
    ring
  · field_simp [ht.ne', hu0.ne', hu2.ne']
    ring

/-- Exact signed third derivative after substitution of the critical parameter. -/
private theorem critical_jet {u γ t : ℝ} (hu : 4 < u) (hγ : 0 < γ)
    (ht : tGel γ < t) (htp : t = tParam u) (hp : γ * t = u)
    (ha : HasDerivAt (y1 γ) 0 t) :
    HasDerivAt (deriv (y1 γ)) 0 t ∧
    HasDerivAt (deriv (deriv (y1 γ)))
      (R γ t * (-((u - 1) * (u - 4)) / ((u - 2) * t ^ 2))) t := by
  have ht0 := ((gt_tGel_iff hγ).mp ht).1
  have hr : 0 < R γ t := div_pos (y1_pos hγ ht) (denom_pos hγ ht)
  have hf : F γ t = 0 := (mul_eq_zero.mp ((da hγ ht).unique ha)).resolve_left hr.ne'
  have hv := db_eq hγ ht
  rw [ha.deriv, add_zero] at hv
  obtain ⟨h1, h2, h3⟩ := critical_eval hu ht0 htp hp hf hv
  have hf' := dF hγ ht
  rw [h1] at hf'
  have haa := dda hγ ht
  rw [hf, hf'.deriv, mul_zero, mul_zero, zero_add] at haa
  have hbb := ddb hγ ht ha haa
  rw [h2] at hbb
  have hf'' := ddF hγ ht hbb
  rw [h3] at hf''
  exact ⟨haa, ddda hγ ht hf hf' hf''⟩

theorem lambert_critical_derivatives_impl :
    (∃! u, criticalRoot u) ∧
    ∀ u, criticalRoot u →
      let T := (u ^ 2 - 3 * u + 1) / (u * (u - 2))
      let γ := u / T
      0 < γ ∧ 1 / Real.sqrt γ < T ∧
      (∀ t : ℝ, 1 / Real.sqrt γ < t →
        DifferentiableAt ℝ (y1 γ) t ∧
        DifferentiableAt ℝ (deriv (y1 γ)) t ∧
        DifferentiableAt ℝ (deriv (deriv (y1 γ))) t) ∧
      HasDerivAt (y1 γ) 0 T ∧ HasDerivAt (deriv (y1 γ)) 0 T ∧
      ∃ d : ℝ, d < 0 ∧ HasDerivAt (deriv (deriv (y1 γ))) d T := by
  obtain ⟨h4, h5, he, huniq⟩ := uCrit_spec
  have heq : ∀ u, criticalRoot u → u = uCrit :=
    fun u hu => huniq u hu.1.le (sub_eq_zero.mpr hu.2.2)
  refine ⟨⟨uCrit, ⟨h4, h5, sub_eq_zero.mp he⟩, heq⟩, ?_⟩
  intro u hu
  have hu' := heq u hu
  subst u
  have hγ : 0 < gammaCrit := by linarith [gammaCrit_bounds.1]
  have ht := tCrit_bounds.1
  have ht0 := ((gt_tGel_iff hγ).mp ht).1
  have hp : gammaCrit * tCrit = uCrit := (tParam_bounds (by linarith : 3 < uCrit)).2.2
  have hratio : uCrit / ((uCrit ^ 2 - 3 * uCrit + 1) / (uCrit * (uCrit - 2))) =
      gammaCrit := (div_eq_iff ht0.ne').mpr hp.symm
  dsimp only
  rw [hratio]
  have ha : HasDerivAt (y1 gammaCrit) 0 tCrit := by
    have h := hasDerivAt_y1 hγ ht
    rw [theorem2_regime1_critical.1] at h
    exact h
  obtain ⟨haa, haaa⟩ := critical_jet h4 hγ ht rfl hp ha
  refine ⟨hγ, ht, fun _ hs => regular_a hγ hs, ha, haa, _, ?_, haaa⟩
  have hr : 0 < R gammaCrit tCrit := div_pos (y1_pos hγ ht) (denom_pos hγ ht)
  apply mul_neg_of_pos_of_neg hr
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos (by linarith) (sub_pos.mpr h4)))
    (mul_pos (by linarith) (sq_pos_of_pos ht0))

end LambertCritical
