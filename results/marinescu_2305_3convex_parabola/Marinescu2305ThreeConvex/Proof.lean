module

public import Marinescu2305ThreeConvex.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Algebra.Order.UpperLower
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open scoped Topology

namespace Marinescu2305ThreeConvex

/-- Lemma 1 (Midpoint slope inequality): if `f` admits tight tangent parabolas on an interval `I`,
then for all `a < b` in `interior I`, `f' ((a + b) / 2) ≤ (f b - f a) / (b - a)`. -/
private lemma midpoint_slope_le
    {I : Set ℝ} (hI : I.OrdConnected) {f f' : ℝ → ℝ}
    (htp : HasTightTangentParabolas I f f')
    {a b : ℝ} (ha : a ∈ interior I) (hb : b ∈ interior I) (hab : a < b) :
    f' ((a + b) / 2) ≤ (f b - f a) / (b - a) := by
  let m : ℝ := (a + b) / 2
  have hm : m ∈ interior I := hI.interior.out ha hb ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  obtain ⟨c, hle, hge⟩ := htp m hm
  have h1 := hle a (interior_subset ha) (by dsimp [m]; linarith)
  have h2 := hge b (interior_subset hb) (by dsimp [m]; linarith)
  have hsq : (a - m) ^ 2 = (b - m) ^ 2 := by dsimp [m]; ring
  have hlin : f' m * (b - a) ≤ f b - f a := by
    have hsub : f' m * (b - m) - f' m * (a - m) = f' m * (b - a) := by ring
    rw [hsq] at h1
    linarith
  exact (le_div_iff₀ (sub_pos.mpr hab)).mpr hlin

/-- Lemma 2 (Upper semicontinuity of `f'`): under tight tangent parabolas on an interval `I`,
the derivative `f'` is upper semicontinuous on `interior I`. -/
private lemma upperSemicontinuousOn_deriv
    {I : Set ℝ} (hI : I.OrdConnected) {f f' : ℝ → ℝ}
    (hf' : ∀ a ∈ interior I, HasDerivAt f (f' a) a)
    (htp : HasTightTangentParabolas I f f') :
    UpperSemicontinuousOn f' (interior I) := by
  intro x hx b hxb
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • (f (x + t) - f x) < b :=
    (hf' x hx).tendsto_slope_zero.eventually (gt_mem_nhds hxb)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  let δ : ℝ := min (r / 2) r₁ / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt_r1 : δ < r₁ := by dsimp [δ]; linarith [min_le_right (r / 2) r₁]
  have h2δ_lt_r : 2 * δ < r := by dsimp [δ]; linarith [min_le_left (r / 2) r₁]
  have hpos_dist : dist δ (0 : ℝ) < r₁ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ_pos]
    exact hδ_lt_r1
  have hneg_dist : dist (-δ) (0 : ℝ) < r₁ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
    exact hδ_lt_r1
  have hpos : (f (x + δ) - f x) / δ < b := by
    have h := hr₁ hpos_dist hδ_pos.ne'
    rwa [smul_eq_mul, inv_mul_eq_div] at h
  have hneg : (f (x - δ) - f x) / (-δ) < b := by
    have h := hr₁ hneg_dist (neg_ne_zero.mpr hδ_pos.ne')
    rwa [smul_eq_mul, inv_mul_eq_div, ← sub_eq_add_neg] at h
  let g : ℝ → ℝ := fun y => (f (y + δ) - f (y - δ)) / (2 * δ)
  have hgx : g x < b := by
    have havg : g x = ((f (x + δ) - f x) / δ + (f (x - δ) - f x) / (-δ)) / 2 := by
      have hδ0 : δ ≠ 0 := hδ_pos.ne'
      simp only [g]
      field_simp
      ring
    linarith
  have hx_add : x + δ ∈ interior I := by
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
    linarith
  have hx_sub : x - δ ∈ interior I := by
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
    linarith
  have hg_cont : ContinuousAt g x := by
    have hc1 : ContinuousAt (fun y => f (y + δ)) x :=
      ContinuousAt.comp (g := f) (f := fun y => y + δ) (hf' (x + δ) hx_add).continuousAt
        (continuousAt_id.add continuousAt_const)
    have hc2 : ContinuousAt (fun y => f (y - δ)) x :=
      ContinuousAt.comp (g := f) (f := fun y => y - δ) (hf' (x - δ) hx_sub).continuousAt
        (continuousAt_id.sub continuousAt_const)
    exact (hc1.sub hc2).div_const (2 * δ)
  have hball : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x δ := Metric.ball_mem_nhds x hδ_pos
  have hlt : ∀ᶠ y in 𝓝 x, g y < b := hg_cont.eventually (gt_mem_nhds hgx)
  refine ((hball.and hlt).mono fun y hy => ?_).filter_mono nhdsWithin_le_nhds
  rcases hy with ⟨hy_ball, hy_lt⟩
  have hy_abs : |y - x| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at hy_ball
  have hy_sub : y - δ ∈ interior I := by
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq]
    have htri : |(y - δ) - x| ≤ |y - x| + |-δ| := by
      have heq : (y - δ) - x = (y - x) + (-δ) := by ring
      rw [heq]
      exact abs_add_le _ _
    rw [abs_neg, abs_of_pos hδ_pos] at htri
    linarith
  have hy_add : y + δ ∈ interior I := by
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq]
    have htri : |(y + δ) - x| ≤ |y - x| + |δ| := by
      have heq : (y + δ) - x = (y - x) + δ := by ring
      rw [heq]
      exact abs_add_le _ _
    rw [abs_of_pos hδ_pos] at htri
    linarith
  have hmid := midpoint_slope_le hI htp hy_sub hy_add (by linarith)
  have harg : ((y - δ) + (y + δ)) / 2 = y := by ring
  have hden : (y + δ) - (y - δ) = 2 * δ := by ring
  rw [harg, hden] at hmid
  exact lt_of_le_of_lt hmid hy_lt

/-- Chord bound for Lemma 3: for `u < v` in `interior I` and `w ∈ [u, v]`,
`f' w ≤ f' u + ((f' v - f' u) / (v - u)) * (w - u)`. -/
private lemma deriv_le_chord
    {I : Set ℝ} (hI : I.OrdConnected) {f f' : ℝ → ℝ}
    (hf' : ∀ a ∈ interior I, HasDerivAt f (f' a) a)
    (htp : HasTightTangentParabolas I f f')
    {u v : ℝ} (hu : u ∈ interior I) (hv : v ∈ interior I) (huv : u < v) :
    ∀ w ∈ Set.Icc u v, f' w ≤ f' u + ((f' v - f' u) / (v - u)) * (w - u) := by
  set k := (f' v - f' u) / (v - u)
  let Q : ℝ → ℝ := fun x => f' u * (x - u) + (k / 2) * (x - u) ^ 2
  let Q' : ℝ → ℝ := fun x => f' u + k * (x - u)
  let H : ℝ → ℝ := fun x => f x - Q x
  let H' : ℝ → ℝ := fun x => f' x - Q' x
  have hQ_deriv : ∀ x : ℝ, HasDerivAt Q (Q' x) x := by
    intro x
    have hx : HasDerivAt (fun t : ℝ => t - u) 1 x := (hasDerivAt_id x).sub_const u
    have h1 : HasDerivAt (fun t : ℝ => f' u * (t - u)) (f' u * 1) x := hx.const_mul (f' u)
    have hsq : HasDerivAt (fun t : ℝ => (t - u) ^ 2) ((2 : ℕ) * (x - u) ^ (2 - 1) * 1) x :=
      hx.pow 2
    have h2 : HasDerivAt (fun t : ℝ => (k / 2) * (t - u) ^ 2)
        ((k / 2) * ((2 : ℕ) * (x - u) ^ (2 - 1) * 1)) x := hsq.const_mul (k / 2)
    convert h1.add h2 using 1
    simp only [Q']
    norm_num
    ring
  have hH_deriv : ∀ x ∈ interior I, HasDerivAt H (H' x) x :=
    fun x hx => (hf' x hx).sub (hQ_deriv x)
  have hH'u : H' u = 0 := by simp [H', Q']
  have hH'v : H' v = 0 := by
    have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
    simp only [H', Q', k]
    field_simp
    ring
  have hH_mid : ∀ {a b : ℝ}, a ∈ interior I → b ∈ interior I → a < b →
      H' ((a + b) / 2) ≤ (H b - H a) / (b - a) := by
    intro a b ha hb hab
    have hf_mid := midpoint_slope_le hI htp ha hb hab
    have hQ_mid : (Q b - Q a) / (b - a) = Q' ((a + b) / 2) := by
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      simp only [Q, Q']
      field_simp
      ring
    have hH_eq : (H b - H a) / (b - a) = (f b - f a) / (b - a) - (Q b - Q a) / (b - a) := by
      simp only [H]
      ring
    rw [hH_eq, hQ_mid]
    simp only [H']
    linarith
  have huv_sub : Set.Icc u v ⊆ interior I := hI.interior.out hu hv
  have hH'_usc : UpperSemicontinuousOn H' (Set.Icc u v) := by
    have hf'_usc : UpperSemicontinuousOn f' (Set.Icc u v) :=
      fun x hx y hy =>
        ((upperSemicontinuousOn_deriv hI hf' htp) x (huv_sub hx) y hy).filter_mono
          (nhdsWithin_mono x huv_sub)
    have hQ'_cont : Continuous (fun x => -Q' x) :=
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).neg
    have hadd : UpperSemicontinuousOn (fun x => f' x + (-Q' x)) (Set.Icc u v) :=
      hf'_usc.add hQ'_cont.continuousOn.upperSemicontinuousOn
    have heq : H' = fun x => f' x + (-Q' x) := by ext x; simp [H', sub_eq_add_neg]
    rwa [heq]
  intro w hw
  by_contra hlt
  have hlt' : f' u + (f' v - f' u) / (v - u) * (w - u) < f' w := lt_of_not_ge hlt
  have hH'w_pos : 0 < H' w := sub_pos.mpr hlt'
  have hIcc_ne : (Set.Icc u v).Nonempty := ⟨u, Set.left_mem_Icc.mpr huv.le⟩
  obtain ⟨z, hz, hmax⟩ := hH'_usc.exists_isMaxOn hIcc_ne isCompact_Icc
  set M := H' z
  have hM_pos : 0 < M := lt_of_lt_of_le hH'w_pos (hmax hw)
  set S : Set ℝ := Set.Icc u v ∩ H' ⁻¹' Set.Ici M
  have hS_compact : IsCompact S := hH'_usc.isCompact_inter_preimage_Ici isCompact_Icc M
  have hS_ne : S.Nonempty := ⟨z, hz, le_rfl⟩
  obtain ⟨x₀, hx₀S, hx₀_min⟩ := hS_compact.exists_isMinOn hS_ne continuousOn_id
  have hx₀_Icc : x₀ ∈ Set.Icc u v := hx₀S.1
  have hx₀_eq : H' x₀ = M := le_antisymm (hmax hx₀_Icc) hx₀S.2
  have hu_lt : u < x₀ := by
    refine lt_of_le_of_ne hx₀_Icc.1 ?_
    intro h
    rw [← h, hH'u] at hx₀_eq
    linarith
  have hx₀_lt : x₀ < v := by
    refine lt_of_le_of_ne hx₀_Icc.2 ?_
    intro h
    rw [h, hH'v] at hx₀_eq
    linarith
  set h := min (x₀ - u) (v - x₀)
  have hh_pos : 0 < h := lt_min (sub_pos.mpr hu_lt) (sub_pos.mpr hx₀_lt)
  have hu_le : u ≤ x₀ - h := by linarith [min_le_left (x₀ - u) (v - x₀)]
  have hv_ge : x₀ + h ≤ v := by linarith [min_le_right (x₀ - u) (v - x₀)]
  have hH_cont_left : ContinuousOn H (Set.Icc (x₀ - h) x₀) := fun x hx =>
    (hH_deriv x (huv_sub ⟨le_trans hu_le hx.1, le_trans hx.2 hx₀_Icc.2⟩)).continuousAt.continuousWithinAt
  have hH_cont_right : ContinuousOn H (Set.Icc x₀ (x₀ + h)) := fun x hx =>
    (hH_deriv x (huv_sub ⟨le_trans hx₀_Icc.1 hx.1, le_trans hx.2 hv_ge⟩)).continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope H H' (by linarith) hH_cont_left
    fun x hx => hH_deriv x (huv_sub ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope H H' (by linarith) hH_cont_right
    fun x hx => hH_deriv x (huv_sub ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hξ₁_Icc : ξ₁ ∈ Set.Icc u v := ⟨by linarith [hξ₁.1], by linarith [hξ₁.2]⟩
  have hξ₂_Icc : ξ₂ ∈ Set.Icc u v := ⟨by linarith [hξ₂.1], by linarith [hξ₂.2]⟩
  have hξ₁_lt : H' ξ₁ < M := by
    by_contra hge
    have hge' : M ≤ H' ξ₁ := le_of_not_gt hge
    have hmem : ξ₁ ∈ S := ⟨hξ₁_Icc, hge'⟩
    have hle : x₀ ≤ ξ₁ := hx₀_min hmem
    linarith [hξ₁.2]
  have hξ₂_le : H' ξ₂ ≤ M := hmax hξ₂_Icc
  have h1 : H x₀ - H (x₀ - h) = H' ξ₁ * h := by
    have hden : x₀ - (x₀ - h) = h := by ring
    rw [hden, eq_div_iff hh_pos.ne'] at hslope₁
    linarith
  have h2 : H (x₀ + h) - H x₀ = H' ξ₂ * h := by
    have hden : (x₀ + h) - x₀ = h := by ring
    rw [hden, eq_div_iff hh_pos.ne'] at hslope₂
    linarith
  have havg : (H (x₀ + h) - H (x₀ - h)) / ((x₀ + h) - (x₀ - h)) = (H' ξ₁ + H' ξ₂) / 2 := by
    have hnum : H (x₀ + h) - H (x₀ - h) = (H' ξ₁ + H' ξ₂) * h := by linarith
    have hden : (x₀ + h) - (x₀ - h) = 2 * h := by ring
    have hh0 : h ≠ 0 := hh_pos.ne'
    rw [hnum, hden]
    field_simp
  have hmid := hH_mid (huv_sub ⟨hu_le, by linarith⟩) (huv_sub ⟨by linarith, hv_ge⟩) (by linarith)
  have harg : ((x₀ - h) + (x₀ + h)) / 2 = x₀ := by ring
  rw [harg, hx₀_eq, havg] at hmid
  linarith

/-- Implementation of `marinescu_2305_deriv_convex`: under tight tangent parabolas on an interval
`I`, the derivative `f'` is convex on `interior I`. -/
theorem marinescu_2305_deriv_convex_impl
    (I : Set ℝ) (hI : I.OrdConnected) (f f' : ℝ → ℝ)
    (hf' : ∀ a ∈ interior I, HasDerivAt f (f' a) a)
    (htp : HasTightTangentParabolas I f f') :
    ConvexOn ℝ (interior I) f' := by
  refine ⟨hI.interior.convex, ?_⟩
  intro u hu v hv a b ha hb hab
  simp only [smul_eq_mul]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have ha_eq : a = 1 - b := by linarith
    have hw : a * u + b * v ∈ Set.Icc u v := by
      rw [ha_eq]
      exact ⟨by nlinarith, by nlinarith⟩
    have hle := deriv_le_chord hI hf' htp hu hv huv (a * u + b * v) hw
    have hrhs : f' u + (f' v - f' u) / (v - u) * (a * u + b * v - u) = a * f' u + b * f' v := by
      have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
      rw [ha_eq]
      field_simp
      ring
    linarith
  · have h1 : a * u + b * u = u := by linear_combination u * hab
    have h2 : a * f' u + b * f' u = f' u := by linear_combination f' u * hab
    rw [h1, h2]
  · have hb_eq : b = 1 - a := by linarith
    have hw : a * u + b * v ∈ Set.Icc v u := by
      rw [hb_eq]
      exact ⟨by nlinarith, by nlinarith⟩
    have hle := deriv_le_chord hI hf' htp hv hu hvu (a * u + b * v) hw
    have hrhs : f' v + (f' u - f' v) / (u - v) * (a * u + b * v - v) = a * f' u + b * f' v := by
      have huv' : u - v ≠ 0 := sub_ne_zero.mpr hvu.ne'
      rw [hb_eq]
      field_simp
      ring
    linarith

/-- Implementation of `marinescu_2305_tight_tangent_parabola_three_convex`: Lemma 4 via the
Newton cubic interpolant, Rolle's theorem on `[x₀, x₁]`, `[x₁, x₂]`, `[x₂, x₃]`, and convexity
of `f'` on `interior I`. -/
theorem marinescu_2305_tight_tangent_parabola_three_convex_impl
    (I : Set ℝ) (hI : I.OrdConnected) (f f' : ℝ → ℝ)
    (hf : ContinuousOn f I)
    (hf' : ∀ a ∈ interior I, HasDerivAt f (f' a) a)
    (htp : HasTightTangentParabolas I f f') :
    ∀ x₀ x₁ x₂ x₃ : ℝ, x₀ ∈ I → x₁ ∈ I → x₂ ∈ I → x₃ ∈ I →
      x₀ < x₁ → x₁ < x₂ → x₂ < x₃ → 0 ≤ dividedDiff3 f x₀ x₁ x₂ x₃ := by
  have hconv := marinescu_2305_deriv_convex_impl I hI f f' hf' htp
  intro x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ h01 h12 h23
  have h10 : x₁ - x₀ ≠ 0 := by linarith
  have h21 : x₂ - x₁ ≠ 0 := by linarith
  have h32 : x₃ - x₂ ≠ 0 := by linarith
  have h20 : x₂ - x₀ ≠ 0 := by linarith
  have h31 : x₃ - x₁ ≠ 0 := by linarith
  have h30 : x₃ - x₀ ≠ 0 := by linarith
  let d1 : ℝ → ℝ → ℝ := fun a b => (f b - f a) / (b - a)
  let d2 : ℝ → ℝ → ℝ → ℝ := fun a b c => (d1 b c - d1 a b) / (c - a)
  set A := dividedDiff3 f x₀ x₁ x₂ x₃
  let P : ℝ → ℝ := fun x =>
    f x₀ + d1 x₀ x₁ * (x - x₀) + d2 x₀ x₁ x₂ * ((x - x₀) * (x - x₁)) +
      A * (((x - x₀) * (x - x₁)) * (x - x₂))
  let P' : ℝ → ℝ := fun x =>
    d1 x₀ x₁ + d2 x₀ x₁ x₂ * ((x - x₁) + (x - x₀)) +
      A * (((x - x₁) + (x - x₀)) * (x - x₂) + (x - x₀) * (x - x₁))
  have hP_deriv : ∀ x : ℝ, HasDerivAt P (P' x) x := by
    intro x
    have h0 : HasDerivAt (fun t : ℝ => t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
    have h1 : HasDerivAt (fun t : ℝ => t - x₁) 1 x := (hasDerivAt_id x).sub_const x₁
    have h2 : HasDerivAt (fun t : ℝ => t - x₂) 1 x := (hasDerivAt_id x).sub_const x₂
    have h01_d : HasDerivAt (fun t : ℝ => (t - x₀) * (t - x₁))
        (1 * (x - x₁) + (x - x₀) * 1) x := h0.mul h1
    have h012_d : HasDerivAt (fun t : ℝ => ((t - x₀) * (t - x₁)) * (t - x₂))
        ((1 * (x - x₁) + (x - x₀) * 1) * (x - x₂) + ((x - x₀) * (x - x₁)) * 1) x :=
      h01_d.mul h2
    have hsum := (((hasDerivAt_const x (f x₀)).add (h0.const_mul (d1 x₀ x₁))).add
      (h01_d.const_mul (d2 x₀ x₁ x₂))).add (h012_d.const_mul A)
    convert hsum using 1
    simp only [P']
    ring
  have hP_cont : Continuous P := continuous_iff_continuousAt.mpr fun x => (hP_deriv x).continuousAt
  let R : ℝ → ℝ := fun x => f x - P x
  let R' : ℝ → ℝ := fun x => f' x - P' x
  have hR0 : R x₀ = 0 := by simp [R, P]
  have hR1 : R x₁ = 0 := by
    simp only [R, P, d1]
    field_simp
    ring
  have hR2 : R x₂ = 0 := by
    simp only [R, P, d1, d2]
    field_simp
    ring
  have hR3 : R x₃ = 0 := by
    simp only [R, P, A, dividedDiff3, d1, d2]
    field_simp
    ring
  have hrolle : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a < b → R a = 0 → R b = 0 →
      ∃ y ∈ Set.Ioo a b, y ∈ interior I ∧ f' y = P' y := by
    intro a b ha hb hab hRa hRb
    have hIcc_sub : Set.Icc a b ⊆ I := hI.out ha hb
    have hIoo_sub : Set.Ioo a b ⊆ interior I :=
      interior_maximal (Set.Ioo_subset_Icc_self.trans hIcc_sub) isOpen_Ioo
    have hR_cont : ContinuousOn R (Set.Icc a b) :=
      (hf.mono hIcc_sub).sub hP_cont.continuousOn
    have hR_deriv : ∀ y ∈ Set.Ioo a b, HasDerivAt R (R' y) y :=
      fun y hy => (hf' y (hIoo_sub hy)).sub (hP_deriv y)
    obtain ⟨y, hy, hR'y⟩ := exists_hasDerivAt_eq_zero hab hR_cont (by rw [hRa, hRb]) hR_deriv
    exact ⟨y, hy, hIoo_sub hy, sub_eq_zero.mp hR'y⟩
  obtain ⟨y₁, hy₁, hy₁_int, hfy₁⟩ := hrolle hx₀ hx₁ h01 hR0 hR1
  obtain ⟨y₂, hy₂, hy₂_int, hfy₂⟩ := hrolle hx₁ hx₂ h12 hR1 hR2
  obtain ⟨y₃, hy₃, hy₃_int, hfy₃⟩ := hrolle hx₂ hx₃ h23 hR2 hR3
  have hy12 : y₁ < y₂ := lt_trans hy₁.2 hy₂.1
  have hy23 : y₂ < y₃ := lt_trans hy₂.2 hy₃.1
  have hy13 : y₁ < y₃ := lt_trans hy12 hy23
  have hy31_ne : y₃ - y₁ ≠ 0 := sub_ne_zero.mpr hy13.ne'
  set α := (y₃ - y₂) / (y₃ - y₁)
  set β := (y₂ - y₁) / (y₃ - y₁)
  have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
  have hαβ : α + β = 1 := by
    simp only [α, β]
    field_simp
    ring
  have hcomb : α * y₁ + β * y₃ = y₂ := by
    simp only [α, β]
    field_simp
    ring
  have hineq := hconv.2 hy₁_int hy₃_int hα hβ hαβ
  simp only [smul_eq_mul] at hineq
  rw [hcomb, hfy₁, hfy₂, hfy₃] at hineq
  have hgap : α * P' y₁ + β * P' y₃ - P' y₂ = 3 * A * (y₂ - y₁) * (y₃ - y₂) := by
    simp only [α, β, P']
    field_simp
    ring
  have hprod_pos : 0 < (y₂ - y₁) * (y₃ - y₂) := mul_pos (sub_pos.mpr hy12) (sub_pos.mpr hy23)
  have h3A_nonneg : 0 ≤ 3 * A * ((y₂ - y₁) * (y₃ - y₂)) := by linarith
  by_contra hA_neg
  have hA_lt : A < 0 := lt_of_not_ge hA_neg
  have : 3 * A * ((y₂ - y₁) * (y₃ - y₂)) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hprod_pos
  linarith

end Marinescu2305ThreeConvex
