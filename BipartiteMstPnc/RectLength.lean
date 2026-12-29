module

public import BipartiteMstPnc.RectBasic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section
noncomputable section
open BipartiteMST MeasureTheory
open scoped Classical ENNReal
namespace Rect

section Threshold
variable {E : Type} [Fintype E]

private def threshold (w : E → ℝ) (t : ℝ) : E → Bool :=
  fun e => decide (w e ≤ t)

omit [Fintype E] in
private theorem measurable_threshold :
    Measurable (Function.uncurry (threshold (E := E))) := by
  refine Measurable.of_eval fun e => measurable_to_bool ?_
  simp only [Set.preimage, Function.uncurry, threshold, Set.mem_singleton_iff, decide_eq_true_eq]
  exact measurableSet_le ((measurable_pi_apply e).comp measurable_fst) measurable_snd

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]
  (hcdf : ∀ t : ℝ, 0 ≤ t → μ.real (Set.Iic t) = 1 - Real.exp (-t))

include hcdf

/-- Each fixed configuration specifies one interval in every weight coordinate. -/
private theorem threshold_flow (f : (E → Bool) → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    flow f t = ∑ S, (Measure.pi (fun _ : E => μ)).real {w | threshold w t = S} * f S := by
  refine Finset.sum_congr rfl fun S _ => congrArg (· * f S) ?_
  have hset : {w | threshold w t = S} =
      Set.univ.pi (fun e => if S e then Set.Iic t else (Set.Iic t)ᶜ) := by
    ext w
    simp only [Set.mem_ofPred_eq, funext_iff, Set.mem_pi, Set.mem_univ, true_implies]
    refine forall_congr' fun e => ?_
    cases h : S e <;> simp [threshold]
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  change _ = μ.real (if S e then Set.Iic t else (Set.Iic t)ᶜ)
  split
  · exact (hcdf t ht).symm
  · rw [probReal_compl_eq_one_sub measurableSet_Iic, hcdf t ht, sub_sub_cancel]

/-- Tonelli's theorem reduces the integrated statistic to the finite Boolean law. -/
theorem mean_threshold (f : (E → Bool) → ℝ) (hf : ∀ S, 0 ≤ f S)
    (hint : IntegrableOn (flow f) (Set.Ioi 0)) :
    (∫⁻ w, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (f (fun e => decide (w e ≤ t)))
        ∂volume ∂(Measure.pi (fun _ : E => μ))) = ENNReal.ofReal (value f) := by
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] flow f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 ≤ flow f t
    rw [threshold_flow μ hcdf f t (le_of_lt ht)]
    exact Finset.sum_nonneg fun S _ => mul_nonneg measureReal_nonneg (hf S)
  have hm := measurable_of_finite (fun S => ENNReal.ofReal (f S))
  change (∫⁻ w, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (f (threshold w t))
      ∂volume ∂(Measure.pi (fun _ : E => μ))) = _
  have hmeas : Measurable (Function.uncurry (fun w t => ENNReal.ofReal (f (threshold w t)))) :=
    hm.comp measurable_threshold
  rw [value, ofReal_integral_eq_lintegral_ofReal hint hn,
    lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hg : Measurable (fun w : E → ℝ => threshold w t) :=
    measurable_threshold.of_uncurry_right
  rw [← lintegral_map hm hg, lintegral_fintype, threshold_flow μ hcdf f t (le_of_lt ht),
    ENNReal.ofReal_sum_of_nonneg (fun S _ => mul_nonneg measureReal_nonneg (hf S))]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Measure.map_apply hg (measurableSet_singleton S), ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal, mul_comm]
  rfl

end Threshold

/-- A single weight contributes the measure of the threshold interval below it. -/
private theorem layer_sum {E : Type} (w : E → ℝ) (T : Finset E) :
    (∑ e ∈ T, ENNReal.ofReal (w e)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((T.filter fun e => t < w e).card : ℝ) := by
  let g := fun e => (Set.Iio (w e)).indicator (fun _ => (1 : ℝ≥0∞))
  have hm (e : E) : Measurable (g e) := measurable_const.indicator measurableSet_Iio
  calc
    _ = ∑ e ∈ T, ∫⁻ t in Set.Ioi (0 : ℝ), g e t := by
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [g]
      rw [setLIntegral_indicator measurableSet_Iio, Set.inter_comm,
        Set.Ioi_inter_Iio, setLIntegral_one, Real.volume_Ioo, sub_zero]
    _ = _ := by
      rw [← lintegral_finsetSum T (f := g) (fun e _ => hm e)]
      refine lintegral_congr fun t => ?_
      simp [g, Set.indicator]

variable {A B : Type} [Fintype A] [Fintype B]

/-- At each threshold, count the still-heavier edges of the unique minimizing tree. -/
private theorem path_length (w : A × B → ℝ) (hu : ∃! T, isMinimumTree w T)
    (hk : ∀ T, isMinimumTree w T → ∀ t : ℝ,
      ((T.filter fun e => t < w e).card : ℝ) = K (fun e => decide (w e ≤ t))) :
    (∑ T, if isMinimumTree w T then ∑ e ∈ T, ENNReal.ofReal (w e) else 0) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (K (fun e => decide (w e ≤ t))) := by
  obtain ⟨T, hT, huniq⟩ := hu
  rw [Finset.sum_eq_single_of_mem T (Finset.mem_univ _), ite_eq_left hT, layer_sum w T]
  · exact lintegral_congr fun t => congrArg ENNReal.ofReal (hk T hT t)
  · exact fun S _ hS => ite_eq_right (fun h => hS (huniq S h))

/-- Expected minimum tree length under independent rate-one exponential weights. -/
theorem mean_length [Nonempty A] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcdf : ∀ t : ℝ, 0 ≤ t → μ.real (Set.Iic t) = 1 - Real.exp (-t))
    (hint : IntegrableOn (flow (K (A := A) (B := B))) (Set.Ioi 0))
    (hp : ∀ᵐ w ∂(Measure.pi (fun _ : A × B => μ)), (∃! T, isMinimumTree w T) ∧
      ∀ T, isMinimumTree w T → ∀ t : ℝ,
        ((T.filter fun e => t < w e).card : ℝ) = K (fun e => decide (w e ≤ t))) :
    (∫⁻ w, ∑ T, if isMinimumTree w T then ∑ e ∈ T, ENNReal.ofReal (w e)
      else 0 ∂(Measure.pi (fun _ : A × B => μ))) = ENNReal.ofReal (value (K (A := A) (B := B))) := by
  have hK (S : Graph A B) : 0 ≤ K S := by
    obtain ⟨i⟩ := ‹Nonempty A›
    have hc : 1 ≤ (rectParts S).card := Finset.card_pos.mpr ⟨_, comp_mem S (.inl i)⟩
    exact sub_nonneg.mpr (by exact_mod_cast hc)
  refine Eq.trans ?_ (mean_threshold μ hcdf K hK hint)
  exact lintegral_congr_ae (hp.mono fun w h => path_length w h.1 h.2)

/-- Integrated expected imbalance also agrees with the percolation integral. -/
theorem mean_imbalance (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcdf : ∀ t : ℝ, 0 ≤ t → μ.real (Set.Iic t) = 1 - Real.exp (-t))
    (hint : IntegrableOn (flow (W (A := A) (B := B))) (Set.Ioi 0)) :
    (∫⁻ w, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (W (fun e => decide (w e ≤ t)))
      ∂volume ∂(Measure.pi (fun _ : A × B => μ))) = ENNReal.ofReal (value (W (A := A) (B := B))) :=
  mean_threshold μ hcdf W (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hint

end Rect
