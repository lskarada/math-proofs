module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory

namespace WeightLaw

variable {E : Type} [Fintype E]

/-- Pairwise equality tests make the event of distinct weights measurable. -/
theorem measurable_injective : MeasurableSet {w : E → ℝ | Function.Injective w} := by
  change MeasurableSet {w : E → ℝ | ∀ i j, w i = w j → i = j}
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).imp
    (MeasurableSet.const (i = j))

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Relabeling the coordinates preserves the product law. -/
theorem perm (σ : Equiv.Perm E) :
    MeasurePreserving (fun w : E → ℝ => w ∘ σ)
      (Measure.pi (fun _ : E => μ)) (Measure.pi (fun _ : E => μ)) :=
  MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ : E => ℝ) σ)
    (measurePreserving_piCongrLeft (fun _ : E => μ) σ)

/-- Independent draws from an atomless law are almost surely pairwise distinct. -/
theorem ae_injective [NoAtoms μ] :
    ∀ᵐ w ∂(Measure.pi (fun _ : E => μ)), Function.Injective w := by
  have : NullSingletonClass μ := by
    refine ⟨fun x => ?_⟩
    by_contra hx
    exact ‹NoAtoms μ›.not_isAtom {x} (Measure.isAtom_singleton_iff.mpr (pos_iff_ne_zero.mpr hx))
  have hne : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    exact ae_of_all _ fun x => (μ.ae_ne x).mono fun _ h => h.symm
  have hind : ProbabilityTheory.iIndepFun (fun i : E => Function.eval (β := fun _ => ℝ) i)
      (Measure.pi (fun _ : E => μ)) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : E => μ) (X := fun _ => @id ℝ)
      (fun _ => aemeasurable_id)
  change ∀ᵐ w ∂(Measure.pi (fun _ : E => μ)), ∀ i j, w i = w j → i = j
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : i = j
  · exact ae_of_all _ fun _ _ => hij
  have hi := measurePreserving_eval (fun _ : E => μ) i
  have hj := measurePreserving_eval (fun _ : E => μ) j
  have hpair : MeasurePreserving (fun w : E → ℝ => (w i, w j))
      (Measure.pi (fun _ : E => μ)) (μ.prod μ) := by
    refine ⟨hi.measurable.prodMk hj.measurable, ?_⟩
    exact ((hind.indepFun hij).map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable).trans
      (congrArg₂ Measure.prod hi.map_eq hj.map_eq)
  exact (hpair.quasiMeasurePreserving.ae hne).mono fun _ h heq => (h heq).elim

end WeightLaw
