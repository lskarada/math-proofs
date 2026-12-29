module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

@[expose] public section
open MeasureTheory Set
open scoped Classical
namespace WeightLaw

variable {E : Type} [Fintype E] [DecidableEq E]

/-- A measured prefix of the random order. The unseen indices can still be exchanged. -/
structure History (H : Set (E → ℝ)) (P : Finset E) : Prop where
  meas : MeasurableSet H
  inj : ∀ w ∈ H, Function.Injective w
  stable : ∀ e ∈ P, ∀ f ∈ P, ∀ w ∈ H, w ∘ Equiv.swap e f ∈ H

def least (H : Set (E → ℝ)) (P : Finset E) (e : E) : Set (E → ℝ) :=
  {w | w ∈ H ∧ ∀ f ∈ P, f ≠ e → w e < w f}

variable {H : Set (E → ℝ)} {P : Finset E} {e f : E}

omit [Fintype E] in
theorem swap_pool (he : e ∈ P) (hf : f ∈ P) {g : E} (hg : g ∈ P) :
    Equiv.swap e f g ∈ P := by
  by_cases h : g = e
  · simpa [h] using hf
  by_cases h' : g = f
  · simpa [h'] using he
  rwa [Equiv.swap_apply_of_ne_of_ne h h']

theorem History.step (h : History H P) (e : E) : History (least H P e) (P.erase e) := by
  refine ⟨?_, fun w hw => h.inj w hw.1, ?_⟩
  · change MeasurableSet (H ∩ {w : E → ℝ | ∀ f ∈ P, f ≠ e → w e < w f})
    refine h.meas.inter ?_
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun f => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply e) (measurable_pi_apply f)
  · intro i hi j hj w hw
    obtain ⟨hi', hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨hj', hj⟩ := Finset.mem_erase.mp hj
    refine ⟨h.stable i hi j hj w hw.1, ?_⟩
    intro g hg hge
    have hfix := Equiv.swap_apply_of_ne_of_ne hi'.symm hj'.symm
    simp only [Function.comp_apply, hfix]
    exact hw.2 _ (swap_pool hi hj hg) (fun heq =>
      hge ((Equiv.swap i j).injective (heq.trans hfix.symm)))

omit [Fintype E] in
theorem History.swap_least (h : History H P) (he : e ∈ P) (hf : f ∈ P) {w : E → ℝ}
    (hw : w ∈ least H P e) : w ∘ Equiv.swap e f ∈ least H P f := by
  refine ⟨h.stable e he f hf w hw.1, ?_⟩
  intro g hg hgf
  simp only [Function.comp_apply, Equiv.swap_apply_right]
  exact hw.2 _ (swap_pool he hf hg) (fun heq =>
    hgf ((Equiv.swap e f).injective (heq.trans (Equiv.swap_apply_right e f).symm)))

omit [Fintype E] in
theorem History.partition (h : History H P) (hp : P.Nonempty) :
    H = ⋃ e ∈ P, least H P e := by
  ext w
  simp only [mem_iUnion]
  constructor
  · intro hw
    obtain ⟨e, he, hmin⟩ := Finset.exists_min_image P w hp
    exact ⟨e, he, hw, fun f hf hne => lt_of_le_of_ne (hmin f hf)
      (fun heq => hne (h.inj w hw heq.symm))⟩
  · rintro ⟨e, _, he⟩
    exact he.1

omit [Fintype E] [DecidableEq E] in
theorem disjoint_least (H : Set (E → ℝ)) (P : Finset E) :
    PairwiseDisjoint (↑P : Set E) (least H P) := by
  intro e he f hf hef
  exact Set.disjoint_left.mpr fun _ ha hb =>
    (ha.2 f hf (Ne.symm hef)).not_ge (hb.2 e he hef).le

variable (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]

theorem History.sum_mass (h : History H P) (hp : P.Nonempty) :
    ν.real H = ∑ e ∈ P, ν.real (least H P e) := by
  exact (congrArg ν.real (h.partition hp)).trans
    (measureReal_biUnion_finset (disjoint_least H P) fun e _ => (h.step e).meas)

theorem History.least_mass (h : History H P)
    (hs : ∀ σ : Equiv.Perm E, MeasurePreserving (fun w : E → ℝ => w ∘ σ) ν ν)
    (he : e ∈ P) :
    ν.real (least H P e) = ν.real H * (1 / (P.card : ℝ)) := by
  have eq : ∀ f ∈ P, ν.real (least H P f) = ν.real (least H P e) := by
    intro f hf
    let σ := Equiv.swap e f
    have pre : (fun w : E → ℝ => w ∘ σ) ⁻¹' (least H P e) = least H P f := by
      ext w
      constructor
      · intro hw
        have a := h.swap_least he hf (w := w ∘ σ) hw
        simpa [σ, Function.comp_def] using a
      · intro hw
        simpa only [mem_preimage, σ, Equiv.swap_comm f e] using h.swap_least hf he hw
    rw [← pre, measureReal_def, measureReal_def,
      (hs σ).measure_preimage (h.step e).meas.nullMeasurableSet]
  rw [h.sum_mass ν ⟨e, he⟩, Finset.sum_congr rfl eq, Finset.sum_const, nsmul_eq_mul]
  have hc : (P.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨e, he⟩).ne'
  field_simp

/-- Propagate a calculation from the disjoint next-step events, including null histories. -/
def Evaluates (H U A : Set (E → ℝ)) (r : ℝ) : Prop :=
  H ⊆ U ∧ MeasurableSet (H ∩ A) ∧ ν.real (H ∩ A) = ν.real H * r

theorem History.combine (h : History H P)
    (hs : ∀ σ : Equiv.Perm E, MeasurePreserving (fun w : E → ℝ => w ∘ σ) ν ν)
    (hp : P.Nonempty) {U A : Set (E → ℝ)} (g : E → ℝ)
    (branch : ∀ e ∈ P, Evaluates ν (least H P e) U A (g e)) :
    Evaluates ν H U A ((1 / (P.card : ℝ)) * ∑ e ∈ P, g e) := by
  have hu : H ∩ A = ⋃ e ∈ P, least H P e ∩ A := by
    conv => lhs; rw [h.partition hp]
    simp only [iUnion_inter]
  have hm := fun e he => (branch e he).2.1
  refine ⟨?_, hu.symm ▸ MeasurableSet.iUnion (fun e => MeasurableSet.iUnion (hm e)), ?_⟩
  · rw [h.partition hp]
    exact iUnion_subset fun e => iUnion_subset fun he => (branch e he).1
  · have hd : PairwiseDisjoint (↑P : Set E) (fun e => least H P e ∩ A) :=
      fun i hi j hj hij => (disjoint_least H P hi hj hij).mono inter_subset_left inter_subset_left
    rw [hu, measureReal_biUnion_finset hd hm, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(branch e he).2.2, h.least_mass ν hs he]

end WeightLaw
