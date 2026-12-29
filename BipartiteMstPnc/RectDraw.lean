module

public import BipartiteMstPnc.RectPrefix
public import BipartiteMstPnc.WeightLaw
public import BipartiteMstPnc.RectFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open BipartiteMST MeasureTheory
open scoped Classical
namespace Rect
variable {A B : Type} [Fintype A] [Fintype B]

open WeightLaw Set
variable (ν : Measure (A × B → ℝ)) [IsProbabilityMeasure ν]
variable {S : Graph A B} {F : Forest A B} {H : Set (A × B → ℝ)}

def massPhi (H : Set (A × B → ℝ)) : ℝ :=
  ∑ T, ν.real (H ∩ {w | isMinimumTree w T}) * phi T

structure Draw (H : Set (A × B → ℝ)) (S : Graph A B) (F : Forest A B) (v : Graph A B → ℝ) :
    Prop where
  path : ∀ w ∈ H, Profile S F w
  meas : ∀ T, MeasurableSet (H ∩ {w | isMinimumTree w T})
  mass : massPhi ν H = ν.real H * (phi F + v S)

lemma branch_sum (v : Graph A B → ℝ)
    (gen : ∀ S, (∑ e ∈ pool S, (v S - v (reveal S e))) = reward S)
    (h : Inv S F) :
    (∑ e ∈ pool S, (phi (takeEdge S F e) + v (reveal S e))) =
      (pool S).card * (phi F + v S) := by
  have hd := (drift h).trans (gen S).symm
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hd
  rw [Finset.sum_add_distrib,mul_add]
  linarith

lemma draw_step (hs : ∀ σ : Equiv.Perm (A × B), MeasurePreserving (fun w : A × B → ℝ => w ∘ σ) ν ν)
    (v : Graph A B → ℝ)
    (gen : ∀ S, (∑ e ∈ pool S, (v S - v (reveal S e))) = reward S)
    (h : Inv S F) (hh : History H (pool S)) (hf : Forced H F) (hp : (pool S).Nonempty)
    (br : ∀ e ∈ pool S, Draw ν (least H (pool S) e) (reveal S e) (takeEdge S F e) v) :
    Draw ν H S F v := by
  let G := fun T : Forest A B => {w | isMinimumTree w T}
  let next := least H (pool S)
  have hu (T) : H ∩ G T = ⋃ e ∈ pool S, next e ∩ G T := by
    conv => lhs; rw [hh.partition hp]
    simp only [next, iUnion_inter]
  have hm (T) (e) (he : e ∈ pool S) : MeasurableSet (next e ∩ G T) := (br e he).meas T
  have splitMass (T) : ν.real (H ∩ G T) = ∑ e ∈ pool S, ν.real (next e ∩ G T) := by
    have hd : PairwiseDisjoint (↑(pool S) : Set (A × B)) (fun e => next e ∩ G T) :=
      fun i hi j hj hij =>
        (disjoint_least H (pool S) hi hj hij).mono inter_subset_left inter_subset_left
    rw [hu, measureReal_biUnion_finset hd (hm T)]
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rw [hh.partition hp] at hw
    obtain ⟨e,he,hw⟩ := mem_iUnion₂.mp hw
    exact profile_step he h hf hw ((br e he).path w hw)
  · intro T
    rw [show H ∩ {w | isMinimumTree w T} = _ from hu T]
    exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion (hm T e)
  calc
    _ = ∑ e ∈ pool S, massPhi ν (next e) := by
      unfold massPhi
      rw [Finset.sum_comm (s := pool S)]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.sum_mul, ← splitMass T]
    _ = ν.real H * (1 / (pool S).card) *
        (∑ e ∈ pool S, (phi (takeEdge S F e) + v (reveal S e))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e he =>
        (br e he).mass.trans (congrArg (· * _) (hh.least_mass ν hs he))
    _ = _ := by
      rw [branch_sum v gen h]
      have hc : ((pool S).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hp).ne'
      field_simp


variable [Nonempty A] [Nonempty B]

omit [IsProbabilityMeasure ν] in
lemma draw_end (v : Graph A B → ℝ) (hv : v (fun _ => true) = 0)
    (h : Inv (fun _ => true) F) (hh : History H (pool (fun _ => true))) (hf : Forced H F) :
    Draw ν H (fun _ => true) F v := by
  have eq (T) : H ∩ {w | isMinimumTree w T} = if T = F then H else ∅ := by
    ext w
    by_cases hw : w ∈ H
    · by_cases ht : T = F <;> simp [ht,hw,forced_end h hf w hw]
    · split <;> simp [hw]
  refine ⟨profile_end h hf, fun T => ?_, ?_⟩
  · rw [eq]
    split
    · exact hh.meas
    · exact MeasurableSet.empty
  · rw [massPhi, Finset.sum_eq_single_of_mem F (Finset.mem_univ _)]
    · simp [eq,hv]
    · intro T _ ht
      simp [eq,ht]

lemma draw_induction
    (hs : ∀ σ : Equiv.Perm (A × B), MeasurePreserving (fun w : A × B → ℝ => w ∘ σ) ν ν)
    (v : Graph A B → ℝ) (hv : v (fun _ => true) = 0)
    (gen : ∀ S, (∑ e ∈ pool S, (v S - v (reveal S e))) = reward S)
    (t : ℕ) (h : Inv S F) (hh : History H (pool S)) (hf : Forced H F)
    (ht : (pool S).card = t) : Draw ν H S F v := by
  induction t generalizing S F H with
  | zero =>
    have eq : S = fun _ => true := by
      funext e
      by_contra hne
      have he : e ∈ pool S := by simpa [pool] using hne
      rw [Finset.card_eq_zero.mp ht] at he
      exact Finset.notMem_empty e he
    subst S
    exact draw_end ν v hv h hh hf
  | succ t ih =>
    refine draw_step ν hs v gen h hh hf (Finset.card_pos.mp (by omega)) ?_
    intro e he
    refine ih (merge_inv h e he) ?_ (forced_step hf S e) ?_
    · rw [pool_step]
      exact hh.step e
    · rw [pool_step, Finset.card_erase_of_mem he, ht]; rfl


theorem iid_moment (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    let law := Measure.pi (fun _ : A × B => μ)
    (∀ᵐ w ∂law, (∃! T, isMinimumTree w T) ∧
      ∀ T, isMinimumTree w T → ∀ t : ℝ,
        ((T.filter fun e => t < w e).card : ℝ) = K (fun e => decide (w e ≤ t))) ∧
    (∑ T, law.real {w | isMinimumTree w T} * phi T) =
      value (reward (A := A) (B := B)) := by
  let law := Measure.pi (fun _ : A × B => μ)
  let H := {w : A × B → ℝ | Function.Injective w}
  have hh : History H (pool (fun _ => false)) :=
    ⟨measurable_injective, fun _ hw => hw, fun e _ f _ w hw =>
      Function.Injective.comp (show Function.Injective w from hw) (Equiv.swap e f).injective⟩
  obtain ⟨v,hv,gen⟩ := potential (reward (A := A) (B := B)) reward_full
  have d := draw_induction law (WeightLaw.perm μ) v hv gen _ empty_inv hh
    (fun _ _ _ _ => Finset.empty_subset _) rfl
  have hu : ∀ᵐ w ∂law, w ∈ H := ae_injective μ
  refine ⟨hu.mono fun w hw => ?_, ?_⟩
  · have hp := d.path w hw
    exact ⟨hp.1, fun T ht t => (hp.2 T ht).2 t (by simp)⟩
  · have eq : H =ᵐ[law] Set.univ := hu.mono fun _ hw => iff_of_true hw (mem_univ _)
    have hz : phi (∅ : Forest A B) = 0 := by simp [phi,deg]
    have h := d.mass
    rw [measureReal_congr eq, probReal_univ, one_mul, hz, zero_add, ← value_by_generator _ v hv gen] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun T _ => ?_
    have he : H ∩ {w | isMinimumTree w T} =ᵐ[law] {w | isMinimumTree w T} :=
      hu.mono fun _ hw => and_iff_right hw
    rw [measureReal_congr he]

end Rect
