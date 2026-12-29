module

public import BipartiteMstPnc.RectModel

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical Topology
namespace Rect
variable {E : Type} [Fintype E]

private theorem reveal_smaller (S : E → Bool) (e : E) (he : e ∈ pool S) :
    (pool (reveal S e)).card < (pool S).card := by
  apply Finset.card_lt_card
  have hsub : pool (reveal S e) ⊆ pool S := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    unfold reveal at h
    split at h
    · contradiction
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  exact (Finset.ssubset_iff_of_subset hsub).2 ⟨e, he, by simp [pool, reveal]⟩

private def potentialRec (f : (E → Bool) → ℝ) (S : E → Bool) : ℝ :=
  if S = fun _ => true then 0
  else (f S + ∑ e ∈ (pool S).attach, potentialRec f (reveal S e.val)) / (pool S).card
termination_by (pool S).card
decreasing_by exact reveal_smaller S _ e.property

theorem potential (f : (E → Bool) → ℝ) (hf : f (fun _ => true) = 0) :
    ∃ v : (E → Bool) → ℝ, v (fun _ => true) = 0 ∧
      ∀ S, (∑ e ∈ pool S, (v S - v (reveal S e))) = f S := by
  refine ⟨potentialRec f, ?_, fun S => ?_⟩
  · rw [potentialRec, ite_eq_left rfl]
  by_cases hs : S = fun _ => true
  · subst S
    simp [pool, hf]
  have hn : (pool S).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
    exact ⟨i, by simpa [pool] using hi⟩
  have hpos : (pool S).card ≠ 0 := Finset.card_ne_zero.mpr hn
  have hne : ((pool S).card : ℝ) ≠ 0 := by exact_mod_cast hpos
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, potentialRec, ite_eq_right hs,
    Finset.sum_attach _ (fun e => potentialRec f (reveal S e)),
    mul_div_cancel₀ _ hne, add_sub_cancel_right]

private def atomProb (b : Bool) (t : ℝ) : ℝ :=
  if b then 1 - Real.exp (-t) else Real.exp (-t)

private def atomRate (b : Bool) (t : ℝ) : ℝ :=
  if b then Real.exp (-t) else -Real.exp (-t)

private theorem atom_deriv (b : Bool) (t : ℝ) :
    HasDerivAt (atomProb b) (atomRate b t) t := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  cases b
  · exact h
  · exact (h.const_sub 1).congr_deriv (neg_neg _)

private def mass (w : E → Bool) (t : ℝ) : ℝ := ∏ i, atomProb (w i) t

private def rest (w : E → Bool) (e : E) (t : ℝ) : ℝ :=
  ∏ i ∈ Finset.univ.erase e, atomProb (w i) t

private theorem mass_split (w : E → Bool) (e : E) (t : ℝ) :
    mass w t = rest w e t * atomProb (w e) t :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ e)).symm

omit [Fintype E] in
private theorem missing_edge {w : E → Bool} (hw : w ≠ fun _ => true) :
    ∃ e, w e = false := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  exact ⟨i, by simpa using hi⟩

private theorem mass_bound (w : E → Bool) (hw : w ≠ fun _ => true) (t : ℝ) (ht : 0 < t) :
    ‖mass w t‖ ≤ Real.exp (-t) := by
  have hq := (Real.exp_pos (-t)).le
  have hu : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  have hb (i : E) : atomProb (w i) t ∈ Set.Icc (0 : ℝ) 1 := by
    unfold atomProb
    split
    · exact ⟨sub_nonneg.mpr hu, sub_le_self _ hq⟩
    · exact ⟨hq, hu⟩
  have hmass : 0 ≤ mass w t := Finset.prod_nonneg (fun i _ => (hb i).1)
  obtain ⟨e, he⟩ := missing_edge hw
  have hr : rest w e t ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => (hb i).1) (fun i _ => (hb i).2)
  rw [Real.norm_of_nonneg hmass, mass_split w e, he]
  exact mul_le_of_le_one_left hq hr

theorem flow_integrable (f : (E → Bool) → ℝ) (hf : f (fun _ => true) = 0) :
    IntegrableOn (flow f) (Set.Ioi 0) := by
  refine integrable_finsetSum Finset.univ (f := fun w t => mass w t * f w) fun w _ => ?_
  by_cases hw : w = fun _ => true
  · simp [hw, hf]
  suffices IntegrableOn (mass w) (Set.Ioi 0) from this.mul_const _
  have hc : Continuous (mass w) := continuous_finsetProd _ fun i _ =>
    continuous_iff_continuousAt.mpr fun t => (atom_deriv (w i) t).continuousAt
  refine Integrable.mono' (integrableOn_exp_neg_Ioi 0) hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using mass_bound w hw t ht

private theorem flow_initial (v : (E → Bool) → ℝ) : flow v 0 = v (fun _ => false) := by
  change (∑ w, mass w 0 * v w) = _
  rw [Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)]
  · simp [mass, atomProb]
  intro w _ hw
  obtain ⟨e, he⟩ := Function.ne_iff.mp hw
  have he' : w e = true := by simpa using he
  rw [mass_split w e]
  simp [he', atomProb]

private theorem flow_limit (v : (E → Bool) → ℝ) (hv : v (fun _ => true) = 0) :
    Tendsto (flow v) atTop (𝓝 0) := by
  have hs (w : E → Bool) (_ : w ∈ Finset.univ) :
      Tendsto (fun t => mass w t * v w) atTop (𝓝 0) := by
    by_cases hw : w = fun _ => true
    · simp [hw, hv]
    have hm : Tendsto (mass w) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ Real.tendsto_exp_neg_atTop_nhds_zero
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using mass_bound w hw t ht
    simpa using hm.mul_const (v w)
  change Tendsto (fun t => ∑ w, mass w t * v w) atTop (𝓝 0)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ hs

private def toggle (e : E) : Equiv.Perm (E → Bool) :=
  Function.Involutive.toPerm (fun w i => if i = e then !(w i) else w i) (by
    intro w
    funext i
    by_cases h : i = e <;> simp [h])

omit [Fintype E] in
private theorem toggle_apply (w : E → Bool) (e i : E) :
    toggle e w i = (if i = e then !(w i) else w i) := rfl

omit [Fintype E] in
private theorem toggle_at (w : E → Bool) (e : E) : toggle e w e = !(w e) := by
  simp [toggle_apply]

omit [Fintype E] in
private theorem reveal_toggle (w : E → Bool) (e : E) (he : w e = true) :
    reveal (toggle e w) e = w := by
  funext i
  by_cases h : i = e <;> simp [reveal, toggle_apply, h, he]

private theorem rest_toggle (w : E → Bool) (e : E) (t : ℝ) :
    rest (toggle e w) e t = rest w e t := by
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [toggle_apply, (Finset.mem_erase.mp hi).1]

private def inflow (v : (E → Bool) → ℝ) (e : E) (t : ℝ) (w : E → Bool) : ℝ :=
  if w e = false then mass w t * v (reveal w e) else 0

private def edgeTerm (v : (E → Bool) → ℝ) (w : E → Bool) (e : E) (t : ℝ) : ℝ :=
  rest w e t * atomRate (w e) t * v w

/-- Reindex the gain term by the involution toggling the differentiated edge. -/
private theorem edge_balance (v : (E → Bool) → ℝ) (e : E) (t : ℝ) :
    (∑ w, edgeTerm v w e t) =
      ∑ w, -mass w t * (if w e = false then v w - v (reveal w e) else 0) := by
  calc
    _ = ∑ w, ((inflow v e t (toggle e w) - inflow v e t w) +
          -mass w t * (if w e = false then v w - v (reveal w e) else 0)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold edgeTerm inflow
        rw [mass_split (toggle e w) e, mass_split w e, rest_toggle, toggle_at]
        cases he : w e with
        | false =>
          simp [atomRate, atomProb]
          ring
        | true => simp [atomRate, atomProb, reveal_toggle w e he]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp, sub_self, zero_add]

private theorem weighted_deriv (v : (E → Bool) → ℝ) (w : E → Bool) (t : ℝ) :
    HasDerivAt (fun x => mass w x * v w) (∑ e, edgeTerm v w e t) t := by
  have hm := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i => atomProb (w i)) (f' := fun i => atomRate (w i) t)
    (fun i _ => atom_deriv (w i) t)
  refine (hm.mul_const (v w)).congr_deriv ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem flow_deriv (f v : (E → Bool) → ℝ)
    (h : ∀ S, (∑ e ∈ pool S, (v S - v (reveal S e))) = f S) (t : ℝ) :
    HasDerivAt (flow v) (-flow f t) t := by
  refine (HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => weighted_deriv v w t)).congr_deriv ?_
  rw [Finset.sum_comm]
  simp_rw [edge_balance]
  rw [Finset.sum_comm, flow, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_filter, neg_mul]
  change -(mass w t * (∑ e ∈ pool w, (v w - v (reveal w e)))) = -(mass w t * f w)
  rw [h w]

theorem value_by_generator (f v : (E → Bool) → ℝ) (hv : v (fun _ => true) = 0)
    (h : ∀ S, (∑ e ∈ pool S, (v S - v (reveal S e))) = f S) :
    value f = v (fun _ => false) := by
  have hf : f (fun _ => true) = 0 := by rw [← h]; simp [pool]
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (f' := fun t => -flow f t)
    (fun t _ => flow_deriv f v h t) (flow_integrable f hf).neg (flow_limit v hv)
  rw [integral_neg, flow_initial, zero_sub] at hi
  exact neg_injective hi

end Rect
