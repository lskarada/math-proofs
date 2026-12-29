module

public import BipartiteMstPnc.RectIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open BipartiteMST MeasureTheory
open scoped Classical
namespace Rect
variable {A : Type}

/-- Relabeling an edge takes its endpoints to the new endpoints in either order. -/
private def endpoints (σ : Equiv.Perm (A × A)) (τ : Equiv.Perm (A ⊕ A)) : Prop :=
  ∀ e : A × A,
    (τ (.inl e.1) = .inl (σ e).1 ∧ τ (.inr e.2) = .inr (σ e).2) ∨
    (τ (.inl e.1) = .inr (σ e).2 ∧ τ (.inr e.2) = .inl (σ e).1)

section Relabel
variable {σ : Equiv.Perm (A × A)} {τ : Equiv.Perm (A ⊕ A)}

private theorem degree_map (h : endpoints σ τ) (T : Forest A A) (x : A ⊕ A) :
    deg (T.map σ.toEmbedding) (τ x) = deg T x := by
  unfold deg
  rw [Finset.filter_map, Finset.card_map]
  refine congrArg (fun F : Forest A A => (F.card : ℝ)) (Finset.filter_congr fun e _ => ?_)
  simp only [Function.comp_apply, Equiv.coe_toEmbedding]
  rcases h e with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [← hl, ← hr, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]
  · rw [← hl, ← hr, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq, or_comm]

variable [Fintype A]

private theorem spanning_map (h : endpoints σ τ) (T : Forest A A) :
    spanningTree (T.map σ.toEmbedding) ↔ spanningTree T := by
  have he (c : A ⊕ A → Prop) (e : A × A) :
      (c (.inl (σ e).1) ↔ c (.inr (σ e).2)) ↔
        (c (τ (.inl e.1)) ↔ c (τ (.inr e.2))) := by
    rcases h e with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]
    · rw [hl, hr]
      exact iff_comm
  simp only [spanningTree, Finset.card_map, Finset.forall_mem_map, Equiv.coe_toEmbedding, he]
  refine and_congr_right fun _ => ?_
  constructor
  · intro g c hc x y
    have hs (e) (he' : e ∈ T) :
        (c ∘ τ.symm) (τ (.inl e.1)) ↔ (c ∘ τ.symm) (τ (.inr e.2)) := by
      simpa using hc e he'
    simpa using g (c ∘ τ.symm) hs (τ x) (τ y)
  · intro g c hc x y
    simpa using g (c ∘ τ) hc (τ.symm x) (τ.symm y)

private theorem minimum_map (h : endpoints σ τ) (w : A × A → ℝ) (T : Forest A A) :
    isMinimumTree (w ∘ σ) T ↔ isMinimumTree w (T.map σ.toEmbedding) := by
  constructor
  · rintro ⟨ht, hm⟩
    refine ⟨(spanning_map h T).2 ht, ?_⟩
    intro S
    obtain ⟨R, rfl⟩ := σ.finsetCongr.surjective S
    rw [Equiv.finsetCongr_apply, Finset.sum_map, Finset.sum_map]
    exact fun hr => hm R ((spanning_map h R).1 hr)
  · rintro ⟨ht, hm⟩
    refine ⟨(spanning_map h T).1 ht, fun S hs => ?_⟩
    have g := hm _ ((spanning_map h S).2 hs)
    rw [Finset.sum_map, Finset.sum_map] at g
    exact g

end Relabel

variable [Fintype A]

private def winner (T : Forest A A) : Set (A × A → ℝ) := {w | isMinimumTree w T}

private theorem measurable_winner (T : Forest A A) : MeasurableSet (winner T) := by
  have hs (S : Forest A A) : Measurable (fun w : A × A → ℝ => ∑ e ∈ S, w e) :=
    Finset.measurable_fun_sum S (fun e _ => measurable_pi_apply e)
  change MeasurableSet ({_w : A × A → ℝ | spanningTree T} ∩
    {w : A × A → ℝ | ∀ S, spanningTree S → (∑ e ∈ T, w e) ≤ ∑ e ∈ S, w e})
  apply (MeasurableSet.const (spanningTree T)).inter
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun S => MeasurableSet.iInter fun _ => measurableSet_le (hs T) (hs S)

variable (μ : Measure ℝ)

private def treeMass (T : Forest A A) : ℝ :=
  (Measure.pi (fun _ : A × A => μ)).real (winner T)

private def second (x : A ⊕ A) : ℝ := ∑ T : Forest A A, treeMass μ T * (deg T x)^2

variable [IsProbabilityMeasure μ]

private theorem second_map {σ : Equiv.Perm (A × A)} {τ : Equiv.Perm (A ⊕ A)}
    (h : endpoints σ τ) (x : A ⊕ A) : second μ x = second μ (τ x) := by
  refine Fintype.sum_equiv σ.finsetCongr _ _ fun T => ?_
  have hpre : (fun w : A × A → ℝ => w ∘ σ) ⁻¹' winner T = winner (T.map σ.toEmbedding) := by
    ext w
    exact minimum_map h w T
  rw [Equiv.finsetCongr_apply, degree_map h]
  exact congrArg (· * (deg T x)^2) (by
    unfold treeMass
    rw [← (WeightLaw.perm μ σ).measureReal_preimage (measurable_winner T).nullMeasurableSet, hpre])

private theorem second_left (i j : A) : second μ (.inl i : A ⊕ A) = second μ (.inl j : A ⊕ A) := by
  let σ := Equiv.prodCongr (Equiv.swap i j) (Equiv.refl A)
  let τ := Equiv.sumCongr (Equiv.swap i j) (Equiv.refl A)
  have he : endpoints σ τ := fun _ => Or.inl ⟨rfl, rfl⟩
  simpa [τ] using second_map μ he (.inl i)

private theorem second_swap (i : A) : second μ (.inl i : A ⊕ A) = second μ (.inr i : A ⊕ A) := by
  have he : endpoints (Equiv.prodComm A A) (Equiv.sumComm A A) := fun _ => Or.inr ⟨rfl, rfl⟩
  exact second_map μ he (.inl i)

private theorem second_eq (x y : A ⊕ A) : second μ x = second μ y := by
  cases x <;> cases y
  · exact second_left μ _ _
  · exact (second_left μ _ _).trans (second_swap μ _)
  · exact (second_swap μ _).symm.trans (second_left μ _ _)
  · exact (second_swap μ _).symm.trans ((second_left μ _ _).trans (second_swap μ _))

private theorem total_right (T : Forest A A) : (∑ j, deg T (.inr j)) = (T.card : ℝ) := by
  have h := Finset.sum_fiberwise_of_maps_to (s := T) (t := Finset.univ) (g := Prod.snd)
    (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℝ))
  simpa [deg] using h

private theorem phi_square (T : Forest A A) :
    phi T = (Fintype.card A : ℝ)^2 * ((∑ x, (deg T x)^2) - 2 * (T.card : ℝ)) := by
  simp only [phi, Fintype.sum_sum_type, sq, mul_sub, mul_one, Finset.sum_sub_distrib,
    total_deg, total_right]
  ring

omit [IsProbabilityMeasure μ] in
private theorem weighted_square (T : Forest A A) :
    let n : ℝ := Fintype.card A
    treeMass μ T * phi T = n^2 *
      ((∑ x, treeMass μ T * (deg T x)^2) - 2 * (2 * n - 1) * treeMass μ T) := by
  by_cases ht : spanningTree T
  · have hc : (T.card : ℝ) + 1 = Fintype.card A + (Fintype.card A : ℝ) := by
      exact_mod_cast ht.1
    dsimp only
    rw [phi_square, ← Finset.mul_sum, eq_sub_of_add_eq hc]
    ring
  · have he : winner T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hw => ht hw.1
    simp [treeMass, he]

variable [Nonempty A] [NoAtoms μ]

/-- Almost sure uniqueness makes the total mass of all minimizing-tree events one. -/
private theorem treeMass_sum : (∑ T : Forest A A, treeMass μ T) = 1 := by
  let law := Measure.pi (fun _ : A × A => μ)
  let term := fun T : Forest A A => (winner T).indicator (fun _ => (1 : ℝ))
  have ht (T) (_ : T ∈ Finset.univ) : Integrable (term T) law :=
    (integrable_const (1 : ℝ)).indicator (measurable_winner T)
  have hone : (fun w => ∑ T, term T w) =ᵐ[law] (fun _ => 1) := by
    filter_upwards [(moments (A := A) (B := A) μ).1] with w hw
    obtain ⟨T, hT, hu⟩ := hw
    rw [Finset.sum_eq_single_of_mem T (Finset.mem_univ _)]
    · exact Set.indicator_of_mem (show w ∈ winner T from hT) _
    · exact fun S _ hs => Set.indicator_of_notMem (show w ∉ winner S from fun h => hs (hu S h)) _
  calc
    _ = ∑ T, ∫ w, term T w ∂law := by
      refine Finset.sum_congr rfl fun T _ => ?_
      exact (integral_indicator_one (measurable_winner T)).symm
    _ = ∫ _w, (1 : ℝ) ∂law := by
      rw [← integral_finsetSum Finset.univ ht]
      exact integral_congr_ae hone
    _ = 1 := by simp

private theorem total_second (x : A ⊕ A) :
    let n : ℝ := Fintype.card A
    (∑ T : Forest A A, treeMass μ T * phi T) =
      n^2 * (2 * n * second μ x - 2 * (2 * n - 1)) := by
  dsimp only
  simp_rw [weighted_square]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, treeMass_sum, mul_one,
    Finset.sum_comm]
  have he (y : A ⊕ A) : (∑ T, treeMass μ T * (deg T y)^2) = second μ x := second_eq μ y x
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, nsmul_eq_mul, Nat.cast_add, ← two_mul]

theorem fixed_vertex (x : A ⊕ A) :
    let law := Measure.pi (fun _ : A × A => μ)
    let n : ℝ := Fintype.card A
    (∑ T, law.real {w | isMinimumTree w T} * (deg T x)^2) =
      10 * (2 * n - 1) / (2 * n) - 2 * value (K (A := A) (B := A)) -
        (value (W (A := A) (B := A)) / n^2) / n := by
  have hm := (total_second μ x).symm.trans (moments (A := A) (B := A) μ).2.2.2.1
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  dsimp only
  change second μ x = _
  field_simp
  linarith only [hm]

end Rect
