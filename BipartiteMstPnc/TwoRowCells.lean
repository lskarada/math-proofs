module

public import BipartiteMstPnc.TwoRowDefs
public import BipartiteMstPnc.WeightLaw
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Prod

@[expose] public section

open MeasureTheory Set

namespace BipartiteMST.TwoRow

variable {n : ℕ} {ω η : Fin n × (Fin n → Bool)} {w : Bool × Fin n → ℝ}

lemma cell_unique (h : twoRowCell ω w) (h' : twoRowCell η w) : ω = η := by
  apply Prod.ext
  · by_contra hne
    exact (h.2.2 η.1 (Ne.symm hne)).not_ge (h'.2.2 ω.1 hne).le
  · funext j
    by_contra hne
    have he := h.2.1 j
    rw [Bool.eq_not_iff.mpr hne, Bool.not_not] at he
    exact he.not_ge (h'.2.1 j).le

/-- On the injective locus, each maximum is realized on a different edge. -/
private lemma maxima_injective (hw : Function.Injective w) :
    Function.Injective (fun j => max (w (true, j)) (w (false, j))) := by
  have att (j : Fin n) : ∃ b, max (w (true, j)) (w (false, j)) = w (b, j) := by
    rcases max_choice (w (true, j)) (w (false, j)) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  intro i j h
  obtain ⟨a, ha⟩ := att i
  obtain ⟨b, hb⟩ := att j
  exact congrArg Prod.snd (hw (ha.symm.trans (h.trans hb)))

private lemma cell_exists (hn : 2 ≤ n) (hw : Function.Injective w) :
    ∃! ω, twoRowCell ω w := by
  have cheaper (j : Fin n) : ∃ b : Bool, w (b, j) < w (!b, j) := by
    have hne : w (true, j) ≠ w (false, j) := hw.ne (by simp)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  choose x hx using cheaper
  let M (j : Fin n) := max (w (true, j)) (w (false, j))
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image M
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h : twoRowCell (i, x) w := ⟨hw, hx, fun j hne =>
    lt_of_le_of_ne (hi j (Finset.mem_univ _)) ((maxima_injective hw).ne hne.symm)⟩
  exact ⟨(i, x), h, fun _ h' => cell_unique h' h⟩

private lemma measurable_cell (ω : Fin n × (Fin n → Bool)) :
    MeasurableSet {w | twoRowCell ω w} := by
  simp only [twoRowCell, ofPred_and, ofPred_forall]
  refine WeightLaw.measurable_injective.inter (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iInter fun j => measurableSet_lt
      (measurable_pi_apply (ω.2 j, j)) (measurable_pi_apply (!ω.2 j, j))
  · have hm (k : Fin n) : Measurable (fun w : Bool × Fin n → ℝ =>
        max (w (true, k)) (w (false, k))) :=
      (measurable_pi_apply _).max (measurable_pi_apply _)
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hm ω.1) (hm k)

private lemma perm_not (σ : Equiv.Perm Bool) (b : Bool) : σ (!b) = !σ b :=
  Bool.eq_not_iff.mpr (σ.injective.ne (Bool.not_ne_self b))

private lemma perm_max (σ : Equiv.Perm Bool) (j : Fin n) (w : Bool × Fin n → ℝ) :
    max (w (σ true, j)) (w (σ false, j)) = max (w (true, j)) (w (false, j)) := by
  rw [show σ false = !σ true from perm_not σ true]
  cases σ true
  · exact max_comm _ _
  · rfl

/-- Permute columns and swap sides independently within each column. -/
private lemma move_cell (ω η : Fin n × (Fin n → Bool)) :
    ∃ σ : Equiv.Perm (Bool × Fin n), ∀ w, twoRowCell ω w → twoRowCell η (w ∘ σ) := by
  let p := Equiv.swap η.1 ω.1
  let τ (j : Fin n) := Equiv.swap (η.2 j) (ω.2 (p j))
  let σ := (Equiv.prodCongrLeft τ).trans (Equiv.prodCongr (Equiv.refl Bool) p)
  have hp : p η.1 = ω.1 := Equiv.swap_apply_left _ _
  refine ⟨σ, fun w h => ⟨h.1.comp σ.injective, ?_, ?_⟩⟩
  · intro j
    change w (τ j (η.2 j), p j) < w (τ j (!η.2 j), p j)
    rw [perm_not, show τ j (η.2 j) = ω.2 (p j) from Equiv.swap_apply_left _ _]
    exact h.2.1 (p j)
  · intro k hk
    have hm (j : Fin n) :
        max ((w ∘ σ) (true, j)) ((w ∘ σ) (false, j)) =
          max (w (true, p j)) (w (false, p j)) := perm_max (τ j) _ _
    rw [hm, hm, hp]
    exact h.2.2 (p k) (fun he => hk (p.injective (he.trans hp.symm)))

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

private lemma cell_mass_le (ω η : Fin n × (Fin n → Bool)) :
    let law := Measure.pi (fun _ : Bool × Fin n => μ)
    law.real {w | twoRowCell ω w} ≤ law.real {w | twoRowCell η w} := by
  obtain ⟨σ, hσ⟩ := move_cell ω η
  dsimp only
  rw [← (WeightLaw.perm μ σ).measureReal_preimage (measurable_cell η).nullMeasurableSet]
  exact measureReal_mono (fun w hw => hσ w hw)

lemma mass_union (S : Finset (Fin n × (Fin n → Bool))) :
    let law := Measure.pi (fun _ : Bool × Fin n => μ)
    law.real (⋃ ω ∈ S, {w | twoRowCell ω w}) =
      ∑ ω ∈ S, law.real {w | twoRowCell ω w} := by
  refine measureReal_biUnion_finset ?_ (fun ω _ => measurable_cell ω)
  intro ω _ η _ hne
  exact disjoint_left.mpr fun _ h h' => hne (cell_unique h h')

variable [NoAtoms μ]

lemma ae_cell (hn : 2 ≤ n) :
    ∀ᵐ w ∂(Measure.pi (fun _ : Bool × Fin n => μ)), ∃! ω, twoRowCell ω w :=
  (WeightLaw.ae_injective μ).mono fun _ hw => cell_exists hn hw

lemma card_labels (n : ℕ) :
    (Fintype.card (Fin n × (Fin n → Bool)) : ℝ) = (n : ℝ) * 2 ^ n := by
  simp

lemma cell_mass (hn : 2 ≤ n) (ω : Fin n × (Fin n → Bool)) :
    (Measure.pi (fun _ : Bool × Fin n => μ)).real {w | twoRowCell ω w} =
      1 / ((n : ℝ) * 2 ^ n) := by
  let law := Measure.pi (fun _ : Bool × Fin n => μ)
  have hfull : (⋃ η : Fin n × (Fin n → Bool), ⋃ _ : η ∈ Finset.univ,
      {w | twoRowCell η w}) =ᵐ[law] Set.univ := by
    refine (ae_cell μ hn).mono fun w hw => ?_
    obtain ⟨η, hη, _⟩ := hw
    exact iff_of_true (mem_iUnion.mpr ⟨η, mem_iUnion.mpr ⟨Finset.mem_univ _, hη⟩⟩)
      (mem_univ w)
  have heq (η : Fin n × (Fin n → Bool)) (_ : η ∈ Finset.univ) :
      law.real {w | twoRowCell η w} = law.real {w | twoRowCell ω w} :=
    le_antisymm (cell_mass_le μ η ω) (cell_mass_le μ ω η)
  have hsum := mass_union (n := n) μ Finset.univ
  dsimp only at hsum
  rw [measureReal_congr hfull, probReal_univ, Finset.sum_congr rfl heq, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, card_labels] at hsum
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact (eq_div_iff (mul_ne_zero hn' (pow_ne_zero _ two_ne_zero))).mpr
    ((mul_comm _ _).trans hsum.symm)

end BipartiteMST.TwoRow
