module

public import BipartiteMstPnc.Defs
public import BipartiteMstPnc.TwoRowCells
public import BipartiteMstPnc.TwoRowTree

@[expose] public section

open MeasureTheory

namespace BipartiteMST

/-- The strict cells have equal mass and describe the unique minimizer edge by edge. -/
theorem twoRowLaw (n : ℕ) (hn : 2 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NoAtoms μ] :
    let law := Measure.pi (fun _ : Bool × Fin n => μ)
    (∀ ω : Fin n × (Fin n → Bool),
      law.real {w | twoRowCell ω w} = 1 / ((n : ℝ) * 2 ^ n)) ∧
    (∀ᵐ w ∂law, ∃! ω : Fin n × (Fin n → Bool), twoRowCell ω w) ∧
    ∀ w ω, twoRowCell (n := n) ω w →
      (∃! T, isMinimumTree w T) ∧
      ∀ T, isMinimumTree w T → ∀ b j, (b, j) ∈ T ↔ ω.1 = j ∨ ω.2 j = b :=
  ⟨TwoRow.cell_mass μ hn, TwoRow.ae_cell μ hn, fun _ _ h => TwoRow.cell_tree h⟩

open scoped Classical

/-- Every event of the minimum tree has the probability given by the finite sampling model. -/
theorem twoRowTransfer (n : ℕ) (hn : 2 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NoAtoms μ] (G : Finset (Bool × Fin n) → Prop) :
    let law := Measure.pi (fun _ : Bool × Fin n => μ)
    law.real {w | ∃ T, isMinimumTree w T ∧ G T} =
      probK2n (fun ω : OmegaK2n n => G (Finset.univ.filter fun e => inK2nMST ω e.1 e.2)) := by
  let law := Measure.pi (fun _ : Bool × Fin n => μ)
  let tree (ω : OmegaK2n n) : Finset (Bool × Fin n) :=
    Finset.univ.filter fun e => inK2nMST ω e.1 e.2
  let S := Finset.univ.filter fun ω : OmegaK2n n => G (tree ω)
  have ht {w ω} (h : twoRowCell (n := n) ω w) {T} (hT : isMinimumTree w T) :
      T = tree ω := by
    ext ⟨b, j⟩
    rw [(TwoRow.cell_tree h).2 T hT]
    unfold tree
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    rfl
  have he : {w | ∃ T, isMinimumTree w T ∧ G T} =ᵐ[law]
      ⋃ ω ∈ S, {w | twoRowCell ω w} := by
    refine (TwoRow.ae_cell μ hn).mono fun w hw => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨T, hT, hG⟩
      obtain ⟨ω, hω, _⟩ := hw
      exact ⟨ω, ht hω hT ▸ hG, hω⟩
    · rintro ⟨ω, hG, hω⟩
      obtain ⟨T, hT, _⟩ := (TwoRow.cell_tree hω).1
      exact ⟨T, hT, (ht hω hT).symm ▸ hG⟩
  change law.real _ = (S.card : ℝ) / (Fintype.card (Fin n × (Fin n → Bool)) : ℝ)
  rw [measureReal_congr he, TwoRow.mass_union μ S, TwoRow.card_labels]
  simp only [TwoRow.cell_mass μ hn, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

end BipartiteMST
