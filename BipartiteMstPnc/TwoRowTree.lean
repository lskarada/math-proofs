module

public import BipartiteMstPnc.TwoRowDefs
public import BipartiteMstPnc.WeightCut
import Mathlib.Data.Bool.Basic

@[expose] public section

open Finset

namespace BipartiteMST.TwoRow

variable {n : ℕ} {ω : Fin n × (Fin n → Bool)} {w : Bool × Fin n → ℝ}

private def cheap (x : Fin n → Bool) : Finset (Bool × Fin n) :=
  univ.image fun j => (x j, j)

private lemma mem_cheap (x : Fin n → Bool) (b : Bool) (j : Fin n) :
    (b, j) ∈ cheap x ↔ x j = b := by
  simp [cheap]

private lemma card_cheap (x : Fin n → Bool) : (cheap x).card = n := by
  unfold cheap
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_univ, Fintype.card_fin]

private lemma heavy_notMem (x : Fin n → Bool) (j : Fin n) :
    (!x j, j) ∉ cheap x :=
  fun h => Bool.self_ne_not _ ((mem_cheap x _ j).mp h)

/-- Adding any column's second edge joins the two rows through that column. -/
private lemma spanning (x : Fin n → Bool) (i : Fin n) :
    spanningTree (insert (!x i, i) (cheap x)) := by
  constructor
  · rw [card_insert_of_notMem (heavy_notMem x i), card_cheap, Fintype.card_fin,
      Fintype.card_bool]
    omega
  intro c hc a b
  have hcol (j : Fin n) : c (.inl (x j)) ↔ c (.inr j) :=
    hc (x j, j) (mem_insert_of_mem ((mem_cheap x _ _).mpr rfl))
  have hrow (b : Bool) : c (.inl b) ↔ c (.inr i) := by
    rcases Bool.eq_or_eq_not b (x i) with rfl | rfl
    · exact hcol i
    · exact hc (!x i, i) (mem_insert_self _ _)
  have hall (v : Bool ⊕ Fin n) : c v ↔ c (.inr i) := by
    cases v with
    | inl b => exact hrow b
    | inr j => exact (hcol j).symm.trans (hrow _)
  exact (hall a).trans (hall b).symm

/-- The cut isolating each column forces its cheaper incident edge. -/
private lemma cheap_subset (h : twoRowCell ω w) {T} (ht : isMinimumTree w T) :
    cheap ω.2 ⊆ T := by
  rintro ⟨b, j⟩ he
  obtain rfl := (mem_cheap _ _ _).mp he
  refine cut_forced ht (fun v => v = .inr j) _ (by simp) ?_
  rintro ⟨a, k⟩ hc hne
  have hkj : k = j := by simpa using hc
  subst k
  have ha : a = !ω.2 j := Bool.eq_not_iff.mpr (fun h' => hne (by rw [h']))
  rw [ha]
  exact h.2.1 j

private lemma heavy_eq (h : twoRowCell ω w) (j : Fin n) :
    w (!ω.2 j, j) = max (w (true, j)) (w (false, j)) := by
  have hj := h.2.1 j
  cases he : ω.2 j
  · rw [he] at hj
    exact (max_eq_left hj.le).symm
  · rw [he] at hj
    exact (max_eq_right hj.le).symm

/-- Every minimizer adds a single edge, whose weight is the least column maximum. -/
private lemma minimum_eq (h : twoRowCell ω w) {T} (ht : isMinimumTree w T) :
    T = insert (!ω.2 ω.1, ω.1) (cheap ω.2) := by
  have hcard := ht.1.1
  rw [Fintype.card_bool, Fintype.card_fin] at hcard
  obtain ⟨⟨b, j⟩, hb, heq⟩ := exists_eq_insert_iff.mpr
    ⟨cheap_subset h ht, by rw [card_cheap]; omega⟩
  have hbj : b = !ω.2 j := Bool.eq_not_iff.mpr (fun h' => hb ((mem_cheap _ _ _).mpr h'.symm))
  subst b
  have hmin := ht.2 _ (spanning ω.2 ω.1)
  rw [← heq, sum_insert hb, sum_insert (heavy_notMem _ _), heavy_eq h, heavy_eq h] at hmin
  have hj : j = ω.1 := by
    by_contra hne
    exact (not_le_of_gt (h.2.2 j hne)) (le_of_add_le_add_right hmin)
  rw [← heq, hj]

theorem cell_tree (h : twoRowCell ω w) :
    (∃! T, isMinimumTree w T) ∧
    ∀ T, isMinimumTree w T → ∀ b j, (b, j) ∈ T ↔ ω.1 = j ∨ ω.2 j = b := by
  constructor
  · let : Nonempty (Fin n) := ⟨ω.1⟩
    obtain ⟨T, ht⟩ := exists_min_tree w
    exact ⟨T, ht, fun S hs => (minimum_eq h hs).trans (minimum_eq h ht).symm⟩
  intro T ht b j
  rw [minimum_eq h ht, mem_insert, mem_cheap]
  constructor
  · rintro (he | he)
    · exact Or.inl (congrArg Prod.snd he).symm
    · exact Or.inr he
  · rintro (rfl | he)
    · rcases Bool.eq_or_eq_not b (ω.2 ω.1) with hb | hb
      · exact Or.inr hb.symm
      · exact Or.inl (by rw [hb])
    · exact Or.inr he

end BipartiteMST.TwoRow
