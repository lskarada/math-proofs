module

public import BipartiteMstPnc.RectBasic

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace Rect
variable {A B : Type} [Fintype A] [Fintype B]

private theorem part_cut {S : Graph A B} {C : Part A B} (hc : C ∈ rectParts S)
    (i : A) (j : B) (h : S (i,j) = true) :
    Sum.inl i ∈ C ↔ Sum.inr j ∈ C := by
  rw [mem_part_iff hc, mem_part_iff hc,
    (comp_eq_iff S (.inl i) (.inr j)).mpr (fun _ g => g i j h)]

private theorem comp_reveal_sub (S : Graph A B) (e : A × B) (x : A ⊕ B) :
    comp S x ⊆ comp (reveal S e) x := by
  intro y hy
  refine (mem_comp _ _ _).mpr fun c hc => (mem_comp _ _ _).mp hy c fun i j h => hc i j ?_
  simp [reveal, h]

/-- A cut stable on the old edges and on the new edge contains the new component
of each of its vertices. -/
private theorem comp_reveal_cut {S : Graph A B} {e : A × B} {x : A ⊕ B} {C : Part A B}
    (hx : x ∈ C) (hc : ∀ i j, S (i,j) = true → (Sum.inl i ∈ C ↔ Sum.inr j ∈ C))
    (he : Sum.inl e.1 ∈ C ↔ Sum.inr e.2 ∈ C) :
    comp (reveal S e) x ⊆ C := by
  intro y hy
  refine ((mem_comp _ _ _).mp hy (fun z => z ∈ C) ?_).mp hx
  intro i j hij
  by_cases h : (i,j) = e
  · subst e
    exact he
  · exact hc i j (by simpa [reveal, h] using hij)

private theorem comp_reveal_fixed {S : Graph A B} {e : A × B} (x : A ⊕ B)
    (he : comp S (.inl e.1) = comp S x ↔ comp S (.inr e.2) = comp S x) :
    comp (reveal S e) x = comp S x := by
  have hx := comp_mem S x
  apply Finset.Subset.antisymm _ (comp_reveal_sub S e x)
  apply comp_reveal_cut ((mem_part_iff hx _).mpr rfl) (part_cut hx)
  rwa [mem_part_iff hx, mem_part_iff hx]

private theorem parts_reveal_same {S : Graph A B} {e : A × B} (h : ¬ cross S e) :
    rectParts (reveal S e) = rectParts S := by
  have hc := (comp_eq_iff S (.inl e.1) (.inr e.2)).mpr (not_not.mp h)
  rw [parts_image, parts_image]
  exact Finset.image_congr fun x _ => comp_reveal_fixed x (by rw [hc])

/-- The union of the endpoint classes is itself one class after revealing the edge. -/
private theorem union_mem_reveal (S : Graph A B) (e : A × B) :
    comp S (.inl e.1) ∪ comp S (.inr e.2) ∈ rectParts (reveal S e) := by
  have hp := comp_mem S (.inl e.1)
  have hq := comp_mem S (.inr e.2)
  have hl := Finset.mem_union_left (comp S (.inr e.2)) ((mem_part_iff hp _).mpr rfl)
  have hr := Finset.mem_union_right (comp S (.inl e.1)) ((mem_part_iff hq _).mpr rfl)
  have hnew : comp (reveal S e) (.inl e.1) = comp (reveal S e) (.inr e.2) :=
    (comp_eq_iff _ _ _).mpr (fun _ g => g e.1 e.2 (by simp [reveal]))
  suffices comp (reveal S e) (.inl e.1) = comp S (.inl e.1) ∪ comp S (.inr e.2) by
    rw [← this]
    exact comp_mem _ _
  apply Finset.Subset.antisymm
  · refine comp_reveal_cut hl ?_ (iff_of_true hl hr)
    intro i j hij
    rw [Finset.mem_union, Finset.mem_union, part_cut hp i j hij, part_cut hq i j hij]
  · refine Finset.union_subset (comp_reveal_sub S e _) ?_
    rw [hnew]
    exact comp_reveal_sub S e _

/-- All other classes are unchanged. -/
private theorem parts_reveal (S : Graph A B) (e : A × B) :
    rectParts (reveal S e) =
      insert (comp S (.inl e.1) ∪ comp S (.inr e.2))
        (((rectParts S).erase (comp S (.inl e.1))).erase (comp S (.inr e.2))) := by
  have hu := union_mem_reveal S e
  ext C
  rw [Finset.mem_insert, Finset.mem_erase, Finset.mem_erase]
  constructor
  · rw [parts_image (reveal S e)]
    intro hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    by_cases h : x ∈ comp S (.inl e.1) ∪ comp S (.inr e.2)
    · exact Or.inl ((mem_part_iff hu x).mp h)
    rw [Finset.mem_union, mem_part_iff (comp_mem S _), mem_part_iff (comp_mem S _),
      not_or] at h
    rw [comp_reveal_fixed x (iff_of_false (Ne.symm h.1) (Ne.symm h.2))]
    exact Or.inr ⟨h.2, h.1, comp_mem S x⟩
  · rintro (rfl | ⟨hq, hp, hc⟩)
    · exact hu
    rw [parts_image S] at hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    rw [← comp_reveal_fixed (e := e) x (iff_of_false (Ne.symm hp) (Ne.symm hq))]
    exact comp_mem _ _

theorem K_step (S : Graph A B) (e : A × B) :
    K S - K (reveal S e) = if cross S e then 1 else 0 := by
  unfold K
  split
  next h =>
    have hp := comp_mem S (.inl e.1)
    have hq := comp_mem S (.inr e.2)
    have hne : comp S (.inr e.2) ≠ comp S (.inl e.1) :=
      fun he => h ((comp_eq_iff _ _ _).mp he.symm)
    have hc : (rectParts (reveal S e)).card + 1 = (rectParts S).card := by
      rw [parts_reveal, Finset.card_insert_of_notMem,
        Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne, hq⟩),
        Finset.card_erase_add_one hp]
      intro hu
      obtain ⟨_, hne', hu'⟩ := (Finset.mem_erase.mp hu).imp_right Finset.mem_erase.mp
      exact hne' ((mem_part_iff hu' _).mp
        (Finset.mem_union_left _ ((mem_part_iff hp _).mpr rfl))).symm
    rw [← hc, Nat.cast_add, Nat.cast_one]
    ring
  next h => rw [parts_reveal_same h, sub_self]

/-- Each endpoint contributes one incidence to the joined class, and none elsewhere. -/
private theorem merge_sums {S : Graph A B} {F : Forest A B} {e : A × B}
    (h : Inv S F) (he : e ∉ F) (hx : cross S e)
    (C : Part A B) (hc : C ∈ rectParts (reveal S e)) :
    (∑ i ∈ left C, deg (insert e F) (.inl i)) = a C + b C - 1 ∧
    (∑ j ∈ right C, deg (insert e F) (.inr j)) = a C + b C - 1 := by
  have hl : (∑ i ∈ left C, deg (insert e F) (.inl i)) =
      (∑ i ∈ left C, deg F (.inl i)) + if Sum.inl e.1 ∈ C then 1 else 0 := by
    simp [deg_insert he, Finset.sum_add_distrib, left]
  have hr : (∑ j ∈ right C, deg (insert e F) (.inr j)) =
      (∑ j ∈ right C, deg F (.inr j)) + if Sum.inr e.2 ∈ C then 1 else 0 := by
    simp [deg_insert he, Finset.sum_add_distrib, right]
  rw [hl, hr]
  let P := comp S (.inl e.1)
  let Q := comp S (.inr e.2)
  have hp := comp_mem S (.inl e.1)
  have hq := comp_mem S (.inr e.2)
  rw [parts_reveal, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase] at hc
  rcases hc with rfl | ⟨hq', hp', hc⟩
  · have hdis (z : A ⊕ B) (hz : z ∈ P) (hz' : z ∈ Q) : False :=
      hx ((comp_eq_iff _ _ _).mp
        (((mem_part_iff hp z).mp hz).symm.trans ((mem_part_iff hq z).mp hz')))
    have dl : Disjoint (left P) (left Q) :=
      Finset.disjoint_filter.mpr fun i _ => hdis (.inl i)
    have dr : Disjoint (right P) (right Q) :=
      Finset.disjoint_filter.mpr fun j _ => hdis (.inr j)
    have ul : left (P ∪ Q) = left P ∪ left Q := by ext i; simp [left]
    have ur : right (P ∪ Q) = right P ∪ right Q := by ext i; simp [right]
    have hu : a (P ∪ Q) + b (P ∪ Q) - 1 = (a P + b P - 1) + (a Q + b Q - 1) + 1 := by
      unfold a b
      rw [ul, ur, Finset.card_union_of_disjoint dl, Finset.card_union_of_disjoint dr,
        Nat.cast_add, Nat.cast_add]
      ring
    have hi := Finset.mem_union_left Q ((mem_part_iff hp _).mpr rfl)
    have hj := Finset.mem_union_right P ((mem_part_iff hq _).mpr rfl)
    rw [hu, ite_eq_left hi, ite_eq_left hj, ul, ur, Finset.sum_union dl, Finset.sum_union dr,
      h.rows _ hp, h.rows _ hq, h.cols _ hp, h.cols _ hq]
    exact ⟨rfl, rfl⟩
  · have hi : Sum.inl e.1 ∉ C := fun hm => hp' ((mem_part_iff hc _).mp hm).symm
    have hj : Sum.inr e.2 ∉ C := fun hm => hq' ((mem_part_iff hc _).mp hm).symm
    rw [ite_eq_right hi, ite_eq_right hj, add_zero, add_zero]
    exact ⟨h.rows C hc, h.cols C hc⟩

/-- The Kruskal update preserves the incidence count on each side of every class. -/
theorem merge_inv {S : Graph A B} {F : Forest A B} (h : Inv S F) (e : A × B)
    (he : e ∈ pool S) : Inv (reveal S e) (takeEdge S F e) := by
  have seen (f) (hf : f ∈ F) : reveal S e f = true := by simp [reveal, h.seen f hf]
  unfold takeEdge
  split
  next hx =>
    have he' : e ∉ F := fun hf => Bool.false_ne_true
      (((Finset.mem_filter.mp he).2).symm.trans (h.seen e hf))
    refine ⟨?_, fun C hc => (merge_sums h he' hx C hc).1,
      fun C hc => (merge_sums h he' hx C hc).2⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · simp [reveal]
    · exact seen f hf
  next hx =>
    refine ⟨seen, ?_, ?_⟩ <;> rw [parts_reveal_same hx]
    · exact h.rows
    · exact h.cols

end Rect
