module

public import BipartiteMstPnc.PercParts

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical

namespace CorePerc
variable {m : ℕ}

private def oldVert : Vert m → Option (Fin m) ⊕ Option (Fin m) := Sum.map some some

/-- Restrict a stable colouring of the full graph to the core. -/
private theorem lift_link (H : Small m) (u v : Bits m) {x y : Vert m} (h : linked H x y) :
    linked (joinGraph H u v false) (oldVert x) (oldVert y) :=
  fun c e => h (fun z => c (oldVert z)) (fun i j hij => e (some i) (some j) hij)

private def paint (H : Small m) (L R : Prop) (f : Part m → Prop) :
    Option (Fin m) ⊕ Option (Fin m) → Prop
  | .inl none => L
  | .inr none => R
  | .inl (some i) => f (block H (.inl i))
  | .inr (some j) => f (block H (.inr j))

/-- When the edge between marks is absent, a component colouring extends to the
full graph if each component agrees with every mark touching it. -/
private theorem paint_stable (H : Small m) (u v : Bits m) (L R : Prop) (f : Part m → Prop)
    (hl : ∀ C ∈ coreParts H, hit (right C) u → (L ↔ f C))
    (hr : ∀ C ∈ coreParts H, hit (left C) v → (f C ↔ R)) :
    ∀ i j, joinGraph H u v false (i, j) = true →
      (paint H L R f (.inl i) ↔ paint H L R f (.inr j)) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => cases hij
    | some j =>
      have hj := (mem_part_iff (block_mem H (.inr j)) (.inr j)).mpr rfl
      exact hl _ (block_mem H (.inr j)) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hij⟩
  | some i =>
    cases j with
    | none =>
      have hi := (mem_part_iff (block_mem H (.inl i)) (.inl i)).mpr rfl
      exact hr _ (block_mem H (.inl i)) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hij⟩
    | some j =>
      have h : linked H (.inl i) (.inr j) := fun _ e => e i j hij
      change f (block H (.inl i)) ↔ f (block H (.inr j))
      rw [(block_eq_iff H _ _).mpr h]

private theorem left_cut (H : Small m) (u v : Bits m) (hc : clean H u v) :
    ∀ i j, joinGraph H u v false (i, j) = true →
      (paint H True False (fun C => hit (right C) u) (.inl i) ↔
       paint H True False (fun C => hit (right C) u) (.inr j)) :=
  paint_stable H u v True False (fun C => hit (right C) u)
    (fun _ _ hu => ⟨fun _ => hu, fun _ => trivial⟩)
    (fun C hC hv => ⟨fun hu => hc C hC ⟨hu, hv⟩, False.elim⟩)

private theorem separate_iff (H : Small m) (u v : Bits m) :
    ¬linked (joinGraph H u v false) (.inl none) (.inr none) ↔ clean H u v := by
  constructor
  · intro hs C hC h
    obtain ⟨⟨j, hj, hu⟩, ⟨i, hi, hv⟩⟩ := h
    have hj' := (mem_part_iff hC (.inr j)).mp (Finset.mem_filter.mp hj).2
    have hi' := (mem_part_iff hC (.inl i)).mp (Finset.mem_filter.mp hi).2
    have hji := (block_eq_iff H _ _).mp (hj'.trans hi'.symm)
    exact hs fun c e => (e none (some j) hu).trans
      ((lift_link H u v hji c e).trans (e (some i) none hv))
  · intro hc h
    exact (h _ (left_cut H u v hc)).mp trivial

private theorem link_left (H : Small m) (u v : Bits m) (hc : clean H u v) (x : Vert m) :
    linked (joinGraph H u v false) (oldVert x) (.inl none) ↔ hit (right (block H x)) u := by
  constructor
  · intro h
    have hx := (h _ (left_cut H u v hc)).mpr trivial
    cases x <;> exact hx
  · rintro ⟨j, hj, hu⟩ c e
    have hxj := (mem_block H x (.inr j)).mp (Finset.mem_filter.mp hj).2
    exact (lift_link H u v hxj c e).trans (e none (some j) hu).symm

private theorem link_right (H : Small m) (u v : Bits m) (hc : clean H u v) (x : Vert m) :
    linked (joinGraph H u v false) (oldVert x) (.inr none) ↔ hit (left (block H x)) v := by
  constructor
  · intro h
    have cut := paint_stable H u v False True (fun C => hit (left C) v)
      (fun C hC hu => ⟨False.elim, fun hv => hc C hC ⟨hu, hv⟩⟩)
      (fun _ _ hv => ⟨fun _ => trivial, fun _ => hv⟩)
    have hx := (h _ cut).mpr trivial
    cases x <;> exact hx
  · rintro ⟨i, hi, hv⟩ c e
    have hxi := (mem_block H x (.inl i)).mp (Finset.mem_filter.mp hi).2
    exact (lift_link H u v hxi c e).trans (e (some i) none hv)

/-- In a clean assignment the two sides of each core component have
opposite per-vertex contributions. -/
theorem markScore_join (H : Small m) (u v : Bits m) (b : Bool) :
    markScore (joinGraph H u v b) = if b then 0 else score H u v := by
  cases b with
  | true =>
    have h : linked (joinGraph H u v true) (.inl none) (.inr none) := fun _ e => e none none rfl
    simp [markScore, bit, h]
  | false =>
    change markScore (joinGraph H u v false) = score H u v
    rw [markScore, score, separate_iff]
    by_cases hc : clean H u v
    · let f := fun C : Part m => bit (hit (left C) v) - bit (hit (right C) u)
      let w := joinGraph H u v false
      have hx (x : Vert m) :
          bit (linked w (oldVert x) (.inr none)) - bit (linked w (oldVert x) (.inl none)) =
            f (block H x) := by
        unfold w
        rw [link_right H u v hc x, link_left H u v hc x]
      have hl : (∑ i : Fin m, (bit (linked w (.inl (some i)) (.inr none)) -
          bit (linked w (.inl (some i)) (.inl none)))) = ∑ i, f (block H (.inl i)) :=
        Finset.sum_congr rfl fun i _ => hx (.inl i)
      have hr : (∑ j : Fin m, (bit (linked w (.inr (some j)) (.inl none)) -
          bit (linked w (.inr (some j)) (.inr none)))) = ∑ j, -f (block H (.inr j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hx (.inr j), neg_sub]
        rfl
      rw [hl, hr, sum_left H f, Finset.sum_neg_distrib, sum_right H f, ← sub_eq_add_neg,
        ← Finset.sum_sub_distrib]
      refine congrArg (bit (clean H u v) * ·) (Finset.sum_congr rfl fun C _ => ?_)
      exact (sub_mul ((left C).card : ℝ) (right C).card (f C)).symm
    · simp [bit, hc]

end CorePerc
