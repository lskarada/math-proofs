module

public import BipartiteMstPnc.WeightDefs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

@[expose] public section

open Finset

namespace BipartiteMST

variable {A B : Type} [Fintype A] [Fintype B]

/-- The stars at opposite centers share exactly their central edge. -/
private theorem double_star (a₀ : A) (b₀ : B) : ∃ T : Finset (A × B), spanningTree T := by
  classical
  let L := univ.image fun a : A => (a, b₀)
  let R := univ.image fun b : B => (a₀, b)
  refine ⟨L ∪ R, ?_, ?_⟩
  · have hL : L.card = Fintype.card A :=
      card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
    have hR : R.card = Fintype.card B :=
      card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    have hi : L ∩ R = {(a₀, b₀)} := by
      ext ⟨a, b⟩
      simp [L, R, eq_comm, and_comm]
    simpa only [hi, card_singleton, hL, hR] using card_union_add_card_inter L R
  · intro c hc
    have hL (a : A) : c (.inl a) ↔ c (.inr b₀) :=
      hc (a, b₀) (mem_union_left _ (mem_image_of_mem _ (mem_univ a)))
    have hR (b : B) : c (.inl a₀) ↔ c (.inr b) :=
      hc (a₀, b) (mem_union_right _ (mem_image_of_mem _ (mem_univ b)))
    have h (v : A ⊕ B) : c v ↔ c (.inr b₀) := by
      cases v with
      | inl a => exact hL a
      | inr b => exact (hR b).symm.trans (hL a₀)
    exact fun x y => (h x).trans (h y).symm

/-- Real weights attain a minimum over the nonempty finite family of spanning trees. -/
theorem exists_min_tree [Nonempty A] [Nonempty B] (w : A × B → ℝ) :
    ∃ T, isMinimumTree w T := by
  classical
  obtain ⟨T, hT⟩ := double_star (Classical.arbitrary A) (Classical.arbitrary B)
  let trees := (univ : Finset (Finset (A × B))).filter spanningTree
  have ht (S : Finset (A × B)) : S ∈ trees ↔ spanningTree S := by simp [trees]
  obtain ⟨S, hS, hmin⟩ := trees.exists_min_image (fun S => ∑ e ∈ S, w e) ⟨T, (ht T).2 hT⟩
  exact ⟨S, (ht S).1 hS, fun U hU => hmin U ((ht U).2 hU)⟩

private theorem toggle_iff {p q r s : Prop} :
    (¬ ((p ↔ r) ↔ (q ↔ s))) ↔ (¬ (p ↔ q) ↔ (r ↔ s)) := by
  grind

/-- Exchange across a cut by decreasing its set of crossings in the original tree. -/
private theorem cut_exchange [DecidableEq (A × B)] {T : Finset (A × B)} (hT : spanningTree T)
    (c : A ⊕ B → Prop) (e : A × B) (he : ¬ (c (.inl e.1) ↔ c (.inr e.2))) (hne : e ∉ T) :
    ∃ f ∈ T, (¬ (c (.inl f.1) ↔ c (.inr f.2))) ∧ spanningTree (insert e (T.erase f)) := by
  classical
  let crosses (d : A ⊕ B → Prop) (f : A × B) := ¬ (d (.inl f.1) ↔ d (.inr f.2))
  let edges (d : A ⊕ B → Prop) := T.filter (crosses d)
  have mem_edges (d : A ⊕ B → Prop) (f : A × B) : f ∈ edges d ↔ f ∈ T ∧ crosses d f :=
    mem_filter
  induction hS : edges c using Finset.strongInductionOn generalizing c with | _ S ih
  subst S
  obtain ⟨f, hf, hcf⟩ : ∃ f ∈ T, crosses c f := by
    by_contra h
    exact he (hT.2 c (fun g hg => Classical.byContradiction fun hcg => h ⟨g, hg, hcg⟩) _ _)
  by_cases hconn : ∀ d : A ⊕ B → Prop,
      (∀ g ∈ insert e (T.erase f), (d (.inl g.1) ↔ d (.inr g.2))) → ∀ a b, d a ↔ d b
  · refine ⟨f, hf, hcf, ?_, hconn⟩
    have hne' : e ∉ T.erase f := fun h => hne (mem_of_mem_erase h)
    rw [card_insert_of_notMem hne', card_erase_add_one hf, hT.1]
  -- A nonconstant coloring of the exchanged graph must separate the endpoints of f.
  obtain ⟨d, hd⟩ := not_forall.mp hconn
  obtain ⟨hd, hnc⟩ := Classical.not_imp.mp hd
  have hdf : crosses d f := by
    intro h
    apply hnc
    apply hT.2 d
    intro g hg
    by_cases hgf : g = f
    · subst g
      exact h
    exact hd g (mem_insert_of_mem (mem_erase.mpr ⟨hgf, hg⟩))
  -- Toggle c by d. This leaves e separated and removes f from the tree crossings.
  let c' (v : A ⊕ B) := c v ↔ d v
  have he' : crosses c' e :=
    toggle_iff.mpr ⟨fun _ => hd e (mem_insert_self _ _), fun _ => he⟩
  have hsub : edges c' ⊆ (edges c).erase f := by
    intro g hg
    obtain ⟨hgT, hcg⟩ := (mem_edges c' g).mp hg
    have hiff : crosses c g ↔ (d (.inl g.1) ↔ d (.inr g.2)) := toggle_iff.mp hcg
    have hgf : g ≠ f := by
      rintro rfl
      exact hdf (hiff.mp hcf)
    have hdg := hd g (mem_insert_of_mem (mem_erase.mpr ⟨hgf, hgT⟩))
    exact mem_erase.mpr ⟨hgf, (mem_edges c g).mpr ⟨hgT, hiff.mpr hdg⟩⟩
  have hlt : edges c' ⊂ edges c :=
    ssubset_iff_exists_subset_erase.mpr ⟨f, (mem_edges c f).mpr ⟨hf, hcf⟩, hsub⟩
  obtain ⟨g, hg, hcg, htree⟩ := ih _ hlt c' he' rfl
  have hg' : g ∈ edges c' := (mem_edges c' g).mpr ⟨hg, hcg⟩
  exact ⟨g, hg, ((mem_edges c g).mp (mem_of_mem_erase (hsub hg'))).2, htree⟩

/-- A uniquely lightest edge across a cut belongs to every minimum spanning tree. -/
theorem cut_forced {w : A × B → ℝ} {T : Finset (A × B)} (hT : isMinimumTree w T)
    (c : A ⊕ B → Prop) (e : A × B) (he : ¬ (c (.inl e.1) ↔ c (.inr e.2)))
    (hw : ∀ f : A × B, (¬ (c (.inl f.1) ↔ c (.inr f.2))) → f ≠ e → w e < w f) :
    e ∈ T := by
  classical
  by_contra hne
  obtain ⟨f, hf, hcf, hs⟩ := cut_exchange hT.1 c e he hne
  have hne' : e ∉ T.erase f := fun h => hne (mem_of_mem_erase h)
  have hlt := hw f hcf (fun h => hne (h ▸ hf))
  have hmin := hT.2 _ hs
  rw [sum_insert hne', ← add_sum_erase T w hf] at hmin
  exact (not_le_of_gt (add_lt_add_left hlt _)) hmin

end BipartiteMST
