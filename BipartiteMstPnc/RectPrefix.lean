module

public import BipartiteMstPnc.RectEnds
public import BipartiteMstPnc.RectMerge
public import BipartiteMstPnc.RectDrift
public import BipartiteMstPnc.WeightCut
public import BipartiteMstPnc.WeightHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open BipartiteMST MeasureTheory
open scoped Classical
namespace Rect
variable {A B : Type} [Fintype A] [Fintype B]

open WeightLaw

variable {S : Graph A B} {F : Forest A B} {H : Set (A × B → ℝ)}

def Forced (H : Set (A × B → ℝ)) (F : Forest A B) : Prop :=
  ∀ w ∈ H, ∀ T, isMinimumTree w T → F ⊆ T

theorem pool_step (S : Graph A B) (e : A × B) : pool (reveal S e) = (pool S).erase e := by
  ext f
  by_cases h : f = e <;> simp [pool, reveal, h]

theorem forced_step (hf : Forced H F) (S : Graph A B) (e : A × B) :
    Forced (least H (pool S) e) (takeEdge S F e) := by
  intro w hw T ht
  have hf' := hf w hw.1 T ht
  unfold takeEdge
  split
  · next hc =>
    refine Finset.insert_subset ?_ hf'
    let c := fun x => comp S (.inl e.1) = comp S x
    refine cut_forced ht c e (fun h => hc ((comp_eq_iff S _ _).mp (h.mp rfl))) ?_
    intro f h ne
    refine hw.2 f (cross_in_pool ?_) ne
    intro hl
    exact h (iff_of_eq (congrArg (comp S (.inl e.1) = ·) ((comp_eq_iff S _ _).mpr hl)))
  · exact hf'

def Profile (S : Graph A B) (F : Forest A B) (w : A × B → ℝ) : Prop :=
  (∃! T, isMinimumTree w T) ∧ ∀ T, isMinimumTree w T →
    T ⊆ F ∪ pool S ∧ ∀ t : ℝ, (∀ f, S f = true → w f ≤ t) →
      ((T.filter fun e => t < w e).card : ℝ) = K (fun e => decide (w e ≤ t))

theorem heavy_eq {T : Forest A B} {w : A × B → ℝ} (ht : isMinimumTree w T)
    (h : Inv S F) (hf : F ⊆ T) (hs : T ⊆ F ∪ pool S)
    (t : ℝ) (hl : ∀ f, S f = true → w f ≤ t) (hh : ∀ f ∈ pool S, t < w f) :
    ((T.filter fun e => t < w e).card : ℝ) = K (fun e => decide (w e ≤ t)) := by
  have eq : (fun e => decide (w e ≤ t)) = S := by
    funext f
    cases hx : S f with
    | true => simp [hl f hx]
    | false => simp [(hh f (by simp [pool,hx])).not_ge]
  have sets : T.filter (fun e => t < w e) = T \ F := by
    ext f
    rw [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun a => ⟨a.1, fun b => a.2.not_ge (hl _ (h.seen _ b))⟩,
      fun a => ⟨a.1, hh _ ((Finset.mem_union.mp (hs a.1)).resolve_left a.2)⟩⟩
  rw [eq, sets, Finset.card_sdiff_of_subset hf, Nat.cast_sub (Finset.card_le_card hf), size_inv h]
  have hc : (T.card : ℝ) + 1 = Fintype.card A + (Fintype.card B : ℝ) := by exact_mod_cast ht.1.1
  linarith

theorem profile_step {e : A × B} (he : e ∈ pool S) (h : Inv S F) (hf : Forced H F)
    {w : A × B → ℝ} (hw : w ∈ least H (pool S) e)
    (hp : Profile (reveal S e) (takeEdge S F e) w) : Profile S F w := by
  refine ⟨hp.1, fun T ht => ?_⟩
  obtain ⟨hts,htk⟩ := hp.2 T ht
  rw [pool_step] at hts
  have sub : T ⊆ F ∪ pool S := by
    intro f hft
    rcases Finset.mem_union.mp (hts hft) with h'|h'
    · unfold takeEdge at h'
      split at h'
      · rcases Finset.mem_insert.mp h' with rfl|h'
        · exact Finset.mem_union_right _ he
        · exact Finset.mem_union_left _ h'
      · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h')
  refine ⟨sub, fun t hl => ?_⟩
  rcases le_or_gt (w e) t with hle|hgt
  · apply htk t
    intro f hfs
    by_cases hfe : f = e
    · exact hfe.symm ▸ hle
    · exact hl f (by simpa [reveal,hfe] using hfs)
  · refine heavy_eq ht h (hf _ hw.1 T ht) sub t hl ?_
    intro f hfs
    rcases eq_or_ne f e with rfl|hne
    · exact hgt
    · exact hgt.trans (hw.2 f hfs hne)


variable [Nonempty A] [Nonempty B]

theorem forced_end (h : Inv (fun _ => true) F) (hf : Forced H F) (w) (hw : w ∈ H) :
    ∀ T, isMinimumTree w T ↔ T = F := by
  have u (T) (ht : isMinimumTree w T) : T = F := by
    apply Eq.symm
    refine Finset.eq_of_subset_of_card_le (hf w hw T ht) ?_
    have hs := size_inv h
    rw [K_full] at hs
    have hc : (T.card : ℝ) + 1 = Fintype.card A + (Fintype.card B : ℝ) := by exact_mod_cast ht.1.1
    exact_mod_cast (show (T.card : ℝ) ≤ F.card by linarith)
  obtain ⟨T, ht⟩ := exists_min_tree w
  exact fun U => ⟨u U, fun heq => (heq.trans (u T ht).symm).symm ▸ ht⟩

theorem profile_end (h : Inv (fun _ => true) F) (hf : Forced H F) (w) (hw : w ∈ H) :
    Profile (fun _ => true) F w := by
  have u := forced_end h hf w hw
  refine ⟨⟨F, (u F).mpr rfl, fun T => (u T).mp⟩, fun T ht => ?_⟩
  have sub : T ⊆ F ∪ pool (fun _ => true) :=
    fun _ ht' => Finset.mem_union_left _ (by rwa [← (u T).mp ht])
  exact ⟨sub, fun t hl => heavy_eq ht h (hf _ hw _ ht) sub t hl (by simp [pool])⟩

end Rect
