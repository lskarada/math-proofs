module

public import BipartiteMstPnc.WeightCut
public import BipartiteMstPnc.WeightHistory
public import BipartiteMstPnc.RankEnd
public import BipartiteMstPnc.RankMerge
public import BipartiteMstPnc.RankStep
public import BipartiteMstPnc.WeightLaw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set BipartiteMST WeightLaw
open scoped Classical
namespace RankMST

variable {n : ℕ}

def chosen (x : X n) : Finset (E n) := Finset.univ.filter (fun e => x e = 1)

def Forced (x : X n) (H : Set (X n)) : Prop :=
  ∀ w ∈ H, ∀ T, isMinimumTree w T → ∀ e, x e = 1 → e ∈ T

lemma binary_value {x : X n} (hx : ∀ e, x e * x e = x e) (e : E n) :
    x e = if e ∈ chosen x then 1 else 0 := by
  simp only [chosen, Finset.mem_filter, Finset.mem_univ, true_and]
  have hm : x e * (x e - 1) = 0 := by rw [mul_sub, hx e, mul_one, sub_self]
  rcases mul_eq_zero.mp hm with h | h
  · simp [h]
  · simp [sub_eq_zero.mp h]

lemma end_tree (hn : 1 ≤ n) {S : BipState n n} {L R : Fin n → Fin S.k}
    {H : Set (X n)} {x : X n} (h : Inv S L R ∅ x) (hforce : Forced x H)
    {w : X n} (hw : w ∈ H) {T : Finset (E n)} (ht : isMinimumTree w T) :
    T = chosen x := by
  have sub : chosen x ⊆ T := by
    intro e he
    exact hforce w hw T ht e (Finset.mem_filter.mp he).2
  have count : total x = ((chosen x).card : ℝ) := by
    calc
      total x = ∑ e : E n, if e ∈ chosen x then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun e _ => binary_value h.binary e
      _ = _ := by simp
  have ht' := ht.1.1
  simp only [Fintype.card_fin] at ht'
  have hr : (T.card : ℝ) + 1 = n + (n : ℝ) := by exact_mod_cast ht'
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le sub
  have heq : (T.card : ℝ) = (chosen x).card := by linarith [terminal_total hn h]
  exact_mod_cast heq.le

def uniqueEvent (n : ℕ) : Set (X n) := {w | ∃! T, isMinimumTree w T}

def treeEvent (G : Finset (E n) → Prop) : Set (X n) := {w | ∃ T, isMinimumTree w T ∧ G T}

lemma end_evaluates (hn : 1 ≤ n) (ν : Measure (X n)) [IsProbabilityMeasure ν]
    (G : Finset (E n) → Prop) {S : BipState n n} {L R : Fin n → Fin S.k}
    {H : Set (X n)} {x : X n} (h : Inv S L R ∅ x) (hh : History H ∅)
    (hforce : Forced x H) :
    Evaluates ν H (uniqueEvent n) (treeEvent G) (if G (chosen x) then 1 else 0) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hm (w) (hw : w ∈ H) : isMinimumTree w (chosen x) := by
    obtain ⟨T,ht⟩ := exists_min_tree w
    rwa [← end_tree hn h hforce hw ht]
  refine ⟨fun w hw => ⟨chosen x, hm w hw, fun _ ht => end_tree hn h hforce hw ht⟩, ?_⟩
  by_cases hg : G (chosen x)
  · have heq : H ∩ treeEvent G = H := inter_eq_self_of_subset_left
      (fun w hw => ⟨chosen x, hm w hw, hg⟩)
    rw [heq, ite_eq_left hg, mul_one]
    exact ⟨hh.meas, rfl⟩
  · have heq : H ∩ treeEvent G = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro w ⟨hw, T, ht, hg'⟩
      exact hg ((end_tree hn h hforce hw ht) ▸ hg')
    rw [heq, ite_eq_right hg, mul_zero]
    exact ⟨MeasurableSet.empty, measureReal_empty⟩

lemma forced_step {S : BipState n n} {L R : Fin n → Fin S.k}
    {H : Set (X n)} {P : Finset (E n)} {x : X n} (h : Inv S L R P x)
    (hforce : Forced x H) (e : E n) (hc : L e.1 ≠ R e.2) :
    Forced (bump x e) (least H P e) := by
  intro w hw T ht f hval
  by_cases hfe : f = e
  · subst f
    refine cut_forced ht (fun v => Sum.elim L R v = L e.1) e
      (fun hiff => hc (hiff.mp rfl).symm) ?_
    intro g hg hge
    apply hw.2 g _ hge
    exact h.unseen g (fun heq => hg (iff_of_eq (congrArg (· = L e.1) heq)))
  · exact hforce w hw.1 T ht f (by simpa [bump, hfe] using hval)

/-- Simultaneous induction for uniqueness and the exact mass of an arbitrary tree event. -/
theorem evaluate_draw (hn : 1 ≤ n) (ν : Measure (X n)) [IsProbabilityMeasure ν]
    (hs : ∀ σ : Equiv.Perm (E n), MeasurePreserving (fun w : X n => w ∘ σ) ν ν)
    (G : Finset (E n) → Prop) (F : X n → ℝ)
    (hF : ∀ x : X n, (∀ e, x e * x e = x e) → F x = if G (chosen x) then 1 else 0)
    (t : ℕ) {S : BipState n n} {L R : Fin n → Fin S.k}
    {H : Set (X n)} {P : Finset (E n)} {x : X n}
    (h : Inv S L R P x) (hh : History H P) (hforce : Forced x H) (ht : P.card = t) :
    Evaluates ν H (uniqueEvent n) (treeEvent G) (rankDraw n F t P (conn L R) x) := by
  induction t generalizing S H P x with
  | zero =>
    have hp := Finset.card_eq_zero.mp ht
    subst P
    rw [rankDraw, hF x h.binary]
    exact end_evaluates hn ν G h hh hforce
  | succ t ih =>
    rw [rankDraw]
    refine hh.combine ν hs (Finset.card_pos.mp (by omega)) _ ?_
    intro e he
    dsimp only
    have ht' : (P.erase e).card = t := by rw [Finset.card_erase_of_mem he, ht]; rfl
    by_cases ha : L e.1 = R e.2
    · rw [ite_eq_left (show conn L R (.inl e.1) (.inr e.2) from ha)]
      refine ih (S := S) ?_ (hh.step e) (fun w hw => hforce w hw.1) ht'
      refine { h with unseen := ?_, empty := ?_ }
      · intro f hf
        refine Finset.mem_erase.mpr ⟨?_, h.unseen f hf⟩
        rintro rfl
        exact hf ha
      · exact fun f hf => h.empty f (Finset.mem_erase.mp hf).2
    rw [ite_eq_right (show ¬ conn L R (.inl e.1) (.inr e.2) from ha)]
    obtain ⟨i,j,hij,hw,hp⟩ := crossing_pair h e ha
    obtain ⟨L',R',h',hconn⟩ := merge_inv h e he i j hij hw hp
    change Evaluates ν _ _ _ (rankDraw n F t (P.erase e) (joined (conn L R) e) (bump x e))
    rw [← hconn]
    exact ih h' (hh.step e) (forced_step h hforce e ha) ht'

/-- A minimum tree under the product law has the uniform order law on all tree events. -/
theorem iid_draw (hn : 1 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (G : Finset (E n) → Prop) (F : X n → ℝ)
    (hF : ∀ x : X n, (∀ e, x e * x e = x e) → F x = if G (chosen x) then 1 else 0) :
    let ν := Measure.pi (fun _ : E n => μ)
    (∀ᵐ w ∂ν, ∃! T, isMinimumTree w T) ∧ ν.real (treeEvent G) = avg F := by
  let ν := Measure.pi (fun _ : E n => μ)
  let H := {w : X n | Function.Injective w}
  have hh : History H Finset.univ :=
    ⟨measurable_injective, fun _ hw => hw, fun e _ f _ w hw =>
      Function.Injective.comp (show Function.Injective w from hw) (Equiv.swap e f).injective⟩
  obtain ⟨L,R,h,hconn⟩ := init_inv n hn
  have hf : Forced (fun _ => 0) H := fun _ _ _ _ _ hzero => (zero_ne_one hzero).elim
  obtain ⟨hu,_,hr⟩ := evaluate_draw hn ν (WeightLaw.perm μ) G F hF _ h hh hf rfl
  have hfull : ∀ᵐ w ∂ν, w ∈ H := ae_injective μ
  have heq : H =ᵐ[ν] Set.univ := hfull.mono fun _ hw => iff_of_true hw (mem_univ _)
  have ha : H ∩ treeEvent G =ᵐ[ν] treeEvent G :=
    hfull.mono fun _ hw => and_iff_right hw
  rw [measureReal_congr heq, probReal_univ, one_mul, hconn, measureReal_congr ha] at hr
  exact ⟨hfull.mono fun _ hw => hu hw, hr⟩

end RankMST
