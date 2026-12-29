module

public import BipartiteMstPnc.RankBasic

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace RankMST
variable {n : ℕ}

/-- The vertex permutation may exchange the two ends of an edge. -/
private def preservesEnds (σ : Equiv.Perm (E n)) (τ : Equiv.Perm (Vertex n)) : Prop :=
  ∀ e, (τ (.inl e.1) = .inl (σ e).1 ∧ τ (.inr e.2) = .inr (σ e).2) ∨
    (τ (.inl e.1) = .inr (σ e).2 ∧ τ (.inr e.2) = .inl (σ e).1)

private theorem joined_symm (C : Vertex n → Vertex n → Prop)
    (hs : ∀ u v, C u v ↔ C v u) (e : E n) (u v : Vertex n) :
    joined C e u v ↔ joined C e v u := by
  unfold joined
  rw [hs u v]
  simp only [and_comm, or_comm]

/-- Couple the two drawings by applying the same relabeling at every step. -/
private theorem draw_equiv (σ : Equiv.Perm (E n)) (τ : Equiv.Perm (Vertex n))
    (hστ : preservesEnds σ τ) (F G : X n → ℝ)
    (hf : ∀ x y : X n, (∀ e, x e = y (σ e)) → F x = G y)
    (t : ℕ) (P Q : Finset (E n)) (C D : Vertex n → Vertex n → Prop) (x y : X n)
    (hp : ∀ e, e ∈ P ↔ σ e ∈ Q) (hs : ∀ u v, C u v ↔ C v u)
    (hc : ∀ u v, C u v ↔ D (τ u) (τ v)) (hx : ∀ e, x e = y (σ e)) :
    rankDraw n F t P C x = rankDraw n G t Q D y := by
  induction t generalizing P Q C D x y with
  | zero => exact hf x y hx
  | succ t ih =>
    rw [rankDraw, rankDraw, Finset.card_equiv σ hp]
    apply congrArg ((1 / (Q.card : ℝ)) * ·)
    refine Finset.sum_equiv σ hp fun e _ => ?_
    dsimp only
    have he : ∀ f, f ∈ P.erase e ↔ σ f ∈ Q.erase (σ e) := by
      intro f
      simp only [Finset.mem_erase, ne_eq, σ.injective.eq_iff, hp]
    have test : C (.inl e.1) (.inr e.2) ↔ D (.inl (σ e).1) (.inr (σ e).2) := by
      rcases hστ e with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [hc, ha, hb]
      · rw [hs, hc, ha, hb]
    by_cases h : C (.inl e.1) (.inr e.2)
    · rw [ite_eq_left h, ite_eq_left (test.mp h)]
      exact ih _ _ _ _ _ _ he hs hc hx
    rw [ite_eq_right h, ite_eq_right (mt test.mpr h)]
    refine ih _ _ (joined C e) (joined D (σ e)) (bump x e) (bump y (σ e))
      he (joined_symm C hs e) ?_ ?_
    · intro u v
      unfold joined
      rcases hστ e with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp only [hc, ha, hb]
      · simp only [hc, ha, hb, or_comm]
    · intro f
      simp only [bump, hx, σ.injective.eq_iff]

private theorem avg_equiv (σ : Equiv.Perm (E n)) (τ : Equiv.Perm (Vertex n))
    (hστ : preservesEnds σ τ) (F G : X n → ℝ)
    (hf : ∀ x y : X n, (∀ e, x e = y (σ e)) → F x = G y) :
    avg F = avg G :=
  draw_equiv σ τ hστ F G hf _ Finset.univ Finset.univ Eq Eq _ _
    (fun _ => by simp) (fun _ _ => eq_comm) (fun _ _ => τ.injective.eq_iff.symm)
    (fun _ => rfl)

theorem marg_eq (a b : E n) : kruskalMarg n a = kruskalMarg n b := by
  let p := Equiv.swap a.1 b.1
  let q := Equiv.swap a.2 b.2
  refine avg_equiv (Equiv.prodCongr p q) (Equiv.sumCongr p q)
    (fun _ => .inl ⟨rfl, rfl⟩) (fun x => x a) (fun x => x b) ?_
  intro x y hx
  have ha : Equiv.prodCongr p q a = b := Prod.ext (Equiv.swap_apply_left ..)
    (Equiv.swap_apply_left ..)
  exact (hx a).trans (congrArg y ha)

/-- The second swap fixes the image of the first coordinate. -/
private theorem two_targets (a b c d : Fin n) (h : a = b ↔ c = d) :
    ∃ p : Equiv.Perm (Fin n), p a = c ∧ p b = d := by
  let s := Equiv.swap a c
  have hs : s a = c := Equiv.swap_apply_left ..
  by_cases hab : a = b
  · exact ⟨s, hs, by rw [← hab, hs, h.mp hab]⟩
  have hcb : c ≠ s b := by rw [← hs]; exact s.injective.ne hab
  exact ⟨s.trans (Equiv.swap (s b) d), by
    rw [Equiv.trans_apply, hs, Equiv.swap_apply_of_ne_of_ne hcb (mt h.mpr hab)],
    Equiv.swap_apply_left ..⟩

private theorem joint_aligned (a b c d : E n) (hl : a.1 = b.1 ↔ c.1 = d.1)
    (hr : a.2 = b.2 ↔ c.2 = d.2) : kruskalJoint n a b = kruskalJoint n c d := by
  obtain ⟨p, hpa, hpb⟩ := two_targets _ _ _ _ hl
  obtain ⟨q, hqa, hqb⟩ := two_targets _ _ _ _ hr
  refine avg_equiv (Equiv.prodCongr p q) (Equiv.sumCongr p q)
    (fun _ => .inl ⟨rfl, rfl⟩) (fun x => x a * x b) (fun x => x c * x d) ?_
  intro x y hx
  have ha : Equiv.prodCongr p q a = c := Prod.ext hpa hqa
  have hb : Equiv.prodCongr p q b = d := Prod.ext hpb hqb
  rw [hx a, hx b, ha, hb]

private theorem joint_transpose (a b : E n) :
    kruskalJoint n a b = kruskalJoint n a.swap b.swap := by
  refine avg_equiv (Equiv.prodComm _ _) (Equiv.sumComm _ _)
    (fun _ => .inr ⟨rfl, rfl⟩) (fun x => x a * x b)
    (fun x => x a.swap * x b.swap) ?_
  exact fun _ _ hx => congrArg₂ (· * ·) (hx a) (hx b)

theorem joint_eq (a b c d : E n) (hab : a ≠ b) (hcd : c ≠ d)
    (h : adj a b ↔ adj c d) : kruskalJoint n a b = kruskalJoint n c d := by
  have ha : ¬(a.1 = b.1 ∧ a.2 = b.2) := fun e => hab (Prod.ext e.1 e.2)
  have hc : ¬(c.1 = d.1 ∧ c.2 = d.2) := fun e => hcd (Prod.ext e.1 e.2)
  unfold adj at h
  by_cases hl : a.1 = b.1 ↔ c.1 = d.1
  · exact joint_aligned _ _ _ _ hl (by grind)
  rw [joint_transpose a b]
  apply joint_aligned <;> dsimp only [Prod.swap] <;> grind

end RankMST
