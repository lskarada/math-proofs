module

public import BipartiteMstPnc.RankBasic

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace RankMST

variable {n k : ℕ}

/-- The two parts start as disjoint sets of singleton components. -/
theorem init_inv (n : ℕ) (hn : 1 ≤ n) :
    ∃ L R : Fin n → Fin (initState n n hn hn).k,
      Inv (initState n n hn hn) L R Finset.univ (fun _ => 0) ∧ conn L R = Eq := by
  let σ : Vertex n ≃ Fin (n + n) := finSumFinEquiv
  let L := fun u : Fin n => σ (.inl u)
  let R := fun v : Fin n => σ (.inr v)
  have left (i : Fin (n + n)) :
      fiber L i (fun _ => 1) = ((if i.val < n then 1 else 0 : ℕ) : ℝ) := by
    obtain ⟨u, rfl⟩ := σ.surjective i
    cases u with
    | inl u =>
      rw [ite_eq_left (show (σ (.inl u)).val < n from u.isLt)]
      simp [fiber, L, σ.injective.eq_iff]
    | inr v =>
      rw [ite_eq_right (show ¬ (σ (.inr v)).val < n from Nat.not_lt.mpr (Nat.le_add_right n v.val))]
      simp [fiber, L, σ.injective.eq_iff]
  have right (i : Fin (n + n)) :
      fiber R i (fun _ => 1) = ((if i.val < n then 0 else 1 : ℕ) : ℝ) := by
    obtain ⟨u, rfl⟩ := σ.surjective i
    cases u with
    | inl u =>
      rw [ite_eq_left (show (σ (.inl u)).val < n from u.isLt)]
      simp [fiber, R, σ.injective.eq_iff]
    | inr v =>
      rw [ite_eq_right (show ¬ (σ (.inr v)).val < n from Nat.not_lt.mpr (Nat.le_add_right n v.val))]
      simp [fiber, R, σ.injective.eq_iff]
  have hz (i : Fin (initState n n hn hn).k) :
      ((initState n n hn hn).a i : ℝ) + (initState n n hn hn).b i - 1 = 0 := by
    change ((if i.val < n then 1 else 0 : ℕ) : ℝ) + (if i.val < n then 0 else 1 : ℕ) - 1 = 0
    split_ifs <;> simp
  refine ⟨L, R, ⟨left, right, ?_, ?_, fun e _ => Finset.mem_univ e,
    fun _ _ => rfl, fun _ => zero_mul _⟩, ?_⟩
  · intro i
    rw [hz]
    simp [fiber, row]
  · intro i
    rw [hz]
    simp [fiber, col]
  · funext u v
    exact propext (σ.injective.eq_iff (a := u) (b := v))

/-- Replace the discarded label by the surviving one and close the gap. -/
private def relabel {i j : Fin k} (hij : i < j) (u : Fin k) : Fin (k - 1) :=
  if u = j then ⟨i.val, by omega⟩
  else if h : u < j then ⟨u.val, by omega⟩
  else ⟨u.val - 1, by omega⟩

private theorem skip_relabel {i j : Fin k} (hij : i < j) (u : Fin k) :
    skipIdx j (relabel hij u) = if u = j then i else u := by
  apply Fin.ext
  unfold relabel
  split_ifs <;> unfold skipIdx <;> dsimp only <;> split_ifs <;> dsimp only <;> omega

private theorem skip_inj (j : Fin k) : Function.Injective (skipIdx j) := by
  intro r s h
  have h' := congrArg Fin.val h
  unfold skipIdx at h'
  split_ifs at h' <;> dsimp at h' <;> omega

private theorem skip_ne (j : Fin k) (r : Fin (k - 1)) : skipIdx j r ≠ j := by
  intro h
  have h' := congrArg Fin.val h
  unfold skipIdx at h'
  split_ifs at h' <;> dsimp at h' <;> omega

private theorem relabel_eq {i j : Fin k} (hij : i < j) (u v : Fin k) :
    relabel hij u = relabel hij v ↔ u = v ∨ u = i ∧ v = j ∨ u = j ∧ v = i := by
  rw [← (skip_inj j).eq_iff, skip_relabel, skip_relabel]
  split_ifs <;> omega

private theorem fiber_relabel {i j : Fin k} (hij : i < j) (L : Fin n → Fin k)
    (f : Fin n → ℝ) (r : Fin (k - 1)) :
    fiber (relabel hij ∘ L) r f =
      if skipIdx j r = i then fiber L i f + fiber L j f else fiber L (skipIdx j r) f := by
  by_cases hr : skipIdx j r = i
  · rw [ite_eq_left hr]
    unfold fiber
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Function.comp_apply, ← (skip_inj j).eq_iff, skip_relabel, hr]
    by_cases hu : L u = j
    · simp [hu, hij.ne']
    · simp [hu]
  · rw [ite_eq_right hr]
    unfold fiber
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Function.comp_apply, ← (skip_inj j).eq_iff, skip_relabel]
    by_cases hu : L u = j
    · simp [hu, Ne.symm hr, (skip_ne j r).symm]
    · simp [hu]

private theorem merge_counts {i j : Fin k} (hij : i < j) (L : Fin n → Fin k)
    (a : Fin k → ℕ) (h : ∀ t, fiber L t (fun _ => 1) = (a t : ℝ))
    (r : Fin (k - 1)) :
    fiber (relabel hij ∘ L) r (fun _ => 1) = (mergeVec i j a r : ℝ) := by
  rw [fiber_relabel hij]
  unfold mergeVec
  split_ifs <;> simp [h]

private theorem fiber_inc (L : Fin n → Fin k) (f g : Fin n → ℝ) (u : Fin n)
    (hb : ∀ v, g v = f v + if v = u then 1 else 0) (r : Fin k) :
    fiber L r g = fiber L r f + if L u = r then 1 else 0 := by
  calc
    _ = fiber L r f + ∑ v, if v = u then (if L u = r then (1 : ℝ) else 0) else 0 := by
      unfold fiber
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = u
      · subst v
        by_cases hr : L u = r <;> simp [hb, hr]
      · simp [hb, hv]
    _ = _ := by simp

/-- The new edge contributes once to the incidence sum on each side of the merged tree. -/
private theorem merge_degree {i j : Fin k} (hij : i < j) (L : Fin n → Fin k)
    (a b : Fin k → ℕ) (f g : Fin n → ℝ) (u : Fin n)
    (h : ∀ t, fiber L t f = (a t : ℝ) + b t - 1) (hu : L u = i ∨ L u = j)
    (hb : ∀ v, g v = f v + if v = u then 1 else 0) (r : Fin (k - 1)) :
    fiber (relabel hij ∘ L) r g = (mergeVec i j a r : ℝ) + mergeVec i j b r - 1 := by
  have hz : skipIdx j (relabel hij (L u)) = i := by
    rw [skip_relabel]
    rcases hu with hu | hu <;> simp [hu]
  rw [fiber_inc _ _ _ _ hb, fiber_relabel]
  simp only [Function.comp_apply, ← (skip_inj j).eq_iff, hz]
  by_cases hr : skipIdx j r = i
  · simp [mergeVec, hr, h]
    ring
  · simp [mergeVec, hr, Ne.symm hr, h]

private theorem inc_row (x : X n) (e : E n) (u : Fin n) :
    row (bump x e) u = row x u + if u = e.1 then 1 else 0 := by
  rcases e with ⟨v, w⟩
  by_cases hu : u = v
  · subst u
    simp [row, bump, Finset.sum_add_distrib]
  · simp [row, bump, hu]

private theorem inc_col (x : X n) (e : E n) (v : Fin n) :
    col (bump x e) v = col x v + if v = e.2 then 1 else 0 := by
  rcases e with ⟨u, w⟩
  by_cases hv : v = w
  · subst v
    simp [col, bump, Finset.sum_add_distrib]
  · simp [col, bump, hv]

private theorem conn_relabel {i j : Fin k} (hij : i < j) (L R : Fin n → Fin k) (e : E n)
    (how : (L e.1 = i ∧ R e.2 = j) ∨ (L e.1 = j ∧ R e.2 = i)) :
    conn (relabel hij ∘ L) (relabel hij ∘ R) = joined (conn L R) e := by
  have hc (u : Vertex n) :
      Sum.elim (relabel hij ∘ L) (relabel hij ∘ R) u = relabel hij (Sum.elim L R u) := by
    cases u <;> rfl
  funext u v
  simp only [joined, conn, hc, relabel_eq, Sum.elim_inl, Sum.elim_inr]
  rcases how with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [hl, hr]
  · rw [hl, hr, @or_comm (_ ∧ _) (_ ∧ _)]

/-- Accepting a crossing edge joins its two components and preserves the labeled invariants. -/
theorem merge_inv {S : BipState n n} {L R : Fin n → Fin S.k} {P : Finset (E n)} {x : X n}
    (H : Inv S L R P x) (e : E n) (he : e ∈ P) (i j : Fin S.k) (hij : i < j)
    (hw : 0 < wNat S i j) (how : (L e.1 = i ∧ R e.2 = j) ∨ (L e.1 = j ∧ R e.2 = i)) :
    ∃ L' R' : Fin n → Fin (mergeState S i j hij hw).k,
      Inv (mergeState S i j hij hw) L' R' (P.erase e) (bump x e) ∧
        conn L' R' = joined (conn L R) e := by
  have hl : L e.1 = i ∨ L e.1 = j := how.imp And.left And.left
  have hr : R e.2 = i ∨ R e.2 = j := how.symm.imp And.right And.right
  refine ⟨relabel hij ∘ L, relabel hij ∘ R, ?_, conn_relabel hij L R e how⟩
  refine ⟨merge_counts hij L S.a H.left, merge_counts hij R S.b H.right,
    merge_degree hij L S.a S.b _ _ _ H.rows hl (inc_row x e),
    merge_degree hij R S.a S.b _ _ _ H.cols hr (inc_col x e), ?_, ?_, ?_⟩
  · intro f hf
    refine Finset.mem_erase.mpr ⟨?_, H.unseen f fun h => hf (congrArg (relabel hij) h)⟩
    intro h
    subst f
    exact hf ((relabel_eq hij _ _).mpr (.inr how))
  · intro f hf
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hf
    simp [bump, hne, H.empty f hm]
  · intro f
    by_cases h : f = e
    · subst f
      simp [bump, H.empty e he]
    · simp [bump, h, H.binary]

end RankMST
