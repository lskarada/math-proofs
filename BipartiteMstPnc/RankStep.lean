module

public import BipartiteMstPnc.RankBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace RankMST
variable {n : ℕ}

variable {S : BipState n n} {L R : Fin n → Fin S.k} {P : Finset (E n)} {x : X n}

/-- Each crossing has one unordered component pair. -/
def between {k : ℕ} (a b i j : Fin k) : Prop :=
  (a = i ∧ b = j) ∨ (a = j ∧ b = i)

def byPair (S : BipState n n) (V : BipState n n → ℝ) (p : ↥(pairs S.k)) : ℝ :=
  if hw : 0 < wNat S p.1.1 p.1.2 then
    V (mergeState S p.1.1 p.1.2 (by simpa [pairs] using p.2) hw)
  else 0

def cont (S : BipState n n) (V : BipState n n → ℝ) (a b : Fin S.k) : ℝ :=
  ∑ p ∈ (pairs S.k).attach, if between a b p.1.1 p.1.2 then byPair S V p else 0

theorem cont_same (S : BipState n n) (V : BipState n n → ℝ) (a : Fin S.k) :
    cont S V a a = 0 := by
  refine Finset.sum_eq_zero fun p _ => ite_eq_right ?_
  have hp : p.1.1 < p.1.2 := by simpa [pairs] using p.2
  rintro (⟨r,s⟩|⟨r,s⟩) <;> exact hp.ne (by rw [← r, ← s])

theorem cont_at (S : BipState n n) (V : BipState n n → ℝ) (a b i j : Fin S.k)
    (hij : i < j) (hw : 0 < wNat S i j) (h : between a b i j) :
    cont S V a b = V (mergeState S i j hij hw) := by
  let p : ↥(pairs S.k) := ⟨(i,j), by simp [pairs, hij]⟩
  unfold cont
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_attach _ _)]
  · rw [ite_eq_left h]
    exact dite_eq_left hw
  intro q _ hq
  refine ite_eq_right fun h' => hq ?_
  have ht : q.1.1 < q.1.2 := by simpa [pairs] using q.2
  apply Subtype.ext
  change q.1 = (i,j)
  rcases h with ⟨u,v⟩|⟨u,v⟩ <;> rcases h' with ⟨c,d⟩|⟨c,d⟩ <;>
    apply Prod.ext <;> dsimp <;> omega

private theorem fiber_pos {k : ℕ} (l : Fin n → Fin k) (u : Fin n) :
    0 < fiber l (l u) (fun _ => 1) := by
  refine Finset.sum_pos' (fun v _ => ?_) ⟨u, Finset.mem_univ _, by simp⟩
  split <;> norm_num

theorem crossing_pair (H : Inv S L R P x) (e : E n) (he : L e.1 ≠ R e.2) :
    ∃ i j : Fin S.k, i < j ∧ 0 < wNat S i j ∧ between (L e.1) (R e.2) i j := by
  have ha := fiber_pos L e.1
  have hb := fiber_pos R e.2
  rw [H.left] at ha
  rw [H.right] at hb
  have h : 0 < S.a (L e.1) := by exact_mod_cast ha
  have g : 0 < S.b (R e.2) := by exact_mod_cast hb
  rcases lt_or_gt_of_ne he with hl|hr
  · exact ⟨_, _, hl, Nat.add_pos_left (Nat.mul_pos h g) _, Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨_, _, hr, Nat.add_pos_right _ (Nat.mul_pos g h), Or.inr ⟨rfl,rfl⟩⟩


private theorem rectangle (H : Inv S L R P x) (i j : Fin S.k) :
    (∑ e : E n, if L e.1 = i ∧ R e.2 = j then (1 : ℝ) else 0) =
      (S.a i : ℝ) * S.b j := by
  rw [← H.left, ← H.right, Fintype.sum_prod_type]
  unfold fiber
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp
  by_cases hu : L u = i <;> by_cases hv : R v = j <;> simp [hu, hv]

theorem between_sum (H : Inv S L R P x) (i j : Fin S.k) (hij : i < j) (b : ℝ) :
    (∑ e : E n, if between (L e.1) (R e.2) i j then b else 0) = w S i j * b := by
  have h (e : E n) :
      (if between (L e.1) (R e.2) i j then b else 0) =
      ((if L e.1 = i ∧ R e.2 = j then (1 : ℝ) else 0) +
      (if L e.1 = j ∧ R e.2 = i then 1 else 0)) * b := by
    by_cases h₁ : L e.1 = i ∧ R e.2 = j
    · simp [between, h₁, hij.ne]
    by_cases h₂ : L e.1 = j ∧ R e.2 = i <;> simp [between, h₁, h₂, hij.ne]
  simp_rw [h, ← Finset.sum_mul, Finset.sum_add_distrib, rectangle H]
  simp [w, wNat, mul_comm]

theorem cont_sum (H : Inv S L R P x) (V : BipState n n → ℝ) (hz : 0 < Z S) :
    (∑ e : E n, cont S V (L e.1) (R e.2)) = Z S * stepExpect V S := by
  unfold cont stepExpect
  rw [Finset.sum_comm, ← mul_assoc, mul_one_div_cancel hz.ne', one_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [between_sum H _ _ (by simpa [pairs] using p.2)]
  unfold byPair
  split <;> simp

theorem crossing_count (H : Inv S L R P x) :
    (∑ e : E n, if L e.1 = R e.2 then (0 : ℝ) else 1) = Z S := by
  let V : BipState n n → ℝ := fun _ => 1
  have hc (e : E n) :
      (if L e.1 = R e.2 then (0 : ℝ) else 1) = cont S V (L e.1) (R e.2) := by
    split
    next he => rw [he, cont_same]
    next he =>
      obtain ⟨i,j,hij,hw,hp⟩ := crossing_pair H e he
      rw [cont_at _ _ _ _ i j hij hw hp]
  simp_rw [hc]
  unfold cont Z
  rw [Finset.sum_comm, ← Finset.sum_attach (pairs S.k) (fun p => w S p.1 p.2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [between_sum H _ _ (by simpa [pairs] using p.2)]
  unfold byPair V
  split
  · exact mul_one _
  next h =>
    have hw : wNat S p.1.1 p.1.2 = 0 := by omega
    simp [w, hw]

end RankMST
