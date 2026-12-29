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

private theorem neighbor (x : X n) (e : E n) (h : x e = 0) :
    (∑ f, if adj e f then x f else 0) = row x e.1 + col x e.2 := by
  have hx (f : E n) :
      (if adj e f then x f else 0) =
        (if e.1 = f.1 then x f else 0) + (if e.2 = f.2 then x f else 0) := by
    by_cases hf : e = f
    · subst f
      simp [h, adj]
    by_cases h₁ : e.1 = f.1
    · have h₂ : e.2 ≠ f.2 := fun eq => hf (Prod.ext h₁ eq)
      simp [adj, hf, h₁, h₂]
    simp [adj, hf, h₁]
  simp_rw [hx]
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm (f := fun (u v : Fin n) => if e.1 = u then x (u,v) else 0)]
  simp [row, col]

private theorem bump_term (x : X n) (e a b : E n) :
    (if adj a b then bump x e a * bump x e b else 0) =
      (if adj a b then x a * x b else 0) +
      (if a = e then if adj e b then x b else 0 else 0) +
      (if b = e then if adj e a then x a else 0 else 0) := by
  have hd (i j : E n) : adj i j ↔ adj j i := by simp [adj, eq_comm]
  by_cases ha : a = e
  · subst a
    by_cases hb : b = e
    · subst b
      simp [adj]
    simp [bump, hb, add_mul]
    split <;> ring
  by_cases hb : b = e
  · subst b
    simp [bump, ha, hd a e, mul_add]
    split <;> ring
  simp [bump, ha, hb]

theorem phi_bump (x : X n) (e : E n) (h : x e = 0) :
    phi (bump x e) = phi x + delta x e := by
  unfold phi delta
  simp_rw [bump_term, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b : E n =>
    if a = e then if adj e b then x b else 0 else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, neighbor x e h]
  ring

theorem distinct_eq (x : X n) (hb : ∀ e, x e * x e = x e) :
    distinct x = total x * (total x - 1) := by
  have sub (e f : E n) :
      (if e ≠ f then x e * x f else 0) = x e * x f - if f = e then x e else 0 := by
    by_cases hf : f = e
    · subst f
      simp [hb]
    simp [hf, Ne.symm hf]
  unfold distinct total
  simp_rw [sub, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum, ← Finset.sum_mul]
  ring


variable {S : BipState n n} {L R : Fin n → Fin S.k} {P : Finset (E n)} {x : X n}

private theorem half_drift {k : ℕ} (l r : Fin n → Fin k) (v : Fin n → ℝ) :
    (∑ u, ∑ w, if l u = r w then (0 : ℝ) else v u) =
    ∑ i, ((n : ℝ) - fiber r i (fun _ => 1)) * fiber l i v := by
  have inner (u : Fin n) : (∑ w, if l u = r w then (0 : ℝ) else v u) =
      ((n : ℝ) - fiber r (l u) (fun _ => 1)) * v u := by
    have split (w : Fin n) : (if l u = r w then (0 : ℝ) else v u) =
        (1 - (if r w = l u then 1 else 0)) * v u := by
      by_cases he : l u = r w <;> simp [he, eq_comm]
    simp_rw [split, ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp [fiber]
  simp_rw [inner]
  simp only [fiber, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm (f := fun (i : Fin k) (u : Fin n) =>
    if l u = i then ((n : ℝ) - ∑ w, if r w = i then (1 : ℝ) else 0) * v u else 0)]
  simp

theorem delta_sum (H : Inv S L R P x) (hz : 0 < Z S) :
    (∑ e : E n, if L e.1 = R e.2 then (0 : ℝ) else delta x e) =
      Z S * expectedDeltaPhi S := by
  have split (e : E n) :
      (if L e.1 = R e.2 then (0 : ℝ) else delta x e) =
      2 * ((if L e.1 = R e.2 then 0 else row x e.1) +
      (if R e.2 = L e.1 then 0 else col x e.2)) := by
    by_cases h : L e.1 = R e.2 <;> simp [delta, h, eq_comm]
  simp_rw [split, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm (f := fun (u v : Fin n) => if R v = L u then (0 : ℝ) else col x v)]
  rw [half_drift L R (row x), half_drift R L (col x)]
  simp_rw [H.left, H.right, H.rows, H.cols]
  unfold expectedDeltaPhi expectedDeltaPhiL expectedDeltaPhiR
  field_simp

end RankMST
