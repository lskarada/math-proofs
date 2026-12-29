module

public import BipartiteMstPnc.RectBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open BipartiteMST MeasureTheory
open scoped Classical
namespace Rect
variable {A B : Type} [Fintype A] [Fintype B]

variable {m n : ℕ}
local notation "Lhs" => Option (Fin m)
local notation "Rhs" => Option (Fin n)

theorem flow_eq :
    flow (E := Lhs × Rhs) = fun (f : (Lhs × Rhs → Bool) → ℝ) (t : ℝ) =>
      ∑ w, (∏ e, if w e then 1 - Real.exp (-t) else Real.exp (-t)) * f w := by
  funext f t
  unfold flow
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem W_eq :
    W (A := Lhs) (B := Rhs) = fun w : Lhs × Rhs → Bool => ∑ C ∈ rectParts w,
      (((n : ℝ)+1) * (Finset.univ.filter fun i : Lhs => Sum.inl i ∈ C).card -
       ((m : ℝ)+1) * (Finset.univ.filter fun j : Rhs => Sum.inr j ∈ C).card) ^ 2 := by
  funext w
  unfold W a b left right
  simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  refine Finset.sum_congr rfl fun C _ => ?_
  congr 5 <;> ext <;> simp

theorem deg_eq : deg (A := Lhs) (B := Rhs) =
    fun (T : Finset (Lhs × Rhs)) (v : Lhs ⊕ Rhs) =>
      ((T.filter fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v).card : ℝ) := by
  funext T v
  unfold deg
  congr 3

end Rect
