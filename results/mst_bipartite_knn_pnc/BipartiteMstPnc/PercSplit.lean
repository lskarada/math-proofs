module

public import BipartiteMstPnc.PercExchange
public import BipartiteMstPnc.PercContact
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace CorePerc
variable {m : ℕ}

def splitEquiv (m : ℕ) : (Small m × Bits m × Bits m × Bool) ≃ Full m where
  toFun t := joinGraph t.1 t.2.1 t.2.2.1 t.2.2.2
  invFun w := (fun e => w (some e.1, some e.2), fun j => w (none, some j),
    fun i => w (some i, none), w (none, none))
  left_inv _ := rfl
  right_inv w := by
    funext e
    rcases e with ⟨_ | i, _ | j⟩ <;> rfl

theorem mass_join (H : Small m) (u v : Bits m) (b : Bool) (p : ℝ) :
    edgeMass p (joinGraph H u v b) =
      edgeMass p H * (edgeMass p u * edgeMass p v) * (if b then p else 1-p) := by
  simp only [edgeMass, Fintype.prod_prod_type, Fintype.prod_option, joinGraph,
    Finset.prod_mul_distrib]
  ac_rfl

theorem split_expct (p : ℝ) (g : Full m → ℝ) :
    expct p g = ∑ H : Small m, ∑ u : Bits m, ∑ v : Bits m, ∑ b : Bool,
      edgeMass p H * (edgeMass p u * edgeMass p v) *
        (if b then p else 1-p) * g (joinGraph H u v b) := by
  unfold expct
  rw [← Equiv.sum_comp (splitEquiv m) (fun w => edgeMass p w * g w)]
  have h (H : Small m) u v b : splitEquiv m (H,u,v,b) = joinGraph H u v b := rfl
  simp only [Fintype.sum_prod_type, h, mass_join]

theorem gap_split (hm : 1 ≤ m) (p : ℝ) (x : Fin m) :
    expct p (gap x) = (1-p) / (2 * (m : ℝ)) * ∑ H : Small m, edgeMass p H *
      ∑ u : Bits m, ∑ v : Bits m, edgeMass p u * edgeMass p v * score H u v := by
  have eq : (2 * (m : ℝ)) * expct p (gap x) = (1-p) * ∑ H : Small m, edgeMass p H *
      ∑ u : Bits m, ∑ v : Bits m, edgeMass p u * edgeMass p v * score H u v := by
    rw [← mark_average, split_expct]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => ?_
    simp [markScore_join]
    ring
  have nz : 2 * (m : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Nat.ne_of_gt hm)
  rw [div_mul_eq_mul_div, eq_div_iff nz, mul_comm]
  exact eq

end CorePerc
