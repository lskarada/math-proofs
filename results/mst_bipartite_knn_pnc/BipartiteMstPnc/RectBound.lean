module

public import BipartiteMstPnc.RectIntegral
public import BipartiteMstPnc.RectBalance
public import BipartiteMstPnc.RectSharp
public import BipartiteMstPnc.PercLower
public import BipartiteMstPnc.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open BipartiteMST MeasureTheory
open scoped Classical
namespace Rect
variable {A B : Type} [Fintype A] [Fintype B]

open Real
variable {m : ℕ}

private def base (m : ℕ) (t : ℝ) :=
  (1 - exp (-t)) * exp (-(2 * ((m : ℝ) + 1) - 2) * t)

private theorem base_int (m : ℕ) (hm : 1 ≤ m) : IntegrableOn (base m) (Set.Ioi 0) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let c := 2 * ((m : ℝ) + 1) - 2
  have hc : 0 < c := by dsimp [c]; linarith
  have eq : base m = fun t : ℝ => exp (-c * t) - exp (-(c+1)*t) := by
    funext t
    change (1-exp (-t)) * exp (-c * t) = _
    rw [sub_mul,one_mul,← exp_add]
    congr 2
    ring
  rw [eq]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).sub
    (integrableOn_exp_mul_Ioi (by linarith) 0)

private theorem base_eq (m : ℕ) (t : ℝ) :
    base m t = (1-exp (-t)) * (1-(1-exp (-t)))^(2*m) := by
  rw [base,sub_sub_cancel,← exp_nat_mul]
  congr 2
  push_cast
  ring

private theorem gap_bound (hm : 1 ≤ m) (x : Fin m) (t : ℝ) (ht : 0 < t) :
    base m t ≤ CorePerc.expct (1-exp (-t)) (CorePerc.gap x) ∧
    (m = 1 → base m t = CorePerc.expct (1-exp (-t)) (CorePerc.gap x)) := by
  have hp : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hp' : 1 - exp (-t) < 1 := sub_lt_self _ (exp_pos _)
  rw [base_eq]
  refine ⟨(CorePerc.lower m hm _ hp hp').trans_eq (CorePerc.value hm _ x).symm, ?_⟩
  rintro rfl
  exact (gap_one x _ hp.le hp'.le).symm

private def upper (m : ℕ) (t : ℝ) :=
  let n := (m : ℝ) + 1
  n^2 * ((2/n) * flow (Z (A := Option (Fin m)) (B := Option (Fin m))) t -
    2*n*m * base m t)

private theorem upper_int (m : ℕ) (hm : 1 ≤ m) : IntegrableOn (upper m) (Set.Ioi 0) :=
  ((flow_integrable (Z (A := Option (Fin m)) (B := Option (Fin m))) Z_full).const_mul _
    |>.sub ((base_int m hm).const_mul _)).const_mul _


private theorem upper_eq (m : ℕ) (hm : 1 ≤ m) :
    let n := (m : ℝ) + 1
    (∫ t in Set.Ioi (0 : ℝ), upper m t) / n^2 = 4 - 2/n - n/(2*n-1) := by
  let n := (m : ℝ) + 1
  have hn : n ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one).ne'
  have hz := flow_integrable (Z (A := Option (Fin m)) (B := Option (Fin m))) Z_full
  have hi := (BipartiteMSTProof.theorem3_integral_and_bound (m+1) (by omega)).2
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hi
  dsimp only [upper]
  rw [integral_const_mul, integral_sub (hz.const_mul _) ((base_int m hm).const_mul _),
    integral_const_mul, integral_const_mul, ← value, value_Z, Fintype.card_option, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)]
  refine Eq.trans ?_ hi
  congr 1
  change 2/n * (n+n-1) = 4-2/n
  field_simp
  ring

theorem balanced_bound (m : ℕ) (hm : 1 ≤ m) :
    let n := (m : ℝ) + 1
    let I := value (W (A := Option (Fin m)) (B := Option (Fin m)))
    I/n^2 ≤ 4 - 2/n - n/(2*n-1) ∧ (m=1 → I/n^2 = 7/3) := by
  let n := (m : ℝ) + 1
  let x : Fin m := ⟨0,hm⟩
  have hw := flow_integrable (W (A := Option (Fin m)) (B := Option (Fin m))) W_full
  have hpos : 0 ≤ 2*n*m := mul_nonneg
    (mul_nonneg zero_le_two (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (Nat.cast_nonneg _)
  refine ⟨le_trans ?_ (upper_eq m hm).le, fun hone => ?_⟩
  · refine div_le_div_of_nonneg_right (setIntegral_mono_on hw (upper_int m hm)
      measurableSet_Ioi ?_) (sq_nonneg _)
    intro t ht
    rw [balanced_flow x]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (gap_bound hm x t ht).1 hpos) _) (sq_nonneg _)
  · have eq : value (W (A := Option (Fin m)) (B := Option (Fin m))) =
        ∫ t in Set.Ioi (0 : ℝ), upper m t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      rw [balanced_flow x, ← (gap_bound hm x t ht).2 hone]
      rfl
    rw [eq, upper_eq m hm, hone]
    norm_num

end Rect
