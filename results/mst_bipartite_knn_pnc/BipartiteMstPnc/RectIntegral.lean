module

public import BipartiteMstPnc.RectDraw
public import BipartiteMstPnc.RectLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open BipartiteMST MeasureTheory
open scoped Classical
namespace Rect
variable {A B : Type} [Fintype A] [Fintype B]

variable [Nonempty A] [Nonempty B]

theorem value_Z :
    value (Z (A := A) (B := B)) = (Fintype.card A : ℝ) + Fintype.card B - 1 := by
  refine Eq.trans (value_by_generator Z K K_full ?_) K_empty
  intro S
  simp_rw [K_step]
  exact Finset.sum_subset (Finset.subset_univ _) fun e _ he =>
    ite_eq_right fun hc => he (cross_in_pool hc)

omit [Nonempty A] [Nonempty B] in
private theorem linear_flow (S : Graph A B → ℝ) (c : ℝ) (t : ℝ) :
    flow (fun w => c * S w) t = c * flow S t := by
  unfold flow
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Nonempty A] [Nonempty B] in
private theorem diff_flow (f g : Graph A B → ℝ) (t : ℝ) :
    flow (fun w => f w - g w) t = flow f t - flow g t := by
  simp [flow,mul_sub,Finset.sum_sub_distrib]

theorem value_reward :
    let r : ℝ := Fintype.card A
    let s : ℝ := Fintype.card B
    value (reward (A := A) (B := B)) =
      2 * (r+s)^2 * (r+s-1) - 2*r*s*(r+s)*value (K (A := A) (B := B)) -
        2*value (W (A := A) (B := B)) := by
  let r : ℝ := Fintype.card A
  let s : ℝ := Fintype.card B
  have hz := flow_integrable (Z (A := A) (B := B)) Z_full
  have hk := flow_integrable (K (A := A) (B := B)) K_full
  have hw := flow_integrable (W (A := A) (B := B)) W_full
  have eq : flow (reward (A := A) (B := B)) = fun t =>
      2 * (r+s)^2 * flow (Z (A := A) (B := B)) t -
      2*r*s*(r+s) * flow (K (A := A) (B := B)) t -
      2 * flow (W (A := A) (B := B)) t := by
    funext t
    unfold reward
    rw [diff_flow, diff_flow, linear_flow, linear_flow, linear_flow]
  dsimp only
  have hzk : IntegrableOn (fun t => 2 * (r+s)^2 * flow (Z (A := A) (B := B)) t -
      2*r*s*(r+s) * flow (K (A := A) (B := B)) t) (Set.Ioi 0) :=
    (hz.const_mul _).sub (hk.const_mul _)
  rw [value, eq, integral_sub hzk (hw.const_mul _),
    integral_sub (hz.const_mul _) (hk.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, ← value, value_Z]

  rfl

theorem moments (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    let law := Measure.pi (fun _ : A × B => μ)
    let r : ℝ := Fintype.card A
    let s : ℝ := Fintype.card B
    (∀ᵐ w ∂law, ∃! T, isMinimumTree w T) ∧
    IntegrableOn (flow (K (A := A) (B := B))) (Set.Ioi 0) ∧
    IntegrableOn (flow (W (A := A) (B := B))) (Set.Ioi 0) ∧
    (∑ T, law.real {w | isMinimumTree w T} * phi T) =
      2 * (r+s)^2 * (r+s-1) - 2*r*s*(r+s)*value (K (A := A) (B := B)) -
        2*value (W (A := A) (B := B)) ∧
    ((∀ t : ℝ, 0 ≤ t → μ.real (Set.Iic t) = 1 - Real.exp (-t)) →
      (∫⁻ w, ∑ T, if isMinimumTree w T then ∑ e ∈ T, ENNReal.ofReal (w e)
        else 0 ∂law) = ENNReal.ofReal (value (K (A := A) (B := B)))) := by
  obtain ⟨hp,hr⟩ := iid_moment (A := A) (B := B) μ
  exact ⟨hp.mono fun _ hw => hw.1, flow_integrable K K_full, flow_integrable W W_full,
    hr.trans value_reward, fun hc => mean_length μ hc (flow_integrable K K_full) hp⟩

end Rect
