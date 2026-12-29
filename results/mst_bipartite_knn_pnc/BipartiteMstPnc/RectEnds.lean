module

public import BipartiteMstPnc.RectDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open BipartiteMST MeasureTheory
open scoped Classical
namespace Rect
variable {A B : Type} [Fintype A] [Fintype B]

theorem zero_comp (x : A ⊕ B) : comp (fun _ => false) x = {x} := by
  ext y
  rw [mem_comp, Finset.mem_singleton]
  exact ⟨fun h => (h (fun z => z = x) (by simp)).mp rfl, by rintro rfl _ _; rfl⟩

theorem K_empty : K (fun _ : A × B => false) =
    (Fintype.card A : ℝ) + Fintype.card B - 1 := by
  rw [K, parts_image, Finset.card_image_of_injective _ (by
    intro x y heq
    simpa only [zero_comp, Finset.singleton_inj] using heq)]
  simp

theorem single_count (x : A ⊕ B) : a {x} + b {x} = 1 := by
  have one {ι : Type} [Fintype ι] (i : ι) :
      (Finset.univ.filter fun j => j = i) = {i} := by ext; simp
  cases x <;> simp [a,b,left,right,one]

theorem empty_inv : Inv (fun _ : A × B => false) ∅ := by
  refine ⟨by simp, ?_, ?_⟩
  all_goals
    intro C hc
    rw [parts_image] at hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    rw [zero_comp, single_count]
    simp [deg]

omit [Fintype B] in
theorem total_deg (F : Forest A B) :
    (∑ i, deg F (.inl i)) = (F.card : ℝ) := by
  have h := Finset.sum_fiberwise_of_maps_to (s := F) (t := Finset.univ) (g := Prod.fst)
    (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℝ))
  simpa [deg] using h

theorem size_inv {S : Graph A B} {F : Forest A B} (h : Inv S F) :
    (F.card : ℝ) = (Fintype.card A : ℝ) + Fintype.card B - 1 - K S := by
  rw [← total_deg, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := rectParts S) (g := fun i => comp S (.inl i)) (fun _ _ => comp_mem S _)]
  calc
    _ = ∑ C ∈ rectParts S, (a C + b C - 1) := by
      refine Finset.sum_congr rfl fun C hc => ?_
      have heq : Finset.univ.filter (fun i : A => comp S (.inl i) = C) = left C := by
        ext i
        simp [left, mem_part_iff hc]
      rw [heq,h.rows C hc]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_a, sum_b,
        Finset.sum_const, nsmul_eq_mul, K]
      ring

variable [Nonempty A] [Nonempty B]

theorem full_parts : rectParts (fun _ : A × B => true) = {Finset.univ} := by
  let i := Classical.arbitrary A
  let j := Classical.arbitrary B
  have hh (x : A ⊕ B) : comp (fun _ => true) x = Finset.univ := by
    ext y
    rw [mem_comp, iff_true_intro (Finset.mem_univ _), iff_true]
    intro c hc
    have aux (z) : c z ↔ c (.inr j) := by
      cases z with
      | inl u => exact hc u j rfl
      | inr v => exact (hc i v rfl).symm.trans (hc i j rfl)
    exact (aux x).trans (aux y).symm
  rw [parts_image]
  ext C
  simp [hh, eq_comm]

theorem K_full : K (fun _ : A × B => true) = 0 := by simp [K,full_parts]

theorem W_full : W (fun _ : A × B => true) = 0 := by
  simp [W,full_parts,a,b,left,right,mul_comm]

theorem Z_full : Z (fun _ : A × B => true) = 0 := by
  simp [Z_eq,full_parts,a,b,left,right]

theorem reward_full : reward (fun _ : A × B => true) = 0 := by
  simp [reward,Z_full,K_full,W_full]

end Rect
