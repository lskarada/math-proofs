module

public import BipartiteMstPnc.RectModel

@[expose] public section
noncomputable section
open BipartiteMST MeasureTheory
open scoped Classical
namespace Rect
variable {A B : Type} [Fintype A] [Fintype B]

theorem parts_image (S : Graph A B) : rectParts S = Finset.univ.image (comp S) := by
  unfold rectParts
  refine Finset.image_congr fun x _ => ?_
  ext y
  simp [comp,linked]

theorem comp_mem (H : Graph A B) (x : A ⊕ B) : comp H x ∈ rectParts H := by
  rw [parts_image]
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

theorem mem_comp (H : Graph A B) (x y : A ⊕ B) : y ∈ comp H x ↔ linked H x y := by
  simp [comp]

theorem comp_eq_iff (H : Graph A B) (x y : A ⊕ B) :
    comp H x = comp H y ↔ linked H x y := by
  constructor
  · intro h
    rw [← mem_comp, h, mem_comp]
    exact fun _ _ => Iff.rfl
  · intro h
    ext z
    rw [mem_comp, mem_comp]
    exact ⟨fun g c a => (h c a).symm.trans (g c a),
      fun g c a => (h c a).trans (g c a)⟩

theorem mem_part_iff {H : Graph A B} {C : Part A B} (hc : C ∈ rectParts H) (x : A ⊕ B) :
    x ∈ C ↔ comp H x = C := by
  rw [parts_image] at hc
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hc
  rw [mem_comp, eq_comm, comp_eq_iff]

theorem sum_left (H : Graph A B) (f : Part A B → ℝ) :
    (∑ i, f (comp H (.inl i))) = ∑ C ∈ rectParts H, ((left C).card : ℝ) * f C := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := rectParts H)
    (g := fun i => comp H (.inl i)) (fun _ _ => comp_mem H _) f]
  refine Finset.sum_congr rfl fun C hc => ?_
  have heq : Finset.univ.filter (fun i => comp H (.inl i) = C) = left C := by
    ext i
    simp [left, mem_part_iff hc]
  rw [heq, Finset.sum_const, nsmul_eq_mul]

theorem sum_right (H : Graph A B) (f : Part A B → ℝ) :
    (∑ i, f (comp H (.inr i))) = ∑ C ∈ rectParts H, ((right C).card : ℝ) * f C := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := rectParts H)
    (g := fun i => comp H (.inr i)) (fun _ _ => comp_mem H _) f]
  refine Finset.sum_congr rfl fun C hc => ?_
  have heq : Finset.univ.filter (fun i => comp H (.inr i) = C) = right C := by
    ext i
    simp [right, mem_part_iff hc]
  rw [heq, Finset.sum_const, nsmul_eq_mul]


omit [Fintype A] [Fintype B] in
theorem deg_insert {F : Forest A B} {e : A × B} (he : e ∉ F) (z : A ⊕ B) :
    deg (insert e F) z = deg F z + if Sum.inl e.1 = z ∨ Sum.inr e.2 = z then 1 else 0 := by
  unfold deg
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (fun h => he (Finset.mem_filter.mp h).1)]
    simp
  · simp

end Rect
