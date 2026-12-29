module

public import BipartiteMstPnc.PercModel

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace CorePerc
variable {m : ℕ}

theorem block_mem (H : Small m) (x : Vert m) : block H x ∈ coreParts H :=
  Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

theorem mem_block (H : Small m) (x y : Vert m) : y ∈ block H x ↔ linked H x y := by
  simp [block]

theorem block_eq_iff (H : Small m) (x y : Vert m) :
    block H x = block H y ↔ linked H x y := by
  constructor
  · intro h
    rw [← mem_block, h, mem_block]
    exact fun _ _ => Iff.rfl
  · intro h
    ext z
    rw [mem_block, mem_block]
    exact ⟨fun g c a => (h c a).symm.trans (g c a),
      fun g c a => (h c a).trans (g c a)⟩

theorem mem_part_iff {H : Small m} {C : Part m} (hc : C ∈ coreParts H) (x : Vert m) :
    x ∈ C ↔ block H x = C := by
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hc
  change x ∈ block H y ↔ block H x = block H y
  rw [mem_block, eq_comm, block_eq_iff]

theorem sum_left (H : Small m) (f : Part m → ℝ) :
    (∑ i, f (block H (.inl i))) = ∑ C ∈ coreParts H, ((left C).card : ℝ) * f C := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := coreParts H)
    (g := fun i => block H (.inl i)) (fun _ _ => block_mem H _) f]
  refine Finset.sum_congr rfl fun C hc => ?_
  have heq : Finset.univ.filter (fun i => block H (.inl i) = C) = left C := by
    ext i
    simp [left, mem_part_iff hc]
  rw [heq, Finset.sum_const, nsmul_eq_mul]

theorem sum_right (H : Small m) (f : Part m → ℝ) :
    (∑ i, f (block H (.inr i))) = ∑ C ∈ coreParts H, ((right C).card : ℝ) * f C := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := coreParts H)
    (g := fun i => block H (.inr i)) (fun _ _ => block_mem H _) f]
  refine Finset.sum_congr rfl fun C hc => ?_
  have heq : Finset.univ.filter (fun i => block H (.inr i) = C) = right C := by
    ext i
    simp [right, mem_part_iff hc]
  rw [heq, Finset.sum_const, nsmul_eq_mul]

end CorePerc
