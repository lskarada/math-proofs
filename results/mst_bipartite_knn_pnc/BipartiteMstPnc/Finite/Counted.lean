module

public import BipartiteMstPnc.Finite.Defs
public import BipartiteMstPnc.Finite.Rate

/-!
# Indexed coalescence and contraction of multisets

The conversion retains multiplicities. Removing an occurrence corresponds to
precomposing by `succAbove`. Two marks therefore count every ordered pair of
different indices, even when the component values at those indices agree.
-/

@[expose] public section

namespace MstDisjoint

def asBag {k : ℕ} (v : Fin k → Comp) : Bag := Finset.univ.val.map v

variable {k : ℕ}

theorem asBag_mass (v : Fin k → Comp) : mass (asBag v) = ∑ i, v i := rfl

@[simp] theorem asBag_card (v : Fin k → Comp) : (asBag v).card = k := by
  simp [asBag]

theorem bagSum_asBag (v : Fin k → Comp) (f : Comp → ℝ) :
    bagSum (asBag v) f = ∑ i, f (v i) := by
  rw [asBag, bagSum_map]
  rfl

theorem mem_asBag (v : Fin k → Comp) (i : Fin k) : v i ∈ asBag v :=
  Multiset.mem_map_of_mem v (s := (Finset.univ : Finset (Fin k)).val) (Finset.mem_univ i)

theorem asBag_succAbove (v : Fin (k + 1) → Comp) (i : Fin (k + 1)) :
    asBag v = v i ::ₘ asBag (fun r => v (i.succAbove r)) := by
  unfold asBag
  rw [Fin.univ_succAbove k i, Finset.cons_val, Multiset.map_cons, Finset.map_val,
    Multiset.map_map]
  rfl

theorem asBag_erase (v : Fin (k + 1) → Comp) (i : Fin (k + 1)) :
    (asBag v).erase (v i) = asBag (fun r => v (i.succAbove r)) := by
  rw [asBag_succAbove v i, Multiset.erase_cons_head]

/-- The vector used by the recursive call in `E`. -/
def merged (v : Fin (k + 1) → Comp) (i j : Fin (k + 1)) (r : Fin k) : Comp :=
  if j.succAbove r = i then v i + v j else v (j.succAbove r)

theorem asBag_merged (v : Fin (k + 2) → Comp) {i j : Fin (k + 2)} (h : i ≠ j) :
    asBag (merged v i j) =
      (v i + v j) ::ₘ ((asBag v).erase (v i)).erase (v j) := by
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq h
  subst i
  rw [Multiset.erase_comm, asBag_erase v j,
    asBag_erase (fun q => v (j.succAbove q)) r, asBag_succAbove (merged v _ _) r]
  simp [merged]

theorem mass_asBag_merged (v : Fin (k + 2) → Comp) {i j : Fin (k + 2)} (h : i ≠ j) :
    mass (asBag (merged v i j)) = mass (asBag v) := by
  have hj : v j ∈ (asBag v).erase (v i) := by
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq h.symm
    rw [asBag_erase v i, ← hr]
    exact mem_asBag _ r
  have hp : v i ::ₘ v j ::ₘ ((asBag v).erase (v i)).erase (v j) = asBag v := by
    rw [Multiset.cons_erase hj, Multiset.cons_erase (mem_asBag v i)]
  have hm := congrArg mass hp
  rw [mass_cons, mass_cons, ← add_assoc] at hm
  rw [asBag_merged v h, mass_cons]
  exact hm

theorem zero_notMem_asBag_merged (v : Fin (k + 2) → Comp) {i j : Fin (k + 2)}
    (h : i ≠ j) (hv : (0, 0) ∉ asBag v) : (0, 0) ∉ asBag (merged v i j) := by
  rw [asBag_merged v h]
  intro hx
  apply hv
  rcases Multiset.mem_cons.mp hx with hs | hr
  · have hx₁ : (v i).1 + (v j).1 = 0 := congrArg Prod.fst hs.symm
    have hx₂ : (v i).2 + (v j).2 = 0 := congrArg Prod.snd hs.symm
    have hi : v i = (0, 0) :=
      Prod.ext (Nat.add_eq_zero_iff.mp hx₁).1 (Nat.add_eq_zero_iff.mp hx₂).1
    rw [← hi]
    exact mem_asBag v i
  · exact Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hr)

theorem mark_mark_asBag (v : Fin k → Comp) (g : Comp → Comp → Bag → ℝ) :
    mark (asBag v) (fun x t => mark t (g x)) =
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        g (v i) (v j) (((asBag v).erase (v i)).erase (v j)) := by
  rw [mark, bagSum_asBag]
  apply Finset.sum_congr rfl
  intro i hi
  have he : (asBag v).erase (v i) = (Finset.univ.erase i).val.map v :=
    (Multiset.map_erase_of_mem v Finset.univ.val (x := i) hi).symm
  rw [he, mark, bagSum_map]
  rfl

/-- The two triangles differ by exchanging the order of summation. -/
theorem sum_erase_eq_sum_pairs (g : Fin k → Fin k → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, g i j) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
        (g p.1 p.2 + g p.2 p.1) := by
  rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.filter_ne, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · subst j
    simp
  · simp [h, h.ne', not_lt.mpr h.le]

theorem jump_asBag (v : Fin (k + 2) → Comp) (f : Bag → ℝ) :
    jump (asBag v) f =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
        (↑((v p.1).1 * (v p.2).2 + (v p.1).2 * (v p.2).1 : ℕ) : ℝ) *
          f (asBag (merged v p.1 p.2)) := by
  rw [jump, mark_mark_asBag v (fun x y t => (edge x y : ℝ) * f ((x + y) ::ₘ t)),
    sum_erase_eq_sum_pairs]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hp
  have hij : i < j := (Finset.mem_filter.mp hp).2
  rw [asBag_merged v hij.ne, add_comm (v j) (v i), Multiset.erase_comm _ (v j) (v i),
    ← add_mul, ← Nat.cast_add]
  simp only [edge, Nat.mul_comm (v j).1 (v i).2]

theorem rate_asBag (v : Fin (k + 2) → Comp) :
    rate (asBag v) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
        (↑((v p.1).1 * (v p.2).2 + (v p.1).2 * (v p.2).1 : ℕ) : ℝ) := by
  simp only [rate, jump_asBag, mul_one]

/-- The bag recurrence determines the original indexed expectation. -/
theorem E_eq_of_bag (n : ℕ) (f : Bag → ℝ)
    (hterminal : ∀ s : Bag, mass s = (n, n) → (0, 0) ∉ s → s.card ≤ 1 → f s = 0)
    (hstep : ∀ s : Bag, mass s = (n, n) → (0, 0) ∉ s → 2 ≤ s.card →
      rate s * f s =
        bagSum s (fun x => 2 * (2 * (n : ℝ) - ((x.1 : ℝ) + x.2)) *
          (((x.1 : ℝ) + x.2) - 1)) + jump s f)
    (hrate : ∀ s : Bag, mass s = (n, n) → (0, 0) ∉ s → 2 ≤ s.card → rate s ≠ 0)
    (v : Fin k → Comp) (hm : mass (asBag v) = (n, n)) (hv : (0, 0) ∉ asBag v) :
    E n k v = f (asBag v) := by
  induction k with
  | zero =>
    rw [E, hterminal _ hm hv (by rw [asBag_card]; exact Nat.zero_le 1)]
  | succ k ih =>
    cases k with
    | zero =>
      rw [E, hterminal _ hm hv (by rw [asBag_card])]
    | succ k =>
      have hk : 2 ≤ (asBag v).card := by
        rw [asBag_card]
        exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
      have hd := hrate _ hm hv hk
      have hs := hstep _ hm hv hk
      have hf := (div_eq_iff hd).mpr (hs.symm.trans (mul_comm _ _))
      rw [E, ← hf, bagSum_asBag, rate_asBag, jump_asBag]
      refine congrArg₂ (· / ·) (congrArg₂ (· + ·) ?_ ?_) rfl
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
      · apply Finset.sum_congr rfl
        intro p hp
        have hij : p.1 ≠ p.2 := ((Finset.mem_filter.mp hp).2).ne
        exact congrArg₂ (· * ·) rfl (ih (merged v p.1 p.2)
          ((mass_asBag_merged v hij).trans hm) (zero_notMem_asBag_merged v hij hv))

theorem asBag_eq_sum_singleton (v : Fin k → Comp) :
    asBag v = ∑ i, ({v i} : Bag) := by
  have hs := Multiset.sum_map_singleton (asBag v)
  rw [asBag, Multiset.map_map] at hs
  exact hs.symm

theorem asBag_add (a b : ℕ) (v : Fin (a + b) → Comp) :
    asBag v =
      asBag (fun i : Fin a => v (Fin.castAdd b i)) +
      asBag (fun i : Fin b => v (Fin.natAdd a i)) := by
  simp only [asBag_eq_sum_singleton, Fin.sum_univ_add]

/-- The initial vector in `pDisj` consists of two monochrome blocks. -/
theorem asBag_init (n : ℕ) :
    asBag (fun i : Fin (n + n) => if i.val < n then (1, 0) else (0, 1)) =
      Multiset.replicate n (1, 0) + Multiset.replicate n (0, 1) := by
  let v : Fin (n + n) → Comp := fun i => if i.val < n then (1, 0) else (0, 1)
  have hl (i : Fin n) : v (Fin.castAdd n i) = (1, 0) := ite_eq_left i.isLt
  have hr (i : Fin n) : v (Fin.natAdd n i) = (0, 1) :=
    ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right n i.val))
  rw [asBag_add n n v]
  simp only [hl, hr]
  simp [asBag]

theorem mass_replicate_pair (a b : ℕ) :
    mass (Multiset.replicate a (1, 0) + Multiset.replicate b (0, 1)) = (a, b) := by
  rw [mass_add, mass, mass, Multiset.sum_replicate, Multiset.sum_replicate]
  change (a • (1 : ℕ) + b • (0 : ℕ), a • (0 : ℕ) + b • (1 : ℕ)) = (a, b)
  simp

theorem zero_notMem_replicate_pair (a b : ℕ) :
    (0, 0) ∉ (Multiset.replicate a (1, 0) + Multiset.replicate b (0, 1) : Bag) := by
  simp [Multiset.mem_replicate]

end MstDisjoint
