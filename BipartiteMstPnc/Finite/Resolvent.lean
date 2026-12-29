module

public import BipartiteMstPnc.Finite.Rate

/-!
# The potential over all splits

After a contraction, the merged occurrence lies in exactly one side of a
split. The cut only depends on the two masses, so a contraction on either
side preserves the offset. These facts transfer the scalar recurrence for
`U` to a recurrence with any prescribed component reward.
-/

@[expose] public section

namespace MstDisjoint

/-- Singleton selections count each occurrence of the original bag once. -/
theorem splitSum_card_one (s : Bag) (g : Comp → ℝ) :
    splitSum s (fun t _ => if t.card = 1 then g (mass t) else 0) = bagSum s g := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [splitSum_cons, ih, bagSum_cons, add_comm (g x)]
    apply congrArg (bagSum s g + ·)
    rw [splitSum_swap]
    refine Eq.trans ?_ (splitSum_full s (fun _ => g x))
    apply splitSum_congr
    intro t u _
    by_cases hu : u = 0
    · simp [hu]
    · have hne : (x ::ₘ u).card ≠ 1 := by
        rw [Multiset.card_cons]
        intro h
        exact hu (Multiset.card_eq_zero.mp (Nat.succ.inj h))
      rw [ite_eq_right hne, ite_eq_right hu]

/-- A contraction in a split must be internal to one of its two parts. -/
theorem jump_splitSum (s : Bag) (f : Bag → Bag → ℝ) :
    jump s (fun v => splitSum v f) = splitSum s (fun t u =>
      jump t (fun v => f v u) + jump u (fun v => f t v)) :=
  splitSum_contract s (· + ·) (fun x y => (edge x y : ℝ)) f

/-- The scalar resolvent of each selection, weighted by its total mass reward. -/
noncomputable def potential (g : Comp → ℝ) (h : ℕ) (s : Bag) : ℝ :=
  splitSum s (fun t u => g (mass t) * U t (h + cut t u))

/-- Only splits of nonzero reward need a positive shifted offset. -/
theorem potential_eq (g : Comp → ℝ) (h : ℕ) (s : Bag)
    (ok : ∀ t u : Bag, t + u = s → g (mass t) ≠ 0 → 0 < h + cut t u) :
    ((h : ℝ) + rate s) * potential g h s - jump s (potential g h) = bagSum s g := by
  let f : Bag → Bag → ℝ := fun t u => g (mass t) * U t (h + cut t u)
  change ((h : ℝ) + rate s) * splitSum s f - jump s (fun v => splitSum v f) = _
  rw [jump_splitSum, ← splitSum_mul_left, ← splitSum_sub, ← splitSum_card_one]
  apply splitSum_congr
  intro t u htu
  have hi : jump t (fun v => f v u) =
      g (mass t) * jump t (fun v => U v (h + cut t u)) := by
    rw [← jump_mul_left]
    apply jump_congr_mass_card
    intro v hv _
    simp only [f, cut, hv]
  have ho : jump u (fun v => f t v) = rate u * f t u := by
    rw [← jump_const]
    apply jump_congr_mass_card
    intro v hv _
    simp only [f, cut, hv]
  rw [hi, ho]
  by_cases hg : g (mass t) = 0
  · simp [f, hg]
  have hc : (h : ℝ) + rate s = (↑(h + cut t u) + rate t) + rate u := by
    rw [← htu, rate_add, Nat.cast_add, add_comm (rate t + rate u), ← add_assoc, ← add_assoc]
  rw [hc, add_mul, add_sub_add_right_eq_sub]
  dsimp only [f]
  rw [mul_left_comm, ← mul_sub, U_eq t (ok t u htu hg)]
  by_cases ht : t.card = 1 <;> simp [ht]

/-- For an additive reward, the sum over splits is determined by total mass. -/
theorem potential_mass (g : Comp → ℝ) (hg : ∀ t : Bag, bagSum t g = g (mass t))
    (s : Bag) {h : ℕ} (hh : 0 < h) : potential g h s = g (mass s) / (h : ℝ) := by
  induction hs : s.card using Nat.strongRecOn generalizing s with
  | ind k ih =>
    have hj : jump s (potential g h) = rate s * (g (mass s) / (h : ℝ)) := by
      rw [← jump_const]
      apply jump_congr_mass_card
      intro v hm hv
      have hlt : v.card < k := Nat.lt_of_succ_le (hv.trans hs).le
      rw [ih v.card hlt v rfl, hm]
    have he := potential_eq g h s (fun _ _ _ _ => Nat.add_pos_left hh _)
    rw [hg, hj] at he
    have hp : (0 : ℝ) < h := Nat.cast_pos.mpr hh
    apply mul_left_cancel₀ (ne_of_gt (add_pos_of_pos_of_nonneg hp (rate_nonneg s)))
    rw [sub_eq_iff_eq_add.mp he, add_mul, mul_div_cancel₀ _ (ne_of_gt hp)]

/-- Summing over all choices of a left root counts each selected left vertex. -/
theorem potential_left (s : Bag) {h : ℕ} (hh : 0 < h) :
    potential (fun x => (x.1 : ℝ)) h s = (mass s).1 / (h : ℝ) := by
  refine potential_mass (fun x => (x.1 : ℝ)) ?_ s hh
  intro t
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [bagSum_cons, ih, mass_cons]
    exact (Nat.cast_add x.1 (mass t).1).symm

/-- Summing over roots of either color gives the total size divided by the offset. -/
theorem potential_size (s : Bag) {h : ℕ} (hh : 0 < h) :
    potential (fun x => (x.1 : ℝ) + x.2) h s =
      ((mass s).1 + ((mass s).2 : ℝ)) / (h : ℝ) := by
  refine potential_mass (fun x => (x.1 : ℝ) + x.2) ?_ s hh
  intro t
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [bagSum_cons, ih, mass_cons, Prod.fst_add, Prod.snd_add, Nat.cast_add]
    exact add_add_add_comm _ _ _ _

end MstDisjoint
