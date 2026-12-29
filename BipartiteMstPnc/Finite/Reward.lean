module

public import BipartiteMstPnc.Finite.Counted
public import BipartiteMstPnc.Finite.Resolvent

/-!
# The balanced coalescent as a scalar potential

A zero cut separates no vertices of opposite colors. In a balanced bag one
side then has zero mass. We suppress the reward of that mass when applying
the scalar recurrence. This does not affect the potential, since a selection
of zero mass in a bag of nonempty components is empty and has resolvent zero.
-/

@[expose] public section

namespace MstDisjoint

/-- The contribution of one component to the numerator of the immediate cost. -/
noncomputable def reward (n : ℕ) (x : Comp) : ℝ :=
  2 * (2 * (n : ℝ) - ((x.1 : ℝ) + x.2)) * (((x.1 : ℝ) + x.2) - 1)

theorem reward_full (n : ℕ) : reward n (n, n) = 0 := by
  simp [reward, two_mul]

theorem eq_zero_of_mass_zero {s : Bag} (hm : mass s = 0) (hv : (0, 0) ∉ s) :
    s = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [mass_cons] at hm
  have hl : x.1 + (mass t).1 = 0 := congrArg Prod.fst hm
  have hr : x.2 + (mass t).2 = 0 := congrArg Prod.snd hm
  have hx0 : x = (0, 0) :=
    Prod.ext (Nat.add_eq_zero_iff.mp hl).1 (Nat.add_eq_zero_iff.mp hr).1
  exact hv (Multiset.mem_cons.mpr (.inl hx0.symm))

theorem mass_eq_zero_or_of_cut_eq_zero {n : ℕ} {t u : Bag}
    (hm : mass (t + u) = (n, n)) (hc : cut t u = 0) :
    mass t = 0 ∨ mass u = 0 := by
  rw [mass_add] at hm
  have he : (mass t).1 + (mass u).1 = (mass t).2 + (mass u).2 :=
    (congrArg Prod.fst hm).trans (congrArg Prod.snd hm).symm
  unfold cut edge at hc
  obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.mp hc
  rcases Nat.mul_eq_zero.mp h₁ with ht₁ | hu₂ <;>
    rcases Nat.mul_eq_zero.mp h₂ with hu₁ | ht₂
  · rw [ht₁, hu₁] at he
    exact .inl (Prod.ext ht₁ (Nat.add_eq_zero_iff.mp he.symm).1)
  · exact .inl (Prod.ext ht₁ ht₂)
  · exact .inr (Prod.ext hu₁ hu₂)
  · rw [ht₂, hu₂] at he
    exact .inl (Prod.ext (Nat.add_eq_zero_iff.mp he).1 ht₂)

/-- Isolating a single occurrence exhibits a positive part of the rate. -/
theorem rate_pos_of_balanced {n : ℕ} {s : Bag} (hm : mass s = (n, n))
    (hv : (0, 0) ∉ s) (hk : 2 ≤ s.card) : 0 < rate s := by
  induction s using Multiset.induction_on with
  | empty => simp at hk
  | cons x s _ =>
    rw [rate_cons]
    apply add_pos_of_nonneg_of_pos (rate_nonneg s)
    apply Nat.cast_pos.mpr
    apply Nat.pos_of_ne_zero
    intro hc
    rw [← Multiset.singleton_add x s] at hm
    rcases mass_eq_zero_or_of_cut_eq_zero hm hc with hx | hs
    · rw [mass_singleton] at hx
      exact hv (Multiset.mem_cons.mpr (.inl hx.symm))
    · have hs0 := eq_zero_of_mass_zero hs (fun h => hv (Multiset.mem_cons_of_mem h))
      simp [hs0] at hk

/-- The scalar potential satisfies the same terminal and step equations as `E`. -/
theorem E_eq_potential {k : ℕ} (n : ℕ) (v : Fin k → Comp)
    (hm : mass (asBag v) = (n, n)) (hv : (0, 0) ∉ asBag v) :
    E n k v = potential (reward n) 0 (asBag v) := by
  let g : Comp → ℝ := fun x => if x = (0, 0) then 0 else reward n x
  have hg0 : g 0 = 0 := ite_eq_left rfl
  have hfull : g (n, n) = 0 := by simp [g, reward_full]
  have heq : potential g 0 (asBag v) = potential (reward n) 0 (asBag v) := by
    unfold potential
    apply splitSum_congr
    intro t u htu
    by_cases hz : mass t = 0
    · have ht : (0, 0) ∉ t := by
        rw [← htu] at hv
        exact fun h => hv (Multiset.mem_add.mpr (.inl h))
      rw [eq_zero_of_mass_zero hz ht, U_zero, mul_zero, mul_zero]
    · have hn : mass t ≠ (0, 0) := hz
      simp only [g, ite_eq_right hn]
  refine Eq.trans ?_ heq
  refine E_eq_of_bag n (potential g 0) ?_ ?_ ?_ v hm hv
  · intro s hms _ hc
    induction s using Multiset.induction_on with
    | empty => simp [potential]
    | cons x s _ =>
      rw [Multiset.card_cons] at hc
      have hs : s = 0 :=
        Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hc))
      subst s
      rw [potential, splitSum_cons, splitSum_zero, splitSum_zero, hms, hfull,
        U_zero, mul_zero, zero_mul, add_zero]
  · intro s hms hvs _
    have hp := potential_eq g 0 s (by
      intro t u htu hn
      rw [Nat.zero_add]
      apply Nat.pos_of_ne_zero
      intro hc
      rw [← htu] at hms
      apply hn
      rcases mass_eq_zero_or_of_cut_eq_zero hms hc with ht | hu
      · rw [ht, hg0]
      · rw [mass_add, hu, add_zero] at hms
        rw [hms, hfull])
    rw [Nat.cast_zero, zero_add] at hp
    rw [sub_eq_iff_eq_add.mp hp]
    apply congrArg (· + jump s (potential g 0))
    apply bagSum_congr
    intro x hx
    have hx0 : x ≠ (0, 0) := by
      intro he
      exact hvs (he ▸ hx)
    exact ite_eq_right hx0
  · intro s hms hvs hk
    exact ne_of_gt (rate_pos_of_balanced hms hvs hk)

/-- The exact initial vector in `pDisj`, including both blocks of singletons. -/
theorem E_initial_eq_potential (n : ℕ) :
    E n (n + n) (fun i => if i.val < n then (1, 0) else (0, 1)) =
      potential (reward n) 0
        (Multiset.replicate n (1, 0) + Multiset.replicate n (0, 1)) := by
  rw [← asBag_init n]
  apply E_eq_potential
  · rw [asBag_init, mass_replicate_pair]
  · rw [asBag_init]
    exact zero_notMem_replicate_pair n n

end MstDisjoint
