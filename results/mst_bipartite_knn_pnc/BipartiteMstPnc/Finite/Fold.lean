module

public import Mathlib.Algebra.BigOperators.Ring.Multiset
public import Mathlib.Basic.Real.Basic

/-!
# Marking and splitting multisets

Both operations count occurrences. In particular, two successive marks choose
distinct positions even when their values coincide. The main identity
`splitSum_contract` separates the contributions where the merged occurrence
is on the first or the second side of a split.
-/

@[expose] public section

namespace MstDisjoint

variable {α β : Type*}

/-- Sum with the multiplicities in `s`. -/
noncomputable def bagSum (s : Multiset α) (f : α → ℝ) : ℝ := (s.map f).sum

@[simp] theorem bagSum_zero (f : α → ℝ) : bagSum 0 f = 0 := by
  simp [bagSum]

theorem bagSum_cons (a : α) (s : Multiset α) (f : α → ℝ) :
    bagSum (a ::ₘ s) f = f a + bagSum s f := by
  simp only [bagSum, Multiset.map_cons, Multiset.sum_cons]

theorem bagSum_append (s t : Multiset α) (f : α → ℝ) :
    bagSum (s + t) f = bagSum s f + bagSum t f := by
  simp only [bagSum, Multiset.map_add, Multiset.sum_add]

theorem bagSum_map (s : Multiset α) (g : α → β) (f : β → ℝ) :
    bagSum (s.map g) f = bagSum s (fun x => f (g x)) := by
  simp only [bagSum, Multiset.map_map, Function.comp_def]

theorem bagSum_congr {s : Multiset α} {f g : α → ℝ}
    (h : ∀ x ∈ s, f x = g x) : bagSum s f = bagSum s g :=
  congrArg Multiset.sum (Multiset.map_congr rfl h)

@[simp] theorem bagSum_zero_fun (s : Multiset α) : bagSum s (fun _ => 0) = 0 := by
  induction s using Multiset.induction_on with
  | empty => exact bagSum_zero _
  | cons a s ih => rw [bagSum_cons, ih, add_zero]

theorem bagSum_add (s : Multiset α) (f g : α → ℝ) :
    bagSum s (fun x => f x + g x) = bagSum s f + bagSum s g :=
  Multiset.sum_map_add

theorem bagSum_sub (s : Multiset α) (f g : α → ℝ) :
    bagSum s (fun x => f x - g x) = bagSum s f - bagSum s g :=
  Multiset.sum_map_sub

theorem bagSum_mul_left (s : Multiset α) (a : ℝ) (f : α → ℝ) :
    bagSum s (fun x => a * f x) = a * bagSum s f :=
  Multiset.sum_map_mul_left

theorem bagSum_mul_right (s : Multiset α) (a : ℝ) (f : α → ℝ) :
    bagSum s (fun x => f x * a) = bagSum s f * a :=
  Multiset.sum_map_mul_right

variable [DecidableEq α]

/-- Mark one occurrence and give the unmarked remainder to the summand. -/
noncomputable def mark (s : Multiset α) (f : α → Multiset α → ℝ) : ℝ :=
  bagSum s fun x => f x (s.erase x)

@[simp] theorem mark_zero (f : α → Multiset α → ℝ) : mark 0 f = 0 :=
  bagSum_zero _

@[simp] theorem mark_zero_fun (s : Multiset α) : mark s (fun _ _ => 0) = 0 :=
  bagSum_zero_fun s

theorem mark_congr {s : Multiset α} {f g : α → Multiset α → ℝ}
    (h : ∀ x r, x ::ₘ r = s → f x r = g x r) : mark s f = mark s g := by
  unfold mark
  exact bagSum_congr fun x hx => h x _ (Multiset.cons_erase hx)

theorem mark_cons (a : α) (s : Multiset α) (f : α → Multiset α → ℝ) :
    mark (a ::ₘ s) f = f a s + mark s (fun x r => f x (a ::ₘ r)) := by
  simp only [mark, bagSum_cons, Multiset.erase_cons_head]
  apply congrArg (f a s + ·)
  apply bagSum_congr
  intro x hx
  rw [Multiset.erase_cons_tail_of_mem hx]

theorem mark_add (s : Multiset α) (f g : α → Multiset α → ℝ) :
    mark s (fun x r => f x r + g x r) = mark s f + mark s g :=
  bagSum_add s (fun x => f x (s.erase x)) (fun x => g x (s.erase x))

theorem mark_sub (s : Multiset α) (f g : α → Multiset α → ℝ) :
    mark s (fun x r => f x r - g x r) = mark s f - mark s g :=
  bagSum_sub s (fun x => f x (s.erase x)) (fun x => g x (s.erase x))

theorem mark_mul_left (s : Multiset α) (a : ℝ) (f : α → Multiset α → ℝ) :
    mark s (fun x r => a * f x r) = a * mark s f :=
  bagSum_mul_left s a (fun x => f x (s.erase x))

theorem mark_mul_right (s : Multiset α) (a : ℝ) (f : α → Multiset α → ℝ) :
    mark s (fun x r => f x r * a) = mark s f * a :=
  bagSum_mul_right s a (fun x => f x (s.erase x))

/-- An ordered split into two bags, with each position independently assigned a side. -/
noncomputable def splitSum (s : Multiset α) (f : Multiset α → Multiset α → ℝ) : ℝ :=
  bagSum s.powerset fun t => f t (s - t)

@[simp] theorem splitSum_zero (f : Multiset α → Multiset α → ℝ) :
    splitSum 0 f = f 0 0 := by
  simp [splitSum, bagSum, Multiset.zero_sub]

@[simp] theorem splitSum_zero_fun (s : Multiset α) : splitSum s (fun _ _ => 0) = 0 :=
  bagSum_zero_fun s.powerset

theorem splitSum_congr {s : Multiset α} {f g : Multiset α → Multiset α → ℝ}
    (h : ∀ t u, t + u = s → f t u = g t u) : splitSum s f = splitSum s g := by
  unfold splitSum
  apply bagSum_congr
  intro t ht
  apply h
  rw [Multiset.add_comm]
  exact Multiset.sub_add_cancel (Multiset.mem_powerset.mp ht)

theorem splitSum_add (s : Multiset α) (f g : Multiset α → Multiset α → ℝ) :
    splitSum s (fun t u => f t u + g t u) = splitSum s f + splitSum s g :=
  bagSum_add s.powerset (fun t => f t (s - t)) (fun t => g t (s - t))

theorem splitSum_sub (s : Multiset α) (f g : Multiset α → Multiset α → ℝ) :
    splitSum s (fun t u => f t u - g t u) = splitSum s f - splitSum s g :=
  bagSum_sub s.powerset (fun t => f t (s - t)) (fun t => g t (s - t))

theorem splitSum_mul_left (s : Multiset α) (a : ℝ) (f : Multiset α → Multiset α → ℝ) :
    splitSum s (fun t u => a * f t u) = a * splitSum s f :=
  bagSum_mul_left s.powerset a (fun t => f t (s - t))

theorem splitSum_mul_right (s : Multiset α) (a : ℝ) (f : Multiset α → Multiset α → ℝ) :
    splitSum s (fun t u => f t u * a) = splitSum s f * a :=
  bagSum_mul_right s.powerset a (fun t => f t (s - t))

theorem splitSum_cons (a : α) (s : Multiset α) (f : Multiset α → Multiset α → ℝ) :
    splitSum (a ::ₘ s) f =
      splitSum s (fun t u => f t (a ::ₘ u)) + splitSum s (fun t u => f (a ::ₘ t) u) := by
  simp only [splitSum, Multiset.powerset_cons, bagSum_append, bagSum_map,
    Multiset.sub_cons, Multiset.erase_cons_head]
  apply congrArg (· + bagSum s.powerset (fun t => f (a ::ₘ t) (s - t)))
  apply bagSum_congr
  intro t ht
  rw [Multiset.cons_sub_of_le a (Multiset.mem_powerset.mp ht)]

theorem splitSum_swap (s : Multiset α) (f : Multiset α → Multiset α → ℝ) :
    splitSum s f = splitSum s (fun t u => f u t) := by
  induction s using Multiset.induction_on generalizing f with
  | empty => rw [splitSum_zero, splitSum_zero]
  | cons a s ih =>
    rw [splitSum_cons, splitSum_cons, add_comm]
    exact congrArg₂ (· + ·) (ih fun t u => f (a ::ₘ t) u) (ih fun t u => f t (a ::ₘ u))

/-- Only the full selection has an empty complement, with multiplicity one. -/
theorem splitSum_full (s : Multiset α) (f : Multiset α → ℝ) :
    splitSum s (fun t u => if u = 0 then f t else 0) = f s := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons a s ih =>
    rw [splitSum_cons]
    simpa using ih (fun t => f (a ::ₘ t))

/-- A mark constrained to the first side can be chosen before the split. -/
theorem splitSum_mark (s : Multiset α) (f : α → Multiset α → Multiset α → ℝ) :
    splitSum s (fun t u => mark t fun x v => f x v u) =
      mark s (fun x r => splitSum r (fun v u => f x v u)) := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons a s ih =>
    simp only [splitSum_cons, mark_cons, splitSum_add, mark_add]
    rw [ih (fun x v u => f x v (a ::ₘ u)), ih (fun x v u => f x (a ::ₘ v) u)]
    exact add_left_comm _ _ _

/-- The two marked occurrences both belong to the first side. -/
theorem splitSum_mark_mark (s : Multiset α) (f : α → α → Multiset α → Multiset α → ℝ) :
    splitSum s (fun t u => mark t fun x r => mark r fun y v => f x y v u) =
      mark s (fun x r => mark r fun y z => splitSum z (f x y)) := by
  rw [splitSum_mark s (fun x r u => mark r fun y v => f x y v u)]
  apply mark_congr
  intro x r _
  exact splitSum_mark r (f x)

/-- The two marked occurrences both belong to the second side. -/
theorem splitSum_mark_mark_right (s : Multiset α)
    (f : α → α → Multiset α → Multiset α → ℝ) :
    splitSum s (fun t u => mark u fun x r => mark r fun y v => f x y t v) =
      mark s (fun x r => mark r fun y z => splitSum z (f x y)) := by
  rw [splitSum_swap s, splitSum_mark_mark s (fun x y v u => f x y u v)]
  apply mark_congr
  intro x r _
  apply mark_congr
  intro y z _
  exact (splitSum_swap z (f x y)).symm

/-- Splitting after contraction counts the pairs on either side of a split.
No symmetry of `merge` or `w` is required because the pairs are ordered. -/
theorem splitSum_contract (s : Multiset α) (merge : α → α → α) (w : α → α → ℝ)
    (f : Multiset α → Multiset α → ℝ) :
    mark s (fun x r => mark r fun y v => w x y * splitSum (merge x y ::ₘ v) f) =
      splitSum s (fun t u =>
        mark t (fun x r => mark r fun y v => w x y * f (merge x y ::ₘ v) u) +
        mark u (fun x r => mark r fun y v => w x y * f t (merge x y ::ₘ v))) := by
  rw [splitSum_add,
    splitSum_mark_mark s (fun x y v u => w x y * f (merge x y ::ₘ v) u),
    splitSum_mark_mark_right s (fun x y t v => w x y * f t (merge x y ::ₘ v))]
  simp only [splitSum_cons, mul_add, mark_add, splitSum_mul_left]
  exact add_comm _ _

end MstDisjoint
