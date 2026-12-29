module

public import BipartiteMstPnc.Finite.Fold

/-!
# Contraction rates and the scalar recurrence

Each directed choice of two distinct occurrences counts edges from the left
vertices of the first to the right vertices of the second. The two orders
together give the coalescence weight for the unordered pair.
-/

@[expose] public section

namespace MstDisjoint

abbrev Comp := ℕ × ℕ
abbrev Bag := Multiset Comp

def mass (s : Bag) : Comp := s.sum

def edge (x y : Comp) : ℕ := x.1 * y.2

def cut (t u : Bag) : ℕ := edge (mass t) (mass u) + edge (mass u) (mass t)

@[simp] theorem mass_zero : mass 0 = 0 := Multiset.sum_zero

@[simp] theorem mass_singleton (x : Comp) : mass {x} = x := Multiset.sum_singleton x

theorem mass_cons (x : Comp) (s : Bag) : mass (x ::ₘ s) = x + mass s :=
  Multiset.sum_cons x s

theorem mass_add (t u : Bag) : mass (t + u) = mass t + mass u := Multiset.sum_add t u

theorem edge_add_left (x y z : Comp) : edge (x + y) z = edge x z + edge y z :=
  Nat.add_mul x.1 y.1 z.2

theorem edge_add_right (x y z : Comp) : edge x (y + z) = edge x y + edge x z :=
  Nat.mul_add x.1 y.2 z.2

theorem cut_comm (t u : Bag) : cut t u = cut u t := Nat.add_comm _ _

@[simp] theorem cut_zero_left (u : Bag) : cut 0 u = 0 := by
  simp [cut, edge]

@[simp] theorem cut_zero_right (t : Bag) : cut t 0 = 0 := by
  rw [cut_comm, cut_zero_left]

theorem cut_add_left (s t u : Bag) : cut (s + t) u = cut s u + cut t u := by
  unfold cut
  rw [mass_add, edge_add_left, edge_add_right, add_add_add_comm]

theorem cut_add_right (s t u : Bag) : cut s (t + u) = cut s t + cut s u := by
  rw [cut_comm, cut_add_left, cut_comm t, cut_comm u]

/-- Total weighted value of all one-step contractions. -/
noncomputable def jump (s : Bag) (f : Bag → ℝ) : ℝ :=
  mark s fun x r => mark r fun y v => (edge x y : ℝ) * f ((x + y) ::ₘ v)

/-- Total weight of all one-step contractions. -/
noncomputable def rate (s : Bag) : ℝ := jump s (fun _ => 1)

@[simp] theorem jump_zero (f : Bag → ℝ) : jump 0 f = 0 := mark_zero _

@[simp] theorem jump_singleton (x : Comp) (f : Bag → ℝ) : jump {x} f = 0 := by
  rw [← Multiset.cons_zero, jump, mark_cons, mark_zero, mark_zero, add_zero]

@[simp] theorem rate_zero : rate 0 = 0 := jump_zero _

@[simp] theorem rate_singleton (x : Comp) : rate {x} = 0 := jump_singleton x _

theorem jump_congr {s : Bag} {f g : Bag → ℝ}
    (h : ∀ x y v, x ::ₘ y ::ₘ v = s → f ((x + y) ::ₘ v) = g ((x + y) ::ₘ v)) :
    jump s f = jump s g := by
  unfold jump
  apply mark_congr
  intro x r hx
  apply mark_congr
  intro y v hy
  rw [h x y v (by rw [hy, hx])]

theorem jump_congr_mass_card {s : Bag} {f g : Bag → ℝ}
    (h : ∀ v : Bag, mass v = mass s → v.card + 1 = s.card → f v = g v) :
    jump s f = jump s g := by
  apply jump_congr
  intro x y v hv
  apply h
  · simp only [← hv, mass_cons, add_assoc]
  · simp only [← hv, Multiset.card_cons]

theorem jump_add (s : Bag) (f g : Bag → ℝ) :
    jump s (fun v => f v + g v) = jump s f + jump s g := by
  simp only [jump, mul_add, mark_add]

theorem jump_sub (s : Bag) (f g : Bag → ℝ) :
    jump s (fun v => f v - g v) = jump s f - jump s g := by
  simp only [jump, mul_sub, mark_sub]

theorem jump_mul_left (s : Bag) (a : ℝ) (f : Bag → ℝ) :
    jump s (fun v => a * f v) = a * jump s f := by
  unfold jump
  rw [← mark_mul_left]
  apply mark_congr
  intro x r _
  rw [← mark_mul_left]
  apply mark_congr
  intro y v _
  exact mul_left_comm _ _ _

theorem jump_mul_right (s : Bag) (a : ℝ) (f : Bag → ℝ) :
    jump s (fun v => f v * a) = jump s f * a := by
  rw [mul_comm (jump s f), ← jump_mul_left]
  exact jump_congr fun _ _ _ _ => mul_comm _ _

theorem jump_const (s : Bag) (a : ℝ) : jump s (fun _ => a) = rate s * a := by
  rw [rate, ← jump_mul_right]
  simp only [one_mul]

theorem bagSum_nonneg {α : Type*} {s : Multiset α} {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ bagSum s f := by
  induction s using Multiset.induction_on with
  | empty => rw [bagSum_zero]
  | cons a s ih =>
    rw [bagSum_cons]
    exact add_nonneg (hf a (Multiset.mem_cons_self a s))
      (ih fun x hx => hf x (Multiset.mem_cons.mpr (.inr hx)))

theorem mark_nonneg {α : Type*} [DecidableEq α] {s : Multiset α}
    {f : α → Multiset α → ℝ} (hf : ∀ x r, x ::ₘ r = s → 0 ≤ f x r) :
    0 ≤ mark s f := by
  unfold mark
  exact bagSum_nonneg fun x hx => hf x _ (Multiset.cons_erase hx)

theorem jump_nonneg (s : Bag) {f : Bag → ℝ} (hf : ∀ v, 0 ≤ f v) : 0 ≤ jump s f := by
  unfold jump
  apply mark_nonneg
  intro x r _
  apply mark_nonneg
  intro y v _
  exact mul_nonneg (Nat.cast_nonneg _) (hf _)

theorem rate_nonneg (s : Bag) : 0 ≤ rate s := jump_nonneg s fun _ => zero_le_one

theorem mark_edge_left (x : Comp) (s : Bag) :
    mark s (fun y _ => (edge x y : ℝ)) = (edge x (mass s) : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp [edge]
  | cons y s ih => rw [mark_cons, ih, mass_cons, edge_add_right, Nat.cast_add]

theorem mark_edge_right (x : Comp) (s : Bag) :
    mark s (fun y _ => (edge y x : ℝ)) = (edge (mass s) x : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp [edge]
  | cons y s ih => rw [mark_cons, ih, mass_cons, edge_add_left, Nat.cast_add]

theorem rate_cons (x : Comp) (s : Bag) : rate (x ::ₘ s) = rate s + (cut {x} s : ℝ) := by
  simp only [rate, jump, mul_one, mark_cons, mark_add, cut, mass_singleton, Nat.cast_add]
  rw [mark_edge_left, mark_edge_right, ← add_assoc, add_comm]

/-- Every pair is inside one part or crosses the cut. -/
theorem rate_add (t u : Bag) : rate (t + u) = rate t + rate u + (cut t u : ℝ) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.cons_add, rate_cons, ih, rate_cons, ← Multiset.singleton_add x t,
      cut_add_left, cut_add_right, Nat.cast_add, Nat.cast_add]
    rw [add_right_comm (rate t) (cut {x} t : ℝ) (rate u),
      add_assoc (rate t + rate u), add_assoc (rate t + rate u),
      add_comm (cut t u : ℝ), add_assoc (cut {x} t : ℝ)]

/-- Each call on a contracted state uses one less unit of fuel. -/
noncomputable def UFuel (h : ℕ) : ℕ → Bag → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun s =>
    ((if s.card = 1 then (1 : ℝ) else 0) + jump s (UFuel h k)) / ((h : ℝ) + rate s)

noncomputable def U (s : Bag) (h : ℕ) : ℝ := UFuel h s.card s

@[simp] theorem U_zero (h : ℕ) : U 0 h = 0 := by
  rw [U, Multiset.card_zero, UFuel]

theorem UFuel_nonneg (h k : ℕ) (s : Bag) : 0 ≤ UFuel h k s := by
  induction k generalizing s with
  | zero => simp [UFuel]
  | succ k ih =>
    rw [UFuel]
    apply div_nonneg _ (add_nonneg (Nat.cast_nonneg _) (rate_nonneg s))
    apply add_nonneg _ (jump_nonneg s ih)
    split
    · exact zero_le_one
    · exact le_rfl

theorem U_nonneg (s : Bag) (h : ℕ) : 0 ≤ U s h := UFuel_nonneg h s.card s

theorem U_eq (s : Bag) {h : ℕ} (hh : 0 < h) :
    ((h : ℝ) + rate s) * U s h - jump s (fun v => U v h) =
      if s.card = 1 then 1 else 0 := by
  cases hs : s.card with
  | zero =>
    have he := Multiset.card_eq_zero.mp hs
    subst s
    simp
  | succ k =>
    have hd : (h : ℝ) + rate s ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hh) (rate_nonneg s))
    have hj : jump s (fun v => U v h) = jump s (UFuel h k) := by
      apply jump_congr_mass_card
      intro v _ hv
      rw [U, Nat.succ.inj (hv.trans hs)]
    rw [hj, U, hs, UFuel, mul_div_cancel₀ _ hd, add_sub_cancel_right, hs]

end MstDisjoint
