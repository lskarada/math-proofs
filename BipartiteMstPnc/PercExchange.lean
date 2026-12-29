module

public import BipartiteMstPnc.PercParts
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace CorePerc
variable {m : ℕ}

abbrev Node (m : ℕ) := Option (Fin m) ⊕ Option (Fin m)
def u0 : Node m := .inl none
def v0 : Node m := .inr none
def xi (i : Fin m) : Node m := .inl (some i)
def yj (i : Fin m) : Node m := .inr (some i)

def expct (p : ℝ) (f : Full m → ℝ) : ℝ := ∑ w, edgeMass p w * f w

lemma expct_congr {f g : Full m → ℝ} (p : ℝ) (h : ∀ w, f w = g w) :
    expct p f = expct p g := congrArg (expct p) (funext h)

lemma expct_add (p : ℝ) (f g : Full m → ℝ) :
    expct p (fun w => f w + g w) = expct p f + expct p g := by
  simp [expct, mul_add, Finset.sum_add_distrib]

lemma expct_sub (p : ℝ) (f g : Full m → ℝ) :
    expct p (fun w => f w - g w) = expct p f - expct p g := by
  simp [expct, mul_sub, Finset.sum_sub_distrib]

lemma expct_sum (p : ℝ) (f : Fin m → Full m → ℝ) :
    expct p (fun w => ∑ i, f i w) = ∑ i, expct p (f i) := by
  simp only [expct, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma expct_perm (p : ℝ) (σ : Equiv.Perm (Option (Fin m) × Option (Fin m)))
    (f : Full m → ℝ) : expct p (fun w => f (w ∘ σ)) = expct p f := by
  let τ : Equiv.Perm (Full m) := σ.symm.arrowCongr (Equiv.refl Bool)
  refine Fintype.sum_equiv τ _ _ fun w => ?_
  have h : edgeMass p (w ∘ σ) = edgeMass p w := Equiv.prod_comp σ (fun e => if w e then p else 1-p)
  change _ = edgeMass p (w ∘ σ) * f (w ∘ σ)
  rw [h]

lemma perm_left (σ : Equiv.Perm (Option (Fin m))) (w : Full m) (x y : Node m) :
    linked (w ∘ (σ.prodCongr (Equiv.refl _))) x y ↔
      linked w (x.map σ id) (y.map σ id) := by
  constructor
  · intro h c hc
    exact h (fun z => c (z.map σ id)) fun i j he => hc (σ i) j he
  · intro h c hc
    have hh := h (fun z => c (z.map σ.symm id)) (by
      intro i j he
      apply hc (σ.symm i) j
      simpa using he)
    have hfix (z : Node m) : (z.map σ id).map σ.symm id = z := by cases z <;> simp
    rwa [hfix, hfix] at hh

lemma transpose (w : Full m) (x y : Node m) :
    linked (w ∘ Equiv.prodComm _ _) x y ↔ linked w x.swap y.swap := by
  constructor
  · intro h c hc
    exact h (fun z => c z.swap) fun i j he => (hc j i he).symm
  · intro h c hc
    simpa only [Sum.swap_swap] using h (fun z => c z.swap) fun i j he => (hc j i he).symm

lemma rev (w : Full m) (x y : Node m) : linked w x y ↔ linked w y x :=
  ⟨fun h c hc => (h c hc).symm, fun h c hc => (h c hc).symm⟩

lemma follow {w : Full m} {x y z : Node m} (h : linked w x y) (g : linked w y z) :
    linked w x z := fun c hc => (h c hc).trans (g c hc)

def gap (i : Fin m) (w : Full m) : ℝ := bit (linked w u0 v0) - bit (linked w u0 (xi i))

def side (u v x : Node m) (w : Full m) : ℝ :=
  bit (¬linked w u v) * (bit (linked w x v) - bit (linked w x u))

theorem expct_gap (p : ℝ) (x i : Fin m) : expct p (gap x) = expct p (gap i) := by
  let σ := Equiv.swap (some x) (some i)
  rw [← expct_perm p (σ.prodCongr (Equiv.refl _)) (gap x)]
  apply expct_congr
  intro w
  simp only [gap, perm_left]
  have hnone : σ none = none := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  simp [u0, v0, xi, hnone, show σ (some x) = some i from Equiv.swap_apply_left _ _]

theorem expct_side (p : ℝ) (i : Fin m) :
    expct p (gap i) = expct p (side u0 v0 (xi i)) := by
  let f : Full m → ℝ := fun w => bit (linked w u0 v0) * bit (¬linked w u0 (xi i))
  let g : Full m → ℝ := fun w => bit (¬linked w u0 v0) * bit (linked w (xi i) u0)
  have hf : gap i = fun w => f w - g w := by
    funext w
    unfold gap f g
    rw [rev w (xi i) u0]
    by_cases a : linked w u0 v0 <;> by_cases b : linked w u0 (xi i) <;> simp [bit, a, b]
  let σ := Equiv.swap (none : Option (Fin m)) (some i)
  rw [hf, expct_sub, ← expct_perm p (σ.prodCongr (Equiv.refl _)) f, ← expct_sub]
  apply expct_congr
  intro w
  dsimp only [f,g,side]
  simp only [perm_left]
  have hu : Sum.map σ id (u0 : Node m) = xi i := by simp [σ,u0,xi]
  have hx : Sum.map σ id (xi i) = (u0 : Node m) := by simp [σ,u0,xi]
  have hv : Sum.map σ id (v0 : Node m) = (v0 : Node m) := rfl
  rw [hu, hx, hv, mul_sub]
  by_cases h : linked w (xi i) v0
  · have heq : linked w (xi i) u0 ↔ linked w u0 v0 :=
      ⟨fun a => follow ((rev _ _ _).mp a) h, fun a => follow h ((rev _ _ _).mp a)⟩
    rw [heq, mul_comm (bit (linked w (xi i) v0))]
  · simp [bit,h]

theorem expct_transpose (p : ℝ) (i : Fin m) :
    expct p (side u0 v0 (xi i)) = expct p (side v0 u0 (yj i)) := by
  rw [← expct_perm p (Equiv.prodComm _ _) (side u0 v0 (xi i))]
  apply expct_congr
  intro w
  simp only [side, transpose]
  rfl

/-- Exchange the marked left vertex before exposing the core, then add the transposed law. -/
theorem mark_average (p : ℝ) (x : Fin m) :
    expct p (markScore (m := m)) = (2 * (m : ℝ)) * expct p (gap x) := by
  have eq : (markScore (m := m)) = fun w =>
      (∑ i : Fin m, side u0 v0 (xi i) w) + ∑ i : Fin m, side v0 u0 (yj i) w := by
    funext w
    unfold markScore side
    rw [rev w v0 u0, mul_add, Finset.mul_sum, Finset.mul_sum]
    rfl
  rw [eq, expct_add, expct_sum p (fun i => side u0 v0 (xi i)),
    expct_sum p (fun i => side v0 u0 (yj i))]
  simp_rw [← expct_transpose, ← expct_side, ← expct_gap p x]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, two_mul, add_mul]

end CorePerc
