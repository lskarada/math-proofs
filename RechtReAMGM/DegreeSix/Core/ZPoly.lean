module
/-
MIT License

Copyright (c) 2026 Bailian He

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Port of Bailian He's AutoMath/RechtReL7Core/ZPoly.lean. Local module names.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import RechtReAMGM.DegreeSix.Core.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Dense integer polynomials for kernel computation

A polynomial is the list of its coefficients, constant term first. All operations are structurally
recursive and use the integer operations directly, so that `decide +kernel` evaluates them quickly.
-/

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core

namespace ZPoly

/-- The value at a point of a commutative ring. -/
def evalIn (R : Type*) [CommRing R] : ZPoly → R → R
  | [], _ => 0
  | a :: p, x => (a : R) + x * evalIn R p x

/-- The value at an integer. -/
abbrev eval : ZPoly → ℤ → ℤ := evalIn ℤ

/-- The value at a real number. -/
noncomputable abbrev evalR : ZPoly → ℝ → ℝ := evalIn ℝ

section

variable {R : Type*} [CommRing R]

@[simp] theorem evalIn_nil (x : R) : evalIn R [] x = 0 := rfl

@[simp] theorem evalIn_cons (a : Int) (p : ZPoly) (x : R) :
    evalIn R (a :: p) x = (a : R) + x * evalIn R p x := rfl

theorem evalIn_add : ∀ (p q : ZPoly) (x : R), evalIn R (add p q) x = evalIn R p x + evalIn R q x
  | [], q, x => by simp [add]
  | a :: p, [], x => by simp [add]
  | a :: p, b :: q, x => by
    have h : ((Int.add a b : ℤ) : R) = (a : R) + b := Int.cast_add a b
    rw [add, evalIn_cons, evalIn_cons, evalIn_cons, evalIn_add p q x, h]
    ring

theorem evalIn_smul (c : Int) : ∀ (p : ZPoly) (x : R), evalIn R (smul c p) x = c * evalIn R p x
  | [], x => by simp [smul]
  | a :: p, x => by
    have h : ((Int.mul c a : ℤ) : R) = (c : R) * a := Int.cast_mul c a
    rw [smul, evalIn_cons, evalIn_cons, evalIn_smul c p x, h]
    ring

theorem evalIn_mul : ∀ (p q : ZPoly) (x : R), evalIn R (mul p q) x = evalIn R p x * evalIn R q x
  | [], q, x => by simp [mul]
  | a :: p, q, x => by
    have h : ((Int.ofNat 0 : ℤ) : R) = 0 := Int.cast_zero
    rw [mul, evalIn_add, evalIn_smul, evalIn_cons, evalIn_cons, evalIn_mul p q x, h]
    ring

theorem evalIn_shift (a : Int) : ∀ (p : ZPoly) (x : R), evalIn R (shift a p) x = evalIn R p (x + a)
  | [], x => by simp [shift]
  | c :: p, x => by
    rw [shift, evalIn_add, evalIn_mul, evalIn_shift a p x]
    simp only [evalIn_cons, evalIn_nil, Int.cast_one]
    ring

theorem isZero_sound : ∀ (p : ZPoly) (x : R), isZero p = true → evalIn R p x = 0
  | [], _, _ => rfl
  | a :: p, x, h => by
    simp only [isZero, Bool.and_eq_true, beq_iff_eq] at h
    rw [evalIn_cons, isZero_sound p x h.2, h.1]
    simp

/-- Polynomials that agree up to trailing zeros have equal values. -/
theorem eqv_sound : ∀ (p q : ZPoly) (x : R), eqv p q = true → evalIn R p x = evalIn R q x
  | [], q, x, h => (isZero_sound q x h).symm
  | a :: p, [], x, h => isZero_sound (a :: p) x h
  | a :: p, b :: q, x, h => by
    simp only [eqv, Bool.and_eq_true, beq_iff_eq] at h
    rw [evalIn_cons, evalIn_cons, eqv_sound p q x h.2, h.1]

end

theorem eval_add (p q : ZPoly) (x : ℤ) : eval (add p q) x = eval p x + eval q x := evalIn_add p q x

theorem eval_mul (p q : ZPoly) (x : ℤ) : eval (mul p q) x = eval p x * eval q x := evalIn_mul p q x

theorem eval_shift (a : Int) (p : ZPoly) (x : ℤ) : eval (shift a p) x = eval p (x + a) :=
  evalIn_shift a p x

theorem evalR_cons (a : Int) (p : ZPoly) (x : ℝ) : evalR (a :: p) x = (a : ℝ) + x * evalR p x := rfl

theorem evalR_add (p q : ZPoly) (x : ℝ) : evalR (add p q) x = evalR p x + evalR q x :=
  evalIn_add p q x

theorem evalR_smul (c : Int) (p : ZPoly) (x : ℝ) : evalR (smul c p) x = c * evalR p x :=
  evalIn_smul c p x

theorem evalR_mul (p q : ZPoly) (x : ℝ) : evalR (mul p q) x = evalR p x * evalR q x :=
  evalIn_mul p q x

theorem evalR_shift (a : Int) (p : ZPoly) (x : ℝ) : evalR (shift a p) x = evalR p (x + a) :=
  evalIn_shift a p x

/-- The integer value and the real value agree at integers. -/
theorem evalR_intCast : ∀ (p : ZPoly) (x : ℤ), evalR p (x : ℝ) = (eval p x : ℝ)
  | [], x => by simp
  | a :: p, x => by
    have h := evalR_intCast p x
    simp only [evalIn_cons, h]
    push_cast
    ring

theorem allNonneg_evalR_nonneg : ∀ (p : ZPoly) (s : ℝ), 0 ≤ s → allNonneg p = true → 0 ≤ evalR p s
  | [], _, _, _ => le_rfl
  | a :: p, s, hs, h => by
    simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : (0 : ℝ) ≤ a := by exact_mod_cast h.1
    have h2 := allNonneg_evalR_nonneg p s hs h.2
    simp only [evalIn_cons]
    positivity

theorem isPos_evalR_pos : ∀ (p : ZPoly) (s : ℝ), 0 ≤ s → isPos p = true → 0 < evalR p s
  | [], _, _, h => by simp [isPos] at h
  | a :: p, s, hs, h => by
    simp only [isPos, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : (0 : ℝ) < a := by exact_mod_cast h.1
    have h2 := allNonneg_evalR_nonneg p s hs h.2
    simp only [evalIn_cons]
    positivity

/-- The value of `ffact a k` at `x` is a falling factorial. -/
theorem evalR_ffact_natCast (n : ℕ) (x : ℝ) : ∀ (k : ℕ) (a : Int), x + a = n →
    evalR (ffact a k) x = (n.descFactorial k : ℝ) := by
  intro k
  induction k generalizing n with
  | zero => intro a _; simp [ffact]
  | succ k ih =>
    intro a h
    rw [ffact, evalR_mul]
    have e : evalR [a, 1] x = n := by
      simp only [evalIn_cons, evalIn_nil, Int.cast_one]
      linarith
    cases n with
    | zero => rw [e]; simp
    | succ n =>
      rw [e, ih n (a - 1) (by push_cast at h ⊢; linarith), Nat.succ_descFactorial_succ]
      push_cast
      ring

end ZPoly

end RechtReAMGM.DegreeSix.Core
