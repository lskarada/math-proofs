import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathStudio.PS1D_PolyReflect

/-- Signed integer represented as a pair `(pos, neg)` of natural numbers (`pos - neg`),
so all kernel arithmetic reduces strictly via core `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.ble`, `Nat.beq`. -/
abbrev NP := Nat × Nat

noncomputable def npVal (a : NP) : ℝ := (a.1 : ℝ) - (a.2 : ℝ)

@[inline] def npNorm (p n : Nat) : NP :=
  if Nat.ble p n then (0, Nat.sub n p) else (Nat.sub p n, 0)

@[inline] def npAdd (a b : NP) : NP :=
  npNorm (Nat.add a.1 b.1) (Nat.add a.2 b.2)

@[inline] def npSub (a b : NP) : NP :=
  npNorm (Nat.add a.1 b.2) (Nat.add a.2 b.1)

@[inline] def npMul (a b : NP) : NP :=
  npNorm (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2))
         (Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1))

@[inline] def npScale (k : Nat) (a : NP) : NP :=
  (Nat.mul k a.1, Nat.mul k a.2)

@[inline] def npEq (a b : NP) : Bool :=
  Nat.beq (Nat.add a.1 b.2) (Nat.add b.1 a.2)

lemma npVal_norm (p n : Nat) : npVal (npNorm p n) = (p : ℝ) - (n : ℝ) := by
  unfold npNorm npVal
  cases h : Nat.ble p n with
  | true =>
    have hle : p ≤ n := Nat.le_of_ble_eq_true h
    simp only [↓reduceIte, Nat.cast_zero, zero_sub, Nat.sub_eq, Nat.cast_sub hle]
    ring
  | false =>
    have hgt : n ≤ p := le_of_lt (Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h))
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, sub_zero, Nat.sub_eq, Nat.cast_sub hgt]

lemma npVal_add (a b : NP) : npVal (npAdd a b) = npVal a + npVal b := by
  unfold npAdd
  rw [npVal_norm]
  unfold npVal
  simp only [Nat.add_eq, Nat.cast_add]
  ring

lemma npVal_sub (a b : NP) : npVal (npSub a b) = npVal a - npVal b := by
  unfold npSub
  rw [npVal_norm]
  unfold npVal
  simp only [Nat.add_eq, Nat.cast_add]
  ring

lemma npVal_mul (a b : NP) : npVal (npMul a b) = npVal a * npVal b := by
  unfold npMul
  rw [npVal_norm]
  unfold npVal
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
  ring

lemma npVal_scale (k : Nat) (a : NP) : npVal (npScale k a) = (k : ℝ) * npVal a := by
  unfold npScale npVal
  simp only [Nat.mul_eq, Nat.cast_mul]
  ring

lemma npVal_eq {a b : NP} (h : npEq a b = true) : npVal a = npVal b := by
  unfold npEq at h
  have heq : a.1 + b.2 = b.1 + a.2 := Nat.eq_of_beq_eq_true h
  have hr : ((a.1 + b.2 : Nat) : ℝ) = ((b.1 + a.2 : Nat) : ℝ) := congrArg Nat.cast heq
  push_cast at hr
  unfold npVal
  linarith

noncomputable def eval1 : List NP → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => npVal c + x * eval1 cs x

noncomputable def eval2 : List (List NP) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | r :: rs, x, y => eval1 r y + x * eval2 rs x y

def add1 : List NP → List NP → List NP
  | [], bs => bs
  | a :: as, bs => match bs with
    | [] => a :: as
    | b :: bs' => npAdd a b :: add1 as bs'

def sub1 : List NP → List NP → List NP
  | [], bs => bs.map (fun b => (b.2, b.1))
  | a :: as, bs => match bs with
    | [] => a :: as
    | b :: bs' => npSub a b :: sub1 as bs'

def scale1 (k : Nat) : List NP → List NP
  | [] => []
  | a :: as => npScale k a :: scale1 k as

def scaleNP1 (k : NP) : List NP → List NP
  | [] => []
  | a :: as => npMul k a :: scaleNP1 k as

def mul1 : List NP → List NP → List NP
  | [], _ => []
  | a :: as, bs => add1 (scaleNP1 a bs) ((0, 0) :: mul1 as bs)

def add2 : List (List NP) → List (List NP) → List (List NP)
  | [], bs => bs
  | a :: as, bs => match bs with
    | [] => a :: as
    | b :: bs' => add1 a b :: add2 as bs'

def sub2 : List (List NP) → List (List NP) → List (List NP)
  | [], bs => bs.map (fun r => r.map (fun b => (b.2, b.1)))
  | a :: as, bs => match bs with
    | [] => a :: as
    | b :: bs' => sub1 a b :: sub2 as bs'

def scale2 (k : Nat) : List (List NP) → List (List NP)
  | [] => []
  | r :: rs => scale1 k r :: scale2 k rs

def scaleNP2 (k : NP) : List (List NP) → List (List NP)
  | [] => []
  | r :: rs => scaleNP1 k r :: scaleNP2 k rs

def shiftY2 : List (List NP) → List (List NP)
  | [] => []
  | r :: rs => ((0, 0) :: r) :: shiftY2 rs

def mulRow2 (r : List NP) : List (List NP) → List (List NP)
  | [] => []
  | b :: bs => mul1 r b :: mulRow2 r bs

def mul2 : List (List NP) → List (List NP) → List (List NP)
  | [], _ => []
  | a :: as, bs => add2 (mulRow2 a bs) ([] :: mul2 as bs)

def mulLin (c0 cx cy : NP) (p : List (List NP)) : List (List NP) :=
  let t0 := if npEq c0 (0, 0) then [] else scaleNP2 c0 p
  let tx := if npEq cx (0, 0) then [] else [] :: scaleNP2 cx p
  let ty := if npEq cy (0, 0) then [] else shiftY2 (scaleNP2 cy p)
  add2 t0 (add2 tx ty)

def mulUniX : List NP → List (List NP) → List (List NP)
  | [], _ => []
  | a :: as, bs => add2 (scaleNP2 a bs) ([] :: mulUniX as bs)

def mulLinX (c0 cx : NP) (p : List NP) : List NP :=
  add1 (scaleNP1 c0 p) ((0, 0) :: scaleNP1 cx p)

def isZero1 : List NP → Bool
  | [] => true
  | a :: as => npEq a (0, 0) && isZero1 as

def eq1 : List NP → List NP → Bool
  | [], bs => isZero1 bs
  | a :: as, bs => match bs with
    | [] => npEq a (0, 0) && isZero1 as
    | b :: bs' => npEq a b && eq1 as bs'

def isZero2 : List (List NP) → Bool
  | [] => true
  | r :: rs => isZero1 r && isZero2 rs

def eq2 : List (List NP) → List (List NP) → Bool
  | [], bs => isZero2 bs
  | a :: as, bs => match bs with
    | [] => isZero1 a && isZero2 as
    | b :: bs' => eq1 a b && eq2 as bs'

lemma eval1_add (a b : List NP) (x : ℝ) : eval1 (add1 a b) x = eval1 a x + eval1 b x := by
  induction a generalizing b with
  | nil => simp [add1, eval1]
  | cons a as ih =>
    cases b with
    | nil => simp [add1, eval1]
    | cons b bs => simp [add1, eval1, npVal_add, ih]; ring

lemma eval1_neg_map (b : List NP) (x : ℝ) :
    eval1 (b.map (fun c => (c.2, c.1))) x = - eval1 b x := by
  induction b with
  | nil => simp [eval1]
  | cons b bs ih => simp [eval1, npVal, ih]; ring

lemma eval1_sub (a b : List NP) (x : ℝ) : eval1 (sub1 a b) x = eval1 a x - eval1 b x := by
  induction a generalizing b with
  | nil => simp [sub1, eval1, eval1_neg_map]
  | cons a as ih =>
    cases b with
    | nil => simp [sub1, eval1]
    | cons b bs => simp [sub1, eval1, npVal_sub, ih]; ring

lemma eval1_scale (k : Nat) (a : List NP) (x : ℝ) : eval1 (scale1 k a) x = (k : ℝ) * eval1 a x := by
  induction a with
  | nil => simp [scale1, eval1]
  | cons a as ih => simp [scale1, eval1, npVal_scale, ih]; ring

lemma eval1_scaleNP (k : NP) (a : List NP) (x : ℝ) : eval1 (scaleNP1 k a) x = npVal k * eval1 a x := by
  induction a with
  | nil => simp [scaleNP1, eval1]
  | cons a as ih => simp [scaleNP1, eval1, npVal_mul, ih]; ring

lemma eval1_mul (a b : List NP) (x : ℝ) : eval1 (mul1 a b) x = eval1 a x * eval1 b x := by
  induction a with
  | nil => simp [mul1, eval1]
  | cons a as ih => simp [mul1, eval1_add, eval1_scaleNP, eval1, npVal, ih]; ring

lemma eval2_add (a b : List (List NP)) (x y : ℝ) : eval2 (add2 a b) x y = eval2 a x y + eval2 b x y := by
  induction a generalizing b with
  | nil => simp [add2, eval2]
  | cons a as ih =>
    cases b with
    | nil => simp [add2, eval2]
    | cons b bs => simp [add2, eval2, eval1_add, ih]; ring

lemma eval2_neg_map (b : List (List NP)) (x y : ℝ) :
    eval2 (b.map (fun r => r.map (fun c => (c.2, c.1)))) x y = - eval2 b x y := by
  induction b with
  | nil => simp [eval2]
  | cons r rs ih => simp [eval2, eval1_neg_map, ih]; ring

lemma eval2_sub (a b : List (List NP)) (x y : ℝ) : eval2 (sub2 a b) x y = eval2 a x y - eval2 b x y := by
  induction a generalizing b with
  | nil => simp [sub2, eval2, eval2_neg_map]
  | cons a as ih =>
    cases b with
    | nil => simp [sub2, eval2]
    | cons b bs => simp [sub2, eval2, eval1_sub, ih]; ring

lemma eval2_scale (k : Nat) (a : List (List NP)) (x y : ℝ) : eval2 (scale2 k a) x y = (k : ℝ) * eval2 a x y := by
  induction a with
  | nil => simp [scale2, eval2]
  | cons r rs ih => simp [scale2, eval2, eval1_scale, ih]; ring

lemma eval2_scaleNP (k : NP) (a : List (List NP)) (x y : ℝ) : eval2 (scaleNP2 k a) x y = npVal k * eval2 a x y := by
  induction a with
  | nil => simp [scaleNP2, eval2]
  | cons r rs ih => simp [scaleNP2, eval2, eval1_scaleNP, ih]; ring

lemma eval2_shiftY (a : List (List NP)) (x y : ℝ) : eval2 (shiftY2 a) x y = y * eval2 a x y := by
  induction a with
  | nil => simp [shiftY2, eval2]
  | cons r rs ih => simp [shiftY2, eval2, eval1, npVal, ih]; ring

lemma eval2_mulRow (r : List NP) (b : List (List NP)) (x y : ℝ) :
    eval2 (mulRow2 r b) x y = eval1 r y * eval2 b x y := by
  induction b with
  | nil => simp [mulRow2, eval2]
  | cons b bs ih => simp [mulRow2, eval2, eval1_mul, ih]; ring

lemma eval2_mul (a b : List (List NP)) (x y : ℝ) : eval2 (mul2 a b) x y = eval2 a x y * eval2 b x y := by
  induction a with
  | nil => simp [mul2, eval2]
  | cons a as ih => simp [mul2, eval2_add, eval2_mulRow, eval2, eval1, ih]; ring

lemma eval2_mulLin (c0 cx cy : NP) (p : List (List NP)) (x y : ℝ) :
    eval2 (mulLin c0 cx cy p) x y = (npVal c0 + npVal cx * x + npVal cy * y) * eval2 p x y := by
  unfold mulLin
  simp only [eval2_add]
  have h0 : eval2 (if npEq c0 (0, 0) then [] else scaleNP2 c0 p) x y = npVal c0 * eval2 p x y := by
    cases h : npEq c0 (0, 0) with
    | true =>
      have h0' := npVal_eq h
      rw [h0']; simp [eval2, npVal]
    | false => simp [eval2_scaleNP]
  have hx : eval2 (if npEq cx (0, 0) then [] else [] :: scaleNP2 cx p) x y = npVal cx * x * eval2 p x y := by
    cases h : npEq cx (0, 0) with
    | true =>
      have hx' := npVal_eq h
      rw [hx']; simp [eval2, npVal]
    | false => simp [eval2, eval1, eval2_scaleNP]; ring
  have hy : eval2 (if npEq cy (0, 0) then [] else shiftY2 (scaleNP2 cy p)) x y = npVal cy * y * eval2 p x y := by
    cases h : npEq cy (0, 0) with
    | true =>
      have hy' := npVal_eq h
      rw [hy']; simp [eval2, npVal]
    | false => simp [eval2_shiftY, eval2_scaleNP]; ring
  rw [h0, hx, hy]; ring

lemma eval2_mulUniX (u : List NP) (p : List (List NP)) (x y : ℝ) :
    eval2 (mulUniX u p) x y = eval1 u x * eval2 p x y := by
  induction u with
  | nil => simp [mulUniX, eval1, eval2]
  | cons a as ih => simp [mulUniX, eval2_add, eval2_scaleNP, eval2, eval1, ih]; ring

lemma eval1_mulLinX (c0 cx : NP) (u : List NP) (x : ℝ) :
    eval1 (mulLinX c0 cx u) x = (npVal c0 + npVal cx * x) * eval1 u x := by
  unfold mulLinX
  simp [eval1_add, eval1_scaleNP, eval1, npVal]; ring

lemma eval1_isZero {a : List NP} (h : isZero1 a = true) (x : ℝ) : eval1 a x = 0 := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    simp only [isZero1, Bool.and_eq_true] at h
    have ha := npVal_eq h.1
    rw [eval1, ha, ih h.2]; simp [npVal]

lemma eval1_eq {a b : List NP} (h : eq1 a b = true) (x : ℝ) : eval1 a x = eval1 b x := by
  induction a generalizing b with
  | nil => simp only [eq1] at h; simp [eval1, eval1_isZero h]
  | cons a as ih =>
    cases b with
    | nil =>
      simp only [eq1, Bool.and_eq_true] at h
      have ha := npVal_eq h.1
      dsimp only [eval1]; rw [ha, eval1_isZero h.2]; simp [npVal]
    | cons b bs =>
      simp only [eq1, Bool.and_eq_true] at h
      simp [eval1, npVal_eq h.1, ih h.2]

lemma eval2_isZero {a : List (List NP)} (h : isZero2 a = true) (x y : ℝ) : eval2 a x y = 0 := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
    simp only [isZero2, Bool.and_eq_true] at h
    simp [eval2, eval1_isZero h.1, ih h.2]

lemma eval2_eq {a b : List (List NP)} (h : eq2 a b = true) (x y : ℝ) : eval2 a x y = eval2 b x y := by
  induction a generalizing b with
  | nil => simp only [eq2] at h; simp [eval2, eval2_isZero h]
  | cons r rs ih =>
    cases b with
    | nil =>
      simp only [eq2, Bool.and_eq_true] at h
      simp [eval2, eval1_isZero h.1, eval2_isZero h.2]
    | cons s ss =>
      simp only [eq2, Bool.and_eq_true] at h
      simp [eval2, eval1_eq h.1, ih h.2]

/-- Horner Bernstein row evaluator for linear factors `u2, v2` in `(x, y)` with `Nat` coefficients (automatically `≥ 0`). -/
def bernRowL (u2_0 u2_x u2_y v2_0 v2_x v2_y : NP) : List Nat → List (List NP) × List (List NP)
  | [] => ([], [[(1, 0)]])
  | c :: cs => match cs with
    | [] => ([[(c, 0)]], mulLin v2_0 v2_x v2_y [[(1, 0)]])
    | _ =>
      let r := bernRowL u2_0 u2_x u2_y v2_0 v2_x v2_y cs
      (add2 (scale2 c r.2) (mulLin u2_0 u2_x u2_y r.1), mulLin v2_0 v2_x v2_y r.2)

/-- Horner Bernstein 2D grid evaluator for `u1, v1` linear in `x` and `u2, v2` linear in `(x, y)`. -/
def bernGridL (u1_0 u1_x v1_0 v1_x u2_0 u2_x u2_y v2_0 v2_x v2_y : NP) : List (List Nat) → List (List NP) × List NP
  | [] => ([], [(1, 0)])
  | row :: rows => match rows with
    | [] => ((bernRowL u2_0 u2_x u2_y v2_0 v2_x v2_y row).1, [v1_0, v1_x])
    | _ =>
      let r := bernGridL u1_0 u1_x v1_0 v1_x u2_0 u2_x u2_y v2_0 v2_x v2_y rows
      (add2 (mulUniX r.2 (bernRowL u2_0 u2_x u2_y v2_0 v2_x v2_y row).1) (mulLin u1_0 u1_x (0, 0) r.1),
       mulLinX v1_0 v1_x r.2)

lemma eval2_bernRowL_nonneg (u2_0 u2_x u2_y v2_0 v2_x v2_y : NP) (row : List Nat) (x y : ℝ)
    (hu2 : 0 ≤ npVal u2_0 + npVal u2_x * x + npVal u2_y * y)
    (hv2 : 0 ≤ npVal v2_0 + npVal v2_x * x + npVal v2_y * y) :
    0 ≤ eval2 (bernRowL u2_0 u2_x u2_y v2_0 v2_x v2_y row).1 x y ∧
    0 ≤ eval2 (bernRowL u2_0 u2_x u2_y v2_0 v2_x v2_y row).2 x y := by
  induction row with
  | nil => simp [bernRowL, eval2, eval1, npVal]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [bernRowL, eval2_mulLin, eval2, eval1, npVal, Nat.cast_zero, sub_zero, mul_zero, add_zero, Nat.cast_one, mul_one]
      exact ⟨Nat.cast_nonneg c, hv2⟩
    | cons c' cs' =>
      obtain ⟨h1, h2⟩ := ih
      simp only [bernRowL, eval2_add, eval2_scale, eval2_mulLin]
      exact ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg c) h2) (mul_nonneg hu2 h1), mul_nonneg hv2 h2⟩

lemma eval2_bernGridL_nonneg (u1_0 u1_x v1_0 v1_x u2_0 u2_x u2_y v2_0 v2_x v2_y : NP) (grid : List (List Nat)) (x y : ℝ)
    (hu1 : 0 ≤ npVal u1_0 + npVal u1_x * x)
    (hv1 : 0 ≤ npVal v1_0 + npVal v1_x * x)
    (hu2 : 0 ≤ npVal u2_0 + npVal u2_x * x + npVal u2_y * y)
    (hv2 : 0 ≤ npVal v2_0 + npVal v2_x * x + npVal v2_y * y) :
    0 ≤ eval2 (bernGridL u1_0 u1_x v1_0 v1_x u2_0 u2_x u2_y v2_0 v2_x v2_y grid).1 x y ∧
    0 ≤ eval1 (bernGridL u1_0 u1_x v1_0 v1_x u2_0 u2_x u2_y v2_0 v2_x v2_y grid).2 x := by
  induction grid with
  | nil => simp [bernGridL, eval2, eval1, npVal]
  | cons row rows ih =>
    have hr := (eval2_bernRowL_nonneg u2_0 u2_x u2_y v2_0 v2_x v2_y row x y hu2 hv2).1
    cases rows with
    | nil =>
      simp only [bernGridL, eval1, mul_zero, add_zero]
      exact ⟨hr, by linarith⟩
    | cons r' rs' =>
      obtain ⟨h1, h2⟩ := ih
      have hu1' : 0 ≤ npVal u1_0 + npVal u1_x * x + npVal (0, 0) * y := by simp [npVal]; exact hu1
      simp only [bernGridL, eval2_add, eval2_mulUniX, eval2_mulLin, eval1_mulLinX]
      exact ⟨add_nonneg (mul_nonneg h2 hr) (mul_nonneg hu1' h1), mul_nonneg hv1 h2⟩

/-- Master kernel-verified 2D Bernstein nonnegativity theorem (`eq2` checked by `rfl`). -/
lemma poly2d_nonneg_of_bern (P : List (List NP))
    (u1_0 u1_x v1_0 v1_x u2_0 u2_x u2_y v2_0 v2_x v2_y : NP)
    (grid : List (List Nat)) (x y : ℝ)
    (hu1 : 0 ≤ npVal u1_0 + npVal u1_x * x)
    (hv1 : 0 ≤ npVal v1_0 + npVal v1_x * x)
    (hu2 : 0 ≤ npVal u2_0 + npVal u2_x * x + npVal u2_y * y)
    (hv2 : 0 ≤ npVal v2_0 + npVal v2_x * x + npVal v2_y * y)
    (heq : eq2 P (bernGridL u1_0 u1_x v1_0 v1_x u2_0 u2_x u2_y v2_0 v2_x v2_y grid).1 = true) :
    0 ≤ eval2 P x y := by
  rw [eval2_eq heq]
  exact (eval2_bernGridL_nonneg u1_0 u1_x v1_0 v1_x u2_0 u2_x u2_y v2_0 v2_x v2_y grid x y hu1 hv1 hu2 hv2).1

def powLinX (c0 cx : NP) : ℕ → List NP
  | 0 => [(1, 0)]
  | n + 1 => mulLinX c0 cx (powLinX c0 cx n)

lemma eval1_powLinX (c0 cx : NP) (n : ℕ) (x : ℝ) :
    eval1 (powLinX c0 cx n) x = (npVal c0 + npVal cx * x) ^ n := by
  induction n with
  | zero => simp [powLinX, eval1, npVal]
  | succ n ih => simp [powLinX, eval1_mulLinX, ih, pow_succ']

/-- One-shot strict positivity of `eval2 P x y` from a kernel-verified 2D Bernstein decomposition of
`K_lhs * (q_e * P - eps_int) * (w0 + wx * x)^dW = K_rhs * bernGridL(...)`. -/
lemma eval2_pos_of_bern_strict (P : List (List NP))
    (u1_0 u1_x v1_0 v1_x u2_0 u2_x u2_y v2_0 v2_x v2_y : NP)
    (w0 wx : NP) (dW K_lhs K_rhs q_e eps_int : Nat)
    (grid : List (List Nat)) (x y : ℝ)
    (hu1 : 0 ≤ npVal u1_0 + npVal u1_x * x)
    (hv1 : 0 ≤ npVal v1_0 + npVal v1_x * x)
    (hu2 : 0 ≤ npVal u2_0 + npVal u2_x * x + npVal u2_y * y)
    (hv2 : 0 ≤ npVal v2_0 + npVal v2_x * x + npVal v2_y * y)
    (hW : 0 < npVal w0 + npVal wx * x)
    (hKl : 0 < K_lhs) (hqe : 0 < q_e) (heps : 0 < eps_int)
    (heq : eq2 (mulUniX (powLinX w0 wx dW) (scale2 K_lhs (sub2 (scale2 q_e P) [[(eps_int, 0)]])))
               (scale2 K_rhs (bernGridL u1_0 u1_x v1_0 v1_x u2_0 u2_x u2_y v2_0 v2_x v2_y grid).1) = true) :
    0 < eval2 P x y := by
  have hbern := (eval2_bernGridL_nonneg u1_0 u1_x v1_0 v1_x u2_0 u2_x u2_y v2_0 v2_x v2_y grid x y hu1 hv1 hu2 hv2).1
  have hrel := eval2_eq heq x y
  simp only [eval2_mulUniX, eval1_powLinX, eval2_scale, eval2_sub, eval2, eval1, npVal,
             Nat.cast_zero, sub_zero, mul_zero, add_zero] at hrel
  have hnn : 0 ≤ (npVal w0 + npVal wx * x) ^ dW * ((K_lhs : ℝ) * ((q_e : ℝ) * eval2 P x y - (eps_int : ℝ))) := by
    dsimp only [npVal]; rw [hrel]
    exact mul_nonneg (Nat.cast_nonneg K_rhs) hbern
  have hWpow : 0 < (npVal w0 + npVal wx * x) ^ dW := pow_pos hW dW
  have h1 : 0 ≤ (K_lhs : ℝ) * ((q_e : ℝ) * eval2 P x y - (eps_int : ℝ)) := nonneg_of_mul_nonneg_right hnn hWpow
  have hKl_r : (0 : ℝ) < (K_lhs : ℝ) := Nat.cast_pos.mpr hKl
  have h2 : 0 ≤ (q_e : ℝ) * eval2 P x y - (eps_int : ℝ) := nonneg_of_mul_nonneg_right h1 hKl_r
  have hqe_r : (0 : ℝ) < (q_e : ℝ) := Nat.cast_pos.mpr hqe
  have heps_r : (0 : ℝ) < (eps_int : ℝ) := Nat.cast_pos.mpr heps
  have h3 : 0 < (q_e : ℝ) * eval2 P x y := by linarith
  exact pos_of_mul_pos_right h3 (le_of_lt hqe_r)

end MathStudio.PS1D_PolyReflect
