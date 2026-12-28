module

public import Stab3Purity.PauliBloch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

open Matrix BigOperators Finset
open scoped ComplexOrder

namespace Stab3Purity

/-! # Pure-Kernel Binary-Split Checker, and 3-Qubit Pauli Algebra -/

/-- Structurally recursive binary range check over `[lo, hi)` when `hi ≤ lo + 2^d`. -/
def allRangePow2 : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, hi, p => if lo < hi then p lo else true
  | d + 1, lo, hi, p =>
    if hi ≤ lo then true
    else allRangePow2 d lo hi p && allRangePow2 d (lo + 2 ^ d) hi p

lemma allRangePow2_spec : ∀ (d lo hi : ℕ) (p : ℕ → Bool),
    allRangePow2 d lo hi p = true → ∀ i, lo ≤ i → i < hi → i < lo + 2 ^ d → p i = true := by
  intro d
  induction d with
  | zero =>
    intro lo hi p h i hlo hhi hpow
    have heq : i = lo := by simp at hpow; omega
    subst heq
    simpa [allRangePow2, hhi] using h
  | succ d ih =>
    intro lo hi p h i hlo hhi hpow
    have hnot : ¬ (hi ≤ lo) := by omega
    simp only [allRangePow2, hnot, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : i < lo + 2 ^ d
    · exact ih lo hi p h.1 i hlo hhi hlt
    · exact ih (lo + 2 ^ d) hi p h.2 i (by omega) hhi (by rw [Nat.pow_succ] at hpow; omega)

lemma forall_fin_of_allRange {N : ℕ} (d : ℕ) (hd : N ≤ 2 ^ d) (p : Fin N → Bool)
    (h : allRangePow2 d 0 N (fun i => if hi : i < N then p ⟨i, hi⟩ else true) = true) :
    ∀ x : Fin N, p x = true := by
  intro x
  have hx := allRangePow2_spec d 0 N (fun i => if hi : i < N then p ⟨i, hi⟩ else true) h x.1 (Nat.zero_le _) x.2 (by omega)
  simp [x.2] at hx
  exact hx

/-- 100% structurally recursive binary-tree range sum over `[lo, hi)` when `hi ≤ lo + 2^d`
(ZERO `List.finRange`, ZERO `maxRecDepth`!). -/
def sumRangePow2 : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, lo, hi, f => if lo < hi then f lo else 0
  | d + 1, lo, hi, f =>
    if hi ≤ lo then 0
    else sumRangePow2 d lo hi f + sumRangePow2 d (lo + 2 ^ d) hi f

lemma sumRangePow2_eq_sum : ∀ (d lo hi : ℕ) (f : ℕ → ℕ),
    sumRangePow2 d lo hi f =
      ∑ i ∈ Finset.Ico lo (min hi (lo + 2 ^ d)), f i := by
  intro d
  induction d with
  | zero =>
    intro lo hi f
    unfold sumRangePow2
    by_cases h : lo < hi
    · have hm : min hi (lo + 2 ^ 0) = lo + 1 := by
        rw [pow_zero]; exact min_eq_right (by omega)
      simp only [h, ↓reduceIte, hm, Nat.Ico_succ_singleton, Finset.sum_singleton]
    · have hm : min hi (lo + 2 ^ 0) ≤ lo := by
        rw [pow_zero]; exact le_trans (min_le_left _ _) (by omega)
      simp only [h, ↓reduceIte, Finset.Ico_eq_empty_of_le hm, Finset.sum_empty]
  | succ d ih =>
    intro lo hi f
    unfold sumRangePow2
    by_cases h : hi ≤ lo
    · have hm : min hi (lo + 2 ^ (d + 1)) ≤ lo := le_trans (min_le_left _ _) h
      simp only [h, ↓reduceIte, Finset.Ico_eq_empty_of_le hm, Finset.sum_empty]
    · simp only [h, ↓reduceIte]
      rw [ih lo hi f, ih (lo + 2 ^ d) hi f]
      by_cases hmid : hi ≤ lo + 2 ^ d
      · have hm1 : min hi (lo + 2 ^ d) = hi := min_eq_left hmid
        have hm2 : min hi (lo + 2 ^ (d + 1)) = hi := min_eq_left (by rw [Nat.pow_succ]; omega)
        have hempty : Finset.Ico (lo + 2 ^ d) (min hi (lo + 2 ^ d + 2 ^ d)) = ∅ :=
          Finset.Ico_eq_empty_of_le (le_trans (min_le_left _ _) hmid)
        rw [hm1, hm2, hempty, Finset.sum_empty, add_zero]
      · have hm1 : min hi (lo + 2 ^ d) = lo + 2 ^ d := min_eq_right (by omega)
        have hpow : lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        have hpow_le : lo + 2 ^ d ≤ lo + 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        have hle_min : lo + 2 ^ d ≤ min hi (lo + 2 ^ (d + 1)) := le_min (by omega) hpow_le
        rw [hm1, hpow]
        exact Finset.sum_Ico_consecutive f (by omega) hle_min

lemma sumRangePow2_fin {N : ℕ} (d : ℕ) (hd : N ≤ 2 ^ d) (f : Fin N → ℕ) :
    sumRangePow2 d 0 N (fun i => if hi : i < N then f ⟨i, hi⟩ else 0) = ∑ x : Fin N, f x := by
  rw [sumRangePow2_eq_sum]
  have hm : min N (0 + 2 ^ d) = N := min_eq_left (by omega)
  rw [hm]
  refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_Ico.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i _ j _ h; exact congr_arg Fin.val h
  · intro x _; exact ⟨x.1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, x.2⟩, Fin.ext rfl⟩
  · intro i hi; simp [(Finset.mem_Ico.mp hi).2]

/-- 8-way radix tree for O(log₈ N) pure-kernel indexed lookup (2–4 steps, zero `List`/`Array` traversal!). -/
inductive Tree8 (α : Type) where
  | leaf (a : α) : Tree8 α
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : Tree8 α) : Tree8 α

def Tree8.get {α : Type} : Tree8 α → ℕ → α
  | .leaf a, _ => a
  | .node c0 c1 c2 c3 c4 c5 c6 c7, i =>
    match i % 8 with
    | 0 => c0.get (i / 8)
    | 1 => c1.get (i / 8)
    | 2 => c2.get (i / 8)
    | 3 => c3.get (i / 8)
    | 4 => c4.get (i / 8)
    | 5 => c5.get (i / 8)
    | 6 => c6.get (i / 8)
    | _ => c7.get (i / 8)

/-- Pure-kernel 6-bit bitwise XOR (100% exposed `Nat` arithmetic for Lean 4.36 `module`!). -/
def xor6Nat (a b : ℕ) : ℕ :=
  ((a + b) % 2) +
  2 * (((a / 2) + (b / 2)) % 2) +
  4 * (((a / 4) + (b / 4)) % 2) +
  8 * (((a / 8) + (b / 8)) % 2) +
  16 * (((a / 16) + (b / 16)) % 2) +
  32 * (((a / 32) + (b / 32)) % 2)

lemma bits6_extract (b0 b1 b2 b3 b4 b5 : ℕ)
    (h0 : b0 < 2) (h1 : b1 < 2) (h2 : b2 < 2) (h3 : b3 < 2) (h4 : b4 < 2) (h5 : b5 < 2) :
    let n := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5
    n % 2 = b0 ∧ (n / 2) % 2 = b1 ∧ (n / 4) % 2 = b2 ∧ (n / 8) % 2 = b3 ∧
    (n / 16) % 2 = b4 ∧ n / 32 = b5 ∧ n < 64 := by
  intro n; dsimp only [n]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma bits6_reconstruct (n : ℕ) (hn : n < 64) :
    n = (n % 2) + 2 * ((n / 2) % 2) + 4 * ((n / 4) % 2) +
        8 * ((n / 8) % 2) + 16 * ((n / 16) % 2) + 32 * ((n / 32) % 2) := by
  have h64 : ∀ k : Fin 64,
      k.1 = (k.1 % 2) + 2 * ((k.1 / 2) % 2) + 4 * ((k.1 / 4) % 2) +
            8 * ((k.1 / 8) % 2) + 16 * ((k.1 / 16) % 2) + 32 * ((k.1 / 32) % 2) := by decide
  exact h64 ⟨n, hn⟩

lemma xor6Nat_bits (a b : ℕ) :
    xor6Nat a b % 2 = (a + b) % 2 ∧
    (xor6Nat a b / 2) % 2 = (a / 2 + b / 2) % 2 ∧
    (xor6Nat a b / 4) % 2 = (a / 4 + b / 4) % 2 ∧
    (xor6Nat a b / 8) % 2 = (a / 8 + b / 8) % 2 ∧
    (xor6Nat a b / 16) % 2 = (a / 16 + b / 16) % 2 ∧
    xor6Nat a b / 32 = (a / 32 + b / 32) % 2 ∧
    xor6Nat a b < 64 :=
  bits6_extract _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

lemma xor6Nat_lt (a b : ℕ) : xor6Nat a b < 64 := (xor6Nat_bits a b).2.2.2.2.2.2

/-- Pure-kernel 3-bit bitwise XOR on `Fin 8`. -/
def xor3Nat (a b : ℕ) : ℕ :=
  ((a + b) % 2) + 2 * (((a / 2) + (b / 2)) % 2) + 4 * (((a / 4) + (b / 4)) % 2)

lemma bits3_extract (b0 b1 b2 : ℕ) (h0 : b0 < 2) (h1 : b1 < 2) (h2 : b2 < 2) :
    let n := b0 + 2 * b1 + 4 * b2
    n % 2 = b0 ∧ (n / 2) % 2 = b1 ∧ n / 4 = b2 ∧ n < 8 := by
  intro n; dsimp only [n]
  refine ⟨by omega, by omega, by omega, by omega⟩

lemma xor3Nat_bits (a b : ℕ) :
    xor3Nat a b % 2 = (a + b) % 2 ∧
    (xor3Nat a b / 2) % 2 = (a / 2 + b / 2) % 2 ∧
    xor3Nat a b / 4 = (a / 4 + b / 4) % 2 ∧
    xor3Nat a b < 8 :=
  bits3_extract _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

def xor3 (a b : Fin 8) : Fin 8 := ⟨xor3Nat a.1 b.1, (xor3Nat_bits a.1 b.1).2.2.2⟩

lemma mod2_eq_of_add_mod2_zero (x y : ℕ) (h : 0 = (x + y) % 2) : x % 2 = y % 2 := by omega
lemma mod2_add_assoc_step (x y a b c : ℕ) (hx : x % 2 = (a + b) % 2) (hy : y % 2 = (b + c) % 2) :
    (x + c) % 2 = (a + y) % 2 := by omega
lemma mod2_add_assoc_direct (x y a b c : ℕ) (hx : x = (a + b) % 2) (hy : y = (b + c) % 2) :
    (x + c) % 2 = (a + y) % 2 := by omega

lemma xor3_comm (a b : Fin 8) : xor3 a b = xor3 b a := by
  apply Fin.ext; unfold xor3 xor3Nat; dsimp only; simp only [Nat.add_comm]

lemma xor3_self (a : Fin 8) : xor3 a a = 0 := by
  apply Fin.ext; unfold xor3 xor3Nat; dsimp only
  have h : ∀ x : ℕ, (x + x) % 2 = 0 := fun x => by omega
  simp [h]

lemma xor3_zero (a : Fin 8) : xor3 a 0 = a := by
  apply Fin.ext; unfold xor3 xor3Nat; dsimp only
  have ha := a.2; omega

lemma bits3_eq (x y : ℕ) (hx : x < 8) (hy : y < 8)
    (h0 : x % 2 = y % 2) (h1 : (x / 2) % 2 = (y / 2) % 2) (h2 : (x / 4) % 2 = (y / 4) % 2) : x = y := by
  omega

lemma xor3_eq_zero_iff (a b : Fin 8) : xor3 a b = 0 ↔ a = b := by
  constructor
  · intro h
    have hv : xor3Nat a.1 b.1 = 0 := congr_arg Fin.val h
    have hb := xor3Nat_bits a.1 b.1
    rw [hv] at hb
    exact Fin.ext (bits3_eq a.1 b.1 a.2 b.2
      (mod2_eq_of_add_mod2_zero _ _ hb.1)
      (mod2_eq_of_add_mod2_zero _ _ hb.2.1)
      (mod2_eq_of_add_mod2_zero _ _ hb.2.2.1))
  · intro h; subst h; exact xor3_self a

lemma xor3_assoc (a b c : Fin 8) : xor3 (xor3 a b) c = xor3 a (xor3 b c) := by
  apply Fin.ext
  change xor3Nat (xor3Nat a.1 b.1) c.1 = xor3Nat a.1 (xor3Nat b.1 c.1)
  set ab := xor3Nat a.1 b.1
  set bc := xor3Nat b.1 c.1
  have hab : ab % 2 = (a.1 + b.1) % 2 ∧ (ab / 2) % 2 = (a.1 / 2 + b.1 / 2) % 2 ∧ ab / 4 = (a.1 / 4 + b.1 / 4) % 2 ∧ ab < 8 := xor3Nat_bits a.1 b.1
  have hbc : bc % 2 = (b.1 + c.1) % 2 ∧ (bc / 2) % 2 = (b.1 / 2 + c.1 / 2) % 2 ∧ bc / 4 = (b.1 / 4 + c.1 / 4) % 2 ∧ bc < 8 := xor3Nat_bits b.1 c.1
  unfold xor3Nat
  rw [mod2_add_assoc_step ab bc a.1 b.1 c.1 hab.1 hbc.1,
      mod2_add_assoc_step (ab / 2) (bc / 2) (a.1 / 2) (b.1 / 2) (c.1 / 2) hab.2.1 hbc.2.1,
      mod2_add_assoc_direct (ab / 4) (bc / 4) (a.1 / 4) (b.1 / 4) (c.1 / 4) hab.2.2.1 hbc.2.2.1]

/-- Symplectic XOR on `Fin 64`. -/
def pauliXor (u v : Fin 64) : Fin 64 := ⟨xor6Nat u.1 v.1, xor6Nat_lt u.1 v.1⟩

lemma pauliXor_comm (u v : Fin 64) : pauliXor u v = pauliXor v u := by
  apply Fin.ext; unfold pauliXor xor6Nat; dsimp only
  simp only [Nat.add_comm]

lemma pauliXor_self (u : Fin 64) : pauliXor u u = 0 := by
  apply Fin.ext; unfold pauliXor xor6Nat; dsimp only
  have h : ∀ x : ℕ, (x + x) % 2 = 0 := fun x => by omega
  simp [h]

lemma pauliXor_zero_left (u : Fin 64) : pauliXor 0 u = u := by
  apply Fin.ext; unfold pauliXor xor6Nat; dsimp only
  simp only [Fin.val_zero, Nat.zero_div, Nat.zero_add]
  exact (bits6_reconstruct u.1 u.2).symm

lemma pauliXor_zero_right (u : Fin 64) : pauliXor u 0 = u := by
  rw [pauliXor_comm, pauliXor_zero_left]

lemma pauliXor_eq_zero_iff (u v : Fin 64) : pauliXor u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hv : xor6Nat u.1 v.1 = 0 := congr_arg Fin.val h
    have hb := xor6Nat_bits u.1 v.1
    rw [hv] at hb
    apply Fin.ext
    rw [bits6_reconstruct u.1 u.2, bits6_reconstruct v.1 v.2,
      mod2_eq_of_add_mod2_zero _ _ hb.1,
      mod2_eq_of_add_mod2_zero _ _ hb.2.1,
      mod2_eq_of_add_mod2_zero _ _ hb.2.2.1,
      mod2_eq_of_add_mod2_zero _ _ hb.2.2.2.1,
      mod2_eq_of_add_mod2_zero _ _ hb.2.2.2.2.1,
      mod2_eq_of_add_mod2_zero _ _ hb.2.2.2.2.2.1]
  · intro h; subst h; exact pauliXor_self u

lemma pauliXor_assoc (u v w : Fin 64) : pauliXor (pauliXor u v) w = pauliXor u (pauliXor v w) := by
  apply Fin.ext
  change xor6Nat (xor6Nat u.1 v.1) w.1 = xor6Nat u.1 (xor6Nat v.1 w.1)
  set uv := xor6Nat u.1 v.1
  set vw := xor6Nat v.1 w.1
  have huv := xor6Nat_bits u.1 v.1
  have hvw := xor6Nat_bits v.1 w.1
  change uv % 2 = _ ∧ _ at huv
  change vw % 2 = _ ∧ _ at hvw
  unfold xor6Nat
  rw [mod2_add_assoc_step uv vw u.1 v.1 w.1 huv.1 hvw.1,
      mod2_add_assoc_step (uv / 2) (vw / 2) (u.1 / 2) (v.1 / 2) (w.1 / 2) huv.2.1 hvw.2.1,
      mod2_add_assoc_step (uv / 4) (vw / 4) (u.1 / 4) (v.1 / 4) (w.1 / 4) huv.2.2.1 hvw.2.2.1,
      mod2_add_assoc_step (uv / 8) (vw / 8) (u.1 / 8) (v.1 / 8) (w.1 / 8) huv.2.2.2.1 hvw.2.2.2.1,
      mod2_add_assoc_step (uv / 16) (vw / 16) (u.1 / 16) (v.1 / 16) (w.1 / 16) huv.2.2.2.2.1 hvw.2.2.2.2.1,
      mod2_add_assoc_direct (uv / 32) (vw / 32) (u.1 / 32) (v.1 / 32) (w.1 / 32) huv.2.2.2.2.2.1 hvw.2.2.2.2.2.1]

lemma div16_eq_zero_arith (x a b : ℕ) (_hx : x < 64) (ha : a < 64) (hb : b < 64)
    (h1 : (x / 16) % 2 = (a / 16 + b / 16) % 2) (h2 : x / 32 = (a / 32 + b / 32) % 2) :
    x / 16 = 0 ↔ a / 16 = b / 16 := by
  have hx' : x / 16 = (x / 16) % 2 + 2 * (x / 32) := by omega
  have ha' : a / 16 = (a / 16) % 2 + 2 * (a / 32) := by omega
  have hb' : b / 16 = (b / 16) % 2 + 2 * (b / 32) := by omega
  omega

lemma pauliXor_div16 (u v : Fin 64) :
    (pauliXor u v).1 / 16 = 0 ↔ u.1 / 16 = v.1 / 16 := by
  have hb := xor6Nat_bits u.1 v.1
  exact div16_eq_zero_arith (xor6Nat u.1 v.1) u.1 v.1 hb.2.2.2.2.2.2 u.2 v.2 hb.2.2.2.2.1 hb.2.2.2.2.2.1

lemma pauliXor_div32 (u v : Fin 64) :
    (pauliXor u v).1 / 32 = ((u.1 / 32) + (v.1 / 32)) % 2 :=
  (xor6Nat_bits u.1 v.1).2.2.2.2.2.1

/-- Exact 4th-root-of-unity phase `i^p` for `p : Fin 4`. -/
def iPow : Fin 4 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Complex.I
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -Complex.I

lemma iPow_add (a b : Fin 4) : iPow a * iPow b = iPow ⟨(a.1 + b.1) % 4, by omega⟩ := by
  fin_cases a <;> fin_cases b <;> simp [iPow]

/-- Single-qubit Pauli multiplication `(phase_pow, prod_idx)`. -/
def pauli1Mul (a b : Fin 4) : Fin 4 × Fin 4 :=
  match a.1, b.1 with
  | 0, _ => (0, b)
  | _, 0 => (0, a)
  | 1, 1 => (0, 0)
  | 2, 2 => (0, 0)
  | 3, 3 => (0, 0)
  | 1, 2 => (1, 3)
  | 2, 3 => (1, 1)
  | 3, 1 => (1, 2)
  | 2, 1 => (3, 3)
  | 3, 2 => (3, 1)
  | 1, 3 => (3, 2)
  | _, _ => (0, 0)

lemma pauli1_mul_eq (a b : Fin 4) :
    pauli1 a * pauli1 b = iPow (pauli1Mul a b).1 • pauli1 (pauli1Mul a b).2 := by
  fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli1, pauli1Mul, iPow, Matrix.mul_apply, Fin.sum_univ_two])

/-- Exact 3-qubit Pauli multiplication phase `pauliPhase u v : Fin 4`. -/
def pauliPhase (u v : Fin 64) : Fin 4 :=
  let tu := pauliIdxToTriple u
  let tv := pauliIdxToTriple v
  let p0 := (pauli1Mul tu.1 tv.1).1.1
  let p1 := (pauli1Mul tu.2.1 tv.2.1).1.1
  let p2 := (pauli1Mul tu.2.2 tv.2.2).1.1
  ⟨(p0 + p1 + p2) % 4, by omega⟩

lemma bit2ToPauli_xor_mod (x1 z1 x2 z2 : ℕ) :
    bit2ToPauli ((x1 % 2 + x2 % 2) % 2) ((z1 % 2 + z2 % 2) % 2) =
      (pauli1Mul (bit2ToPauli x1 z1) (bit2ToPauli x2 z2)).2 := by
  have h16 : ∀ a b c d : Fin 2,
      bit2ToPauli ((a.1 + c.1) % 2) ((b.1 + d.1) % 2) =
      (pauli1Mul (bit2ToPauli a.1 b.1) (bit2ToPauli c.1 d.1)).2 := by decide
  have hred : ∀ x z : ℕ, bit2ToPauli x z = bit2ToPauli (x % 2) (z % 2) := by
    intro x z; unfold bit2ToPauli; simp
  rw [hred x1 z1, hred x2 z2]
  exact h16 ⟨x1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨z1 % 2, Nat.mod_lt _ (by decide)⟩
            ⟨x2 % 2, Nat.mod_lt _ (by decide)⟩ ⟨z2 % 2, Nat.mod_lt _ (by decide)⟩

lemma mod8_bit0_arith (x a b : ℕ) (h : x % 2 = (a + b) % 2) :
    (x % 8) % 2 = ((a % 8) % 2 + (b % 8) % 2) % 2 := by omega
lemma mod8_bit1_arith (x a b : ℕ) (h : (x / 2) % 2 = (a / 2 + b / 2) % 2) :
    (x % 8 / 2) % 2 = ((a % 8 / 2) % 2 + (b % 8 / 2) % 2) % 2 := by omega
lemma mod8_bit2_arith (x a b : ℕ) (h : (x / 4) % 2 = (a / 4 + b / 4) % 2) :
    (x % 8 / 4) % 2 = ((a % 8 / 4) % 2 + (b % 8 / 4) % 2) % 2 := by omega
lemma div8_bit0_arith (x a b : ℕ) (h : (x / 8) % 2 = (a / 8 + b / 8) % 2) :
    (x / 8) % 2 = ((a / 8) % 2 + (b / 8) % 2) % 2 := by omega
lemma div8_bit1_arith (x a b : ℕ) (h : (x / 16) % 2 = (a / 16 + b / 16) % 2) :
    (x / 8 / 2) % 2 = ((a / 8 / 2) % 2 + (b / 8 / 2) % 2) % 2 := by omega
lemma div8_bit2_arith (x a b : ℕ) (h : x / 32 = (a / 32 + b / 32) % 2) :
    (x / 8 / 4) % 2 = ((a / 8 / 4) % 2 + (b / 8 / 4) % 2) % 2 := by omega

lemma pauliXor_triple (u v : Fin 64) :
    pauliIdxToTriple (pauliXor u v) =
      ((pauli1Mul (pauliIdxToTriple u).1 (pauliIdxToTriple v).1).2,
       (pauli1Mul (pauliIdxToTriple u).2.1 (pauliIdxToTriple v).2.1).2,
       (pauli1Mul (pauliIdxToTriple u).2.2 (pauliIdxToTriple v).2.2).2) := by
  have hred : ∀ x z : ℕ, bit2ToPauli x z = bit2ToPauli (x % 2) (z % 2) := by
    intro x z; unfold bit2ToPauli; simp
  have hb := xor6Nat_bits u.1 v.1
  have hz0 := mod8_bit0_arith _ _ _ hb.1
  have hz1 := mod8_bit1_arith _ _ _ hb.2.1
  have hz2 := mod8_bit2_arith _ _ _ hb.2.2.1
  have hx0 := div8_bit0_arith _ _ _ hb.2.2.2.1
  have hx1 := div8_bit1_arith _ _ _ hb.2.2.2.2.1
  have hx2 := div8_bit2_arith _ _ _ hb.2.2.2.2.2.1
  unfold pauliIdxToTriple pauliXor
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [hred (xor6Nat u.1 v.1 / 8) (xor6Nat u.1 v.1 % 8), hx0, hz0, bit2ToPauli_xor_mod]
  · rw [hred (xor6Nat u.1 v.1 / 8 / 2) (xor6Nat u.1 v.1 % 8 / 2), hx1, hz1, bit2ToPauli_xor_mod]
  · rw [hred (xor6Nat u.1 v.1 / 8 / 4) (xor6Nat u.1 v.1 % 8 / 4), hx2, hz2, bit2ToPauli_xor_mod]

lemma pauli64_mul_eq (u v : Fin 64) :
    pauli64 u * pauli64 v = iPow (pauliPhase u v) • pauli64 (pauliXor u v) := by
  ext i j
  unfold pauli64
  rw [pauli3_mul_apply, pauli1_mul_eq, pauli1_mul_eq, pauli1_mul_eq, pauliXor_triple]
  simp only [Matrix.smul_apply, smul_eq_mul, pauli3, Matrix.of_apply]
  have hph : iPow (pauli1Mul (pauliIdxToTriple u).1 (pauliIdxToTriple v).1).1 *
      iPow (pauli1Mul (pauliIdxToTriple u).2.1 (pauliIdxToTriple v).2.1).1 *
      iPow (pauli1Mul (pauliIdxToTriple u).2.2 (pauliIdxToTriple v).2.2).1 =
      iPow (pauliPhase u v) := by
    rw [iPow_add, iPow_add]
    congr 1; apply Fin.ext
    simp only [pauliPhase, Nat.mod_add_mod]
  calc
    _ = (iPow (pauli1Mul (pauliIdxToTriple u).1 (pauliIdxToTriple v).1).1 *
          iPow (pauli1Mul (pauliIdxToTriple u).2.1 (pauliIdxToTriple v).2.1).1 *
          iPow (pauli1Mul (pauliIdxToTriple u).2.2 (pauliIdxToTriple v).2.2).1) *
        (pauli1 (pauli1Mul (pauliIdxToTriple u).1 (pauliIdxToTriple v).1).2 ⟨i.1 / 4, by omega⟩ ⟨j.1 / 4, by omega⟩ *
         pauli1 (pauli1Mul (pauliIdxToTriple u).2.1 (pauliIdxToTriple v).2.1).2 ⟨(i.1 / 2) % 2, by omega⟩ ⟨(j.1 / 2) % 2, by omega⟩ *
         pauli1 (pauli1Mul (pauliIdxToTriple u).2.2 (pauliIdxToTriple v).2.2).2 ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩) := by ring
    _ = _ := by rw [hph]

/-- Pure-kernel symplectic inner product on `Fin 64` (`false` iff `pauli64 u` and `pauli64 v` commute). -/
def sympIP (u v : Fin 64) : Bool :=
  let xu := u.1 / 8; let zu := u.1 % 8
  let xv := v.1 / 8; let zv := v.1 % 8
  let s := (xu % 2) * (zv % 2) + ((xu / 2) % 2) * ((zv / 2) % 2) + (xu / 4) * (zv / 4) +
           (zu % 2) * (xv % 2) + ((zu / 2) % 2) * ((xv / 2) % 2) + (zu / 4) * (xv / 4)
  (s % 2) == 1

lemma pauliXBit_bit2 (x z : ℕ) : pauliXBit (bit2ToPauli x z) = x % 2 := by
  have h4 : ∀ a b : Fin 2, pauliXBit (bit2ToPauli a.1 b.1) = a.1 := by decide
  have hred : bit2ToPauli x z = bit2ToPauli (x % 2) (z % 2) := by unfold bit2ToPauli; simp
  rw [hred]; exact h4 ⟨x % 2, Nat.mod_lt _ (by decide)⟩ ⟨z % 2, Nat.mod_lt _ (by decide)⟩

lemma pauliZBit_bit2 (x z : ℕ) : pauliZBit (bit2ToPauli x z) = z % 2 := by
  have h4 : ∀ a b : Fin 2, pauliZBit (bit2ToPauli a.1 b.1) = b.1 := by decide
  have hred : bit2ToPauli x z = bit2ToPauli (x % 2) (z % 2) := by unfold bit2ToPauli; simp
  rw [hred]; exact h4 ⟨x % 2, Nat.mod_lt _ (by decide)⟩ ⟨z % 2, Nat.mod_lt _ (by decide)⟩

lemma pauli1Mul_phase_mod2 (a b : Fin 4) :
    (pauli1Mul a b).1.1 % 2 = (pauliXBit a * pauliZBit b + pauliZBit a * pauliXBit b) % 2 := by
  revert a b; decide

lemma pauli1Mul_phase_swap (a b : Fin 4) :
    (pauli1Mul b a).1.1 = ((pauli1Mul a b).1.1 + 2 * ((pauliXBit a * pauliZBit b + pauliZBit a * pauliXBit b) % 2)) % 4 := by
  revert a b; decide

lemma add3_mod_eq (a b c m : ℕ) :
    (a % m + b % m + c % m) % m = (a + b + c) % m := by
  rw [Nat.add_mod (a % m + b % m), Nat.add_mod (a % m), Nat.mod_mod, Nat.mod_mod, Nat.mod_mod,
      ← Nat.add_mod a b, ← Nat.add_mod (a + b) c]

lemma phase_comm_arith (p0 p1 p2 s0 s1 s2 : ℕ) :
    (p0 + p1 + p2) % 4 = ((p0 + 2 * (s0 % 2)) % 4 + (p1 + 2 * (s1 % 2)) % 4 + (p2 + 2 * (s2 % 2)) % 4) % 4 ↔
    (s0 + s1 + s2) % 2 ≠ 1 := by
  have h1 : ((p0 + 2 * (s0 % 2)) % 4 + (p1 + 2 * (s1 % 2)) % 4 + (p2 + 2 * (s2 % 2)) % 4) % 4 =
      (p0 + p1 + p2 + 2 * (s0 % 2 + s1 % 2 + s2 % 2)) % 4 := by
    rw [add3_mod_eq]; congr 1; ring
  have h2 : (2 * (s0 % 2 + s1 % 2 + s2 % 2)) % 4 = (2 * ((s0 + s1 + s2) % 2)) % 4 := by
    have hmod : (s0 % 2 + s1 % 2 + s2 % 2) % 2 = (s0 + s1 + s2) % 2 := add3_mod_eq s0 s1 s2 2
    have hmul : ∀ a b : ℕ, a % 2 = b % 2 → (2 * a) % 4 = (2 * b) % 4 := fun a b h => by omega
    exact hmul _ _ (by rw [hmod, Nat.mod_mod])
  rw [h1, Nat.add_mod (p0 + p1 + p2), h2, ← Nat.add_mod]
  generalize p0 + p1 + p2 = P
  generalize s0 + s1 + s2 = S
  omega

lemma phase_even_arith (p0 p1 p2 s0 s1 s2 : ℕ)
    (h0 : p0 % 2 = s0 % 2) (h1 : p1 % 2 = s1 % 2) (h2 : p2 % 2 = s2 % 2) (hs : (s0 + s1 + s2) % 2 ≠ 1) :
    (p0 + p1 + p2) % 4 = 0 ∨ (p0 + p1 + p2) % 4 = 2 := by
  have hp : (p0 + p1 + p2) % 2 = (s0 + s1 + s2) % 2 := by
    rw [← add3_mod_eq p0 p1 p2 2, h0, h1, h2, add3_mod_eq s0 s1 s2 2]
  generalize p0 + p1 + p2 = P at hp ⊢
  generalize s0 + s1 + s2 = S at hp hs
  omega

lemma pauliPhase_comm_iff (u v : Fin 64) :
    pauliPhase u v = pauliPhase v u ↔ sympIP u v = false := by
  set tu := pauliIdxToTriple u
  set tv := pauliIdxToTriple v
  set s0 := (u.1 / 8 % 2) * (v.1 % 8 % 2) + (u.1 % 8 % 2) * (v.1 / 8 % 2)
  set s1 := (u.1 / 8 / 2 % 2) * (v.1 % 8 / 2 % 2) + (u.1 % 8 / 2 % 2) * (v.1 / 8 / 2 % 2)
  set s2 := (u.1 / 8 / 4) * (v.1 % 8 / 4) + (u.1 % 8 / 4) * (v.1 / 8 / 4)
  have h2u : (u.1 / 8 / 4) % 2 = u.1 / 8 / 4 := by omega
  have h2z : (u.1 % 8 / 4) % 2 = u.1 % 8 / 4 := by omega
  have h2v : (v.1 / 8 / 4) % 2 = v.1 / 8 / 4 := by omega
  have h2vz : (v.1 % 8 / 4) % 2 = v.1 % 8 / 4 := by omega
  have hs0 : (pauli1Mul tv.1 tu.1).1.1 = ((pauli1Mul tu.1 tv.1).1.1 + 2 * (s0 % 2)) % 4 := by
    simpa [s0, tu, tv, pauliIdxToTriple, pauliXBit_bit2, pauliZBit_bit2] using pauli1Mul_phase_swap tu.1 tv.1
  have hs1 : (pauli1Mul tv.2.1 tu.2.1).1.1 = ((pauli1Mul tu.2.1 tv.2.1).1.1 + 2 * (s1 % 2)) % 4 := by
    simpa [s1, tu, tv, pauliIdxToTriple, pauliXBit_bit2, pauliZBit_bit2] using pauli1Mul_phase_swap tu.2.1 tv.2.1
  have hs2 : (pauli1Mul tv.2.2 tu.2.2).1.1 = ((pauli1Mul tu.2.2 tv.2.2).1.1 + 2 * (s2 % 2)) % 4 := by
    simpa [s2, tu, tv, pauliIdxToTriple, pauliXBit_bit2, pauliZBit_bit2, h2u, h2z, h2v, h2vz] using pauli1Mul_phase_swap tu.2.2 tv.2.2
  have hsum_eq :
      (u.1 / 8 % 2) * (v.1 % 8 % 2) + (u.1 / 8 / 2 % 2) * (v.1 % 8 / 2 % 2) + (u.1 / 8 / 4) * (v.1 % 8 / 4) +
      (u.1 % 8 % 2) * (v.1 / 8 % 2) + (u.1 % 8 / 2 % 2) * (v.1 / 8 / 2 % 2) + (u.1 % 8 / 4) * (v.1 / 8 / 4) =
      s0 + s1 + s2 := by simp only [s0, s1, s2]; ring
  unfold pauliPhase sympIP
  simp only [Fin.ext_iff, beq_eq_false_iff_ne, ne_eq]
  change ((pauli1Mul tu.1 tv.1).1.1 + (pauli1Mul tu.2.1 tv.2.1).1.1 + (pauli1Mul tu.2.2 tv.2.2).1.1) % 4 =
    ((pauli1Mul tv.1 tu.1).1.1 + (pauli1Mul tv.2.1 tu.2.1).1.1 + (pauli1Mul tv.2.2 tu.2.2).1.1) % 4 ↔
    ((u.1 / 8 % 2) * (v.1 % 8 % 2) + (u.1 / 8 / 2 % 2) * (v.1 % 8 / 2 % 2) + (u.1 / 8 / 4) * (v.1 % 8 / 4) +
     (u.1 % 8 % 2) * (v.1 / 8 % 2) + (u.1 % 8 / 2 % 2) * (v.1 / 8 / 2 % 2) + (u.1 % 8 / 4) * (v.1 / 8 / 4)) % 2 ≠ 1
  rw [hsum_eq, hs0, hs1, hs2]
  exact phase_comm_arith _ _ _ s0 s1 s2

lemma pauliPhase_even_of_comm (u v : Fin 64) (h : sympIP u v = false) :
    (pauliPhase u v).1 = 0 ∨ (pauliPhase u v).1 = 2 := by
  set tu := pauliIdxToTriple u
  set tv := pauliIdxToTriple v
  set s0 := (u.1 / 8 % 2) * (v.1 % 8 % 2) + (u.1 % 8 % 2) * (v.1 / 8 % 2)
  set s1 := (u.1 / 8 / 2 % 2) * (v.1 % 8 / 2 % 2) + (u.1 % 8 / 2 % 2) * (v.1 / 8 / 2 % 2)
  set s2 := (u.1 / 8 / 4) * (v.1 % 8 / 4) + (u.1 % 8 / 4) * (v.1 / 8 / 4)
  have h2u : (u.1 / 8 / 4) % 2 = u.1 / 8 / 4 := by omega
  have h2z : (u.1 % 8 / 4) % 2 = u.1 % 8 / 4 := by omega
  have h2v : (v.1 / 8 / 4) % 2 = v.1 / 8 / 4 := by omega
  have h2vz : (v.1 % 8 / 4) % 2 = v.1 % 8 / 4 := by omega
  have hm0 : (pauli1Mul tu.1 tv.1).1.1 % 2 = s0 % 2 := by
    simpa [s0, tu, tv, pauliIdxToTriple, pauliXBit_bit2, pauliZBit_bit2] using pauli1Mul_phase_mod2 tu.1 tv.1
  have hm1 : (pauli1Mul tu.2.1 tv.2.1).1.1 % 2 = s1 % 2 := by
    simpa [s1, tu, tv, pauliIdxToTriple, pauliXBit_bit2, pauliZBit_bit2] using pauli1Mul_phase_mod2 tu.2.1 tv.2.1
  have hm2 : (pauli1Mul tu.2.2 tv.2.2).1.1 % 2 = s2 % 2 := by
    simpa [s2, tu, tv, pauliIdxToTriple, pauliXBit_bit2, pauliZBit_bit2, h2u, h2z, h2v, h2vz] using pauli1Mul_phase_mod2 tu.2.2 tv.2.2
  have hsum_eq :
      (u.1 / 8 % 2) * (v.1 % 8 % 2) + (u.1 / 8 / 2 % 2) * (v.1 % 8 / 2 % 2) + (u.1 / 8 / 4) * (v.1 % 8 / 4) +
      (u.1 % 8 % 2) * (v.1 / 8 % 2) + (u.1 % 8 / 2 % 2) * (v.1 / 8 / 2 % 2) + (u.1 % 8 / 4) * (v.1 / 8 / 4) =
      s0 + s1 + s2 := by simp only [s0, s1, s2]; ring
  unfold sympIP at h
  simp only [beq_eq_false_iff_ne, ne_eq] at h
  rw [hsum_eq] at h
  unfold pauliPhase
  exact phase_even_arith _ _ _ s0 s1 s2 hm0 hm1 hm2 h

lemma pauli64_comm_iff (u v : Fin 64) :
    pauli64 u * pauli64 v = pauli64 v * pauli64 u ↔ sympIP u v = false := by
  rw [pauli64_mul_eq, pauli64_mul_eq, pauliXor_comm u v]
  constructor
  · intro heq
    have htr := congr_arg (fun M => (M * pauli64 (pauliXor v u)).trace) heq
    simp only [Matrix.smul_mul, Matrix.trace_smul, pauli64_mul_trace, ↓reduceIte, smul_eq_mul] at htr
    have hph : iPow (pauliPhase u v) = iPow (pauliPhase v u) := mul_right_cancel₀ (by norm_num) htr
    have hi : pauliPhase u v = pauliPhase v u := by
      generalize pauliPhase u v = a at hph
      generalize pauliPhase v u = b at hph
      fin_cases a <;> fin_cases b
      all_goals try rfl
      all_goals
        simp only [iPow] at hph
        first | (have hre := congr_arg Complex.re hph; norm_num [Complex.I] at hre; done)
              | (have him := congr_arg Complex.im hph; norm_num [Complex.I] at him)
    exact (pauliPhase_comm_iff u v).mp hi
  · intro h
    rw [(pauliPhase_comm_iff u v).mpr h]

def commSign (u v : Fin 64) : Int :=
  if (pauliPhase u v).1 == 0 then 1 else -1

lemma commSign_pm (u v : Fin 64) : commSign u v = 1 ∨ commSign u v = -1 := by
  unfold commSign; split_ifs <;> simp

lemma iPow_eq_commSign (u v : Fin 64) (h : sympIP u v = false) :
    iPow (pauliPhase u v) = (commSign u v : ℂ) := by
  rcases pauliPhase_even_of_comm u v h with h0 | h2
  · have hp : pauliPhase u v = 0 := Fin.ext h0
    simp [commSign, hp, iPow]
  · have hp : pauliPhase u v = 2 := Fin.ext h2
    simp [commSign, hp, iPow]

def boolSign (b : Bool) : Int := if b then 1 else -1

lemma boolSign_pm (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp [boolSign]

lemma boolSign_cast (b : Bool) : (boolSign b : ℂ) = if b then 1 else -1 := by
  cases b <;> simp [boolSign]

def tripleProdIdx (g₁ g₂ g₃ : Fin 64) (e : Fin 8) : Fin 64 :=
  let a := if e.1 % 2 == 1 then g₁ else 0
  let b := if (e.1 / 2) % 2 == 1 then g₂ else 0
  let c := if e.1 / 4 == 1 then g₃ else 0
  pauliXor (pauliXor a b) c

def tripleProdBaseSign (g₁ g₂ g₃ : Fin 64) (e : Fin 8) : Int :=
  let a := if e.1 % 2 == 1 then g₁ else 0
  let b := if (e.1 / 2) % 2 == 1 then g₂ else 0
  let c := if e.1 / 4 == 1 then g₃ else 0
  commSign a b * commSign (pauliXor a b) c

def tripleProdSign (s₁ s₂ s₃ : Bool) (g₁ g₂ g₃ : Fin 64) (e : Fin 8) : Int :=
  let f1 := if e.1 % 2 == 1 then boolSign s₁ else 1
  let f2 := if (e.1 / 2) % 2 == 1 then boolSign s₂ else 1
  let f3 := if e.1 / 4 == 1 then boolSign s₃ else 1
  f1 * f2 * f3 * tripleProdBaseSign g₁ g₂ g₃ e

lemma tripleProdIdx_zero (g₁ g₂ g₃ : Fin 64) : tripleProdIdx g₁ g₂ g₃ 0 = 0 := by
  simp [tripleProdIdx, pauliXor_self]

lemma tripleProdSign_zero (s₁ s₂ s₃ : Bool) (g₁ g₂ g₃ : Fin 64) :
    tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ 0 = 1 := by
  simp [tripleProdSign, tripleProdBaseSign, commSign, pauliPhase, pauliIdxToTriple,
    bit2ToPauli, pauli1Mul, pauliXor_self]

lemma tripleProdBaseSign_pm (g₁ g₂ g₃ : Fin 64) (e : Fin 8) :
    tripleProdBaseSign g₁ g₂ g₃ e = 1 ∨ tripleProdBaseSign g₁ g₂ g₃ e = -1 := by
  unfold tripleProdBaseSign
  dsimp only
  rcases commSign_pm (if e.1 % 2 == 1 then g₁ else 0) (if (e.1 / 2) % 2 == 1 then g₂ else 0) with h1 | h1 <;>
  rcases commSign_pm (pauliXor (if e.1 % 2 == 1 then g₁ else 0) (if (e.1 / 2) % 2 == 1 then g₂ else 0)) (if e.1 / 4 == 1 then g₃ else 0) with h2 | h2 <;>
  rw [h1, h2] <;> decide

lemma tripleProdSign_pm (s₁ s₂ s₃ : Bool) (g₁ g₂ g₃ : Fin 64) (e : Fin 8) :
    tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e = 1 ∨ tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e = -1 := by
  unfold tripleProdSign
  dsimp only
  have h1 : (if e.1 % 2 == 1 then boolSign s₁ else 1) = 1 ∨ (if e.1 % 2 == 1 then boolSign s₁ else 1) = -1 := by
    split_ifs; exact boolSign_pm s₁; exact Or.inl rfl
  have h2 : (if (e.1 / 2) % 2 == 1 then boolSign s₂ else 1) = 1 ∨ (if (e.1 / 2) % 2 == 1 then boolSign s₂ else 1) = -1 := by
    split_ifs; exact boolSign_pm s₂; exact Or.inl rfl
  have h3 : (if e.1 / 4 == 1 then boolSign s₃ else 1) = 1 ∨ (if e.1 / 4 == 1 then boolSign s₃ else 1) = -1 := by
    split_ifs; exact boolSign_pm s₃; exact Or.inl rfl
  have h4 := tripleProdBaseSign_pm g₁ g₂ g₃ e
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
    rw [h1, h2, h3, h4] <;> decide

lemma pauliXor_rearr6 (x1 y1 z1 x2 y2 z2 : Fin 64) :
    pauliXor (pauliXor (pauliXor x1 y1) z1) (pauliXor (pauliXor x2 y2) z2) =
    pauliXor (pauliXor (pauliXor x1 x2) (pauliXor y1 y2)) (pauliXor z1 z2) := by
  have hlc : ∀ a b c : Fin 64, pauliXor a (pauliXor b c) = pauliXor b (pauliXor a c) := fun a b c => by
    rw [← pauliXor_assoc, pauliXor_comm a b, pauliXor_assoc]
  calc
    pauliXor (pauliXor (pauliXor x1 y1) z1) (pauliXor (pauliXor x2 y2) z2)
      = pauliXor (pauliXor x1 y1) (pauliXor z1 (pauliXor (pauliXor x2 y2) z2)) := by rw [pauliXor_assoc]
    _ = pauliXor (pauliXor x1 y1) (pauliXor (pauliXor x2 y2) (pauliXor z1 z2)) := by rw [hlc z1 (pauliXor x2 y2) z2]
    _ = pauliXor (pauliXor (pauliXor x1 y1) (pauliXor x2 y2)) (pauliXor z1 z2) := by rw [← pauliXor_assoc]
    _ = pauliXor (pauliXor x1 (pauliXor y1 (pauliXor x2 y2))) (pauliXor z1 z2) := by rw [pauliXor_assoc x1 y1]
    _ = pauliXor (pauliXor x1 (pauliXor x2 (pauliXor y1 y2))) (pauliXor z1 z2) := by rw [hlc y1 x2 y2]
    _ = pauliXor (pauliXor (pauliXor x1 x2) (pauliXor y1 y2)) (pauliXor z1 z2) := by rw [← pauliXor_assoc x1 x2]

lemma pauliXor_bit_ite (g : Fin 64) (p q : ℕ) :
    pauliXor (if p % 2 == 1 then g else 0) (if q % 2 == 1 then g else 0) =
    if ((p + q) % 2 == 1) then g else 0 := by
  have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · have hsum : (p + q) % 2 = 0 := by omega
    simp [hp, hq, hsum, pauliXor_self]
  · have hsum : (p + q) % 2 = 1 := by omega
    simp [hp, hq, hsum, pauliXor_zero_left]
  · have hsum : (p + q) % 2 = 1 := by omega
    simp [hp, hq, hsum, pauliXor_zero_right]
  · have hsum : (p + q) % 2 = 0 := by omega
    simp [hp, hq, hsum, pauliXor_self]

lemma tripleProdIdx_xor (g₁ g₂ g₃ : Fin 64) (a b : Fin 8) :
    tripleProdIdx g₁ g₂ g₃ (xor3 a b) = pauliXor (tripleProdIdx g₁ g₂ g₃ a) (tripleProdIdx g₁ g₂ g₃ b) := by
  have ha2 : a.1 / 4 = (a.1 / 4) % 2 := by have := a.2; omega
  have hb2' : b.1 / 4 = (b.1 / 4) % 2 := by have := b.2; omega
  unfold tripleProdIdx
  rw [pauliXor_rearr6]
  have hbits := xor3Nat_bits a.1 b.1
  have hb0 : (xor3 a b).1 % 2 = (a.1 + b.1) % 2 := hbits.1
  have hb1 : ((xor3 a b).1 / 2) % 2 = (a.1 / 2 + b.1 / 2) % 2 := hbits.2.1
  have hb2 : (xor3 a b).1 / 4 = (a.1 / 4 + b.1 / 4) % 2 := hbits.2.2.1
  rw [hb0, hb1, hb2, ← pauliXor_bit_ite g₁ a.1 b.1, ← pauliXor_bit_ite g₂ (a.1 / 2) (b.1 / 2)]
  have h3 := pauliXor_bit_ite g₃ (a.1 / 4) (b.1 / 4)
  rw [← ha2, ← hb2'] at h3
  rw [h3]

lemma sympIP_zero_left (v : Fin 64) : sympIP 0 v = false := by
  unfold sympIP; simp

lemma sympIP_zero_right (u : Fin 64) : sympIP u 0 = false := by
  unfold sympIP; simp

lemma sympIP_xor_left (u v w : Fin 64) (h1 : sympIP u w = false) (h2 : sympIP v w = false) :
    sympIP (pauliXor u v) w = false := by
  rw [← pauli64_comm_iff] at h1 h2 ⊢
  have hprod : (pauli64 u * pauli64 v) * pauli64 w = pauli64 w * (pauli64 u * pauli64 v) := by
    rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  rw [pauli64_mul_eq, Matrix.smul_mul, Matrix.mul_smul] at hprod
  have hnz : iPow (pauliPhase u v) ≠ 0 := by
    generalize pauliPhase u v = p; fin_cases p <;> simp [iPow]
  exact smul_right_injective _ hnz hprod

lemma expand_triple_stabilizer (s₁ s₂ s₃ : Bool) (g₁ g₂ g₃ : Fin 64)
    (h12 : sympIP g₁ g₂ = false) (h13 : sympIP g₁ g₃ = false) (h23 : sympIP g₂ g₃ = false) :
    let m1 := (boolSign s₁ : ℂ) • pauli64 g₁
    let m2 := (boolSign s₂ : ℂ) • pauli64 g₂
    let m3 := (boolSign s₃ : ℂ) • pauli64 g₃
    (1 + m1) * (1 + m2) * (1 + m3) =
      ∑ e : Fin 8, (tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e : ℂ) • pauli64 (tripleProdIdx g₁ g₂ g₃ e) := by
  intro m1 m2 m3
  have hexp : (1 + m1) * (1 + m2) * (1 + m3) =
      1 + m1 + m2 + m1 * m2 + m3 + m1 * m3 + m2 * m3 + m1 * m2 * m3 := by
    simp only [add_mul, mul_add, one_mul, mul_one, add_assoc]
  rw [hexp, Fin.sum_univ_eight]
  have hterm : ∀ (e : Fin 8),
      (if e.1 % 2 == 1 then m1 else 1) * (if (e.1 / 2) % 2 == 1 then m2 else 1) *
        (if e.1 / 4 == 1 then m3 else 1) =
      (tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e : ℂ) • pauli64 (tripleProdIdx g₁ g₂ g₃ e) := by
    intro e
    set a : Fin 64 := if e.1 % 2 == 1 then g₁ else 0
    set b : Fin 64 := if (e.1 / 2) % 2 == 1 then g₂ else 0
    set c : Fin 64 := if e.1 / 4 == 1 then g₃ else 0
    set f1 : Int := if e.1 % 2 == 1 then boolSign s₁ else 1
    set f2 : Int := if (e.1 / 2) % 2 == 1 then boolSign s₂ else 1
    set f3 : Int := if e.1 / 4 == 1 then boolSign s₃ else 1
    have h1 : (if e.1 % 2 == 1 then m1 else 1) = (f1 : ℂ) • pauli64 a := by
      by_cases hc : (e.1 % 2 == 1) = true <;> simp [hc, a, f1, m1, pauli64_zero]
    have h2 : (if (e.1 / 2) % 2 == 1 then m2 else 1) = (f2 : ℂ) • pauli64 b := by
      by_cases hc : ((e.1 / 2) % 2 == 1) = true <;> simp [hc, b, f2, m2, pauli64_zero]
    have h3 : (if e.1 / 4 == 1 then m3 else 1) = (f3 : ℂ) • pauli64 c := by
      by_cases hc : (e.1 / 4 == 1) = true <;> simp [hc, c, f3, m3, pauli64_zero]
    have hab : sympIP a b = false := by
      by_cases hA : (e.1 % 2 == 1) = true <;> by_cases hB : ((e.1 / 2) % 2 == 1) = true <;>
        simp [a, b, hA, hB, sympIP_zero_left, sympIP_zero_right, h12]
    have hac : sympIP a c = false := by
      by_cases hA : (e.1 % 2 == 1) = true <;> by_cases hC : (e.1 / 4 == 1) = true <;>
        simp [a, c, hA, hC, sympIP_zero_left, sympIP_zero_right, h13]
    have hbc : sympIP b c = false := by
      by_cases hB : ((e.1 / 2) % 2 == 1) = true <;> by_cases hC : (e.1 / 4 == 1) = true <;>
        simp [b, c, hB, hC, sympIP_zero_left, sympIP_zero_right, h23]
    have habc : sympIP (pauliXor a b) c = false := sympIP_xor_left a b c hac hbc
    rw [h1, h2, h3]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli64_mul_eq,
      iPow_eq_commSign a b hab, iPow_eq_commSign (pauliXor a b) c habc]
    simp only [tripleProdSign, tripleProdBaseSign, tripleProdIdx, a, b, c, f1, f2, f3]
    congr 1; push_cast; ring
  have h0 : 1 = (tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ 0 : ℂ) • pauli64 (tripleProdIdx g₁ g₂ g₃ 0) := by
    simpa [mul_one, one_mul] using hterm 0
  have h1 : m1 = (tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ 1 : ℂ) • pauli64 (tripleProdIdx g₁ g₂ g₃ 1) := by
    simpa [mul_one, one_mul] using hterm 1
  have h2 : m2 = (tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ 2 : ℂ) • pauli64 (tripleProdIdx g₁ g₂ g₃ 2) := by
    simpa [mul_one, one_mul] using hterm 2
  have h3 : m1 * m2 = (tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ 3 : ℂ) • pauli64 (tripleProdIdx g₁ g₂ g₃ 3) := by
    simpa [mul_one, one_mul] using hterm 3
  have h4 : m3 = (tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ 4 : ℂ) • pauli64 (tripleProdIdx g₁ g₂ g₃ 4) := by
    simpa [mul_one, one_mul] using hterm 4
  have h5 : m1 * m3 = (tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ 5 : ℂ) • pauli64 (tripleProdIdx g₁ g₂ g₃ 5) := by
    simpa [mul_one, one_mul] using hterm 5
  have h6 : m2 * m3 = (tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ 6 : ℂ) • pauli64 (tripleProdIdx g₁ g₂ g₃ 6) := by
    simpa [mul_one, one_mul] using hterm 6
  have h7 : m1 * m2 * m3 = (tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ 7 : ℂ) • pauli64 (tripleProdIdx g₁ g₂ g₃ 7) := by
    simpa [mul_one, one_mul] using hterm 7
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]

end Stab3Purity
