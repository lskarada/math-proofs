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

/-! # Pure-Kernel Binary-Split Checker, 3-Qubit Pauli Algebra, 1,080 Stabilizer States & Sharpness -/

/-- 100% structurally recursive binary-tree range checker over `[lo, hi)` when `hi ≤ lo + 2^d`
(ZERO `WellFounded.fix` — instant in Lean 4 and all 6 independent kernels!). -/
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

def lagGensTree : Tree8 (ℕ × ℕ × ℕ) := Tree8.node (Tree8.node (Tree8.node (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((7, 24, 43))) (Tree8.leaf ((15, 17, 37))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((1, 16, 36))) (Tree8.leaf ((8, 16, 36))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((2, 4, 9))) (Tree8.leaf ((9, 16, 36))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((2, 12, 37))) (Tree8.leaf ((10, 17, 36))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((3, 24, 36))) (Tree8.leaf ((11, 17, 36))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((4, 8, 18))) (Tree8.leaf ((12, 16, 37))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((5, 16, 41))) (Tree8.leaf ((13, 16, 37))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((6, 8, 50))) (Tree8.leaf ((14, 17, 37))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))))) (Tree8.node (Tree8.node (Tree8.leaf ((1, 2, 32))) (Tree8.leaf ((7, 25, 41))) (Tree8.leaf ((15, 19, 33))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((1, 18, 32))) (Tree8.leaf ((8, 18, 32))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((2, 5, 40))) (Tree8.leaf ((9, 18, 32))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((2, 13, 33))) (Tree8.leaf ((10, 19, 32))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((3, 25, 32))) (Tree8.leaf ((11, 19, 32))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((4, 9, 16))) (Tree8.leaf ((12, 18, 33))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((5, 17, 42))) (Tree8.leaf ((13, 18, 33))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((6, 9, 48))) (Tree8.leaf ((14, 19, 33))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))))) (Tree8.node (Tree8.node (Tree8.leaf ((1, 2, 36))) (Tree8.leaf ((7, 25, 42))) (Tree8.leaf ((15, 19, 37))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((1, 18, 36))) (Tree8.leaf ((8, 18, 36))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((2, 5, 41))) (Tree8.leaf ((9, 18, 36))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((2, 13, 37))) (Tree8.leaf ((10, 19, 36))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((3, 25, 36))) (Tree8.leaf ((11, 19, 36))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((4, 9, 18))) (Tree8.leaf ((12, 18, 37))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((5, 17, 43))) (Tree8.leaf ((13, 18, 37))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((6, 9, 50))) (Tree8.leaf ((14, 19, 37))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))))) (Tree8.node (Tree8.node (Tree8.leaf ((1, 4, 16))) (Tree8.leaf ((7, 26, 40))) (Tree8.leaf ((15, 21, 35))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((1, 20, 34))) (Tree8.leaf ((8, 20, 34))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((2, 8, 32))) (Tree8.leaf ((9, 20, 34))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((3, 4, 24))) (Tree8.leaf ((10, 21, 34))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((3, 28, 33))) (Tree8.leaf ((11, 21, 34))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((4, 10, 17))) (Tree8.leaf ((12, 20, 35))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((5, 18, 40))) (Tree8.leaf ((13, 20, 35))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((6, 10, 49))) (Tree8.leaf ((14, 21, 35))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))))) (Tree8.node (Tree8.node (Tree8.leaf ((1, 4, 18))) (Tree8.leaf ((7, 26, 43))) (Tree8.leaf ((15, 21, 39))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((1, 20, 38))) (Tree8.leaf ((8, 20, 38))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((2, 8, 36))) (Tree8.leaf ((9, 20, 38))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((3, 4, 25))) (Tree8.leaf ((10, 21, 38))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((3, 28, 37))) (Tree8.leaf ((11, 21, 38))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((4, 10, 19))) (Tree8.leaf ((12, 20, 39))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((5, 18, 41))) (Tree8.leaf ((13, 20, 39))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((6, 10, 51))) (Tree8.leaf ((14, 21, 39))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))))) (Tree8.node (Tree8.node (Tree8.leaf ((1, 6, 48))) (Tree8.leaf ((7, 27, 41))) (Tree8.leaf ((15, 23, 35))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((1, 22, 34))) (Tree8.leaf ((8, 22, 34))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((2, 9, 32))) (Tree8.leaf ((9, 22, 34))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((3, 5, 56))) (Tree8.leaf ((10, 23, 34))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((3, 29, 33))) (Tree8.leaf ((11, 23, 34))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((4, 11, 17))) (Tree8.leaf ((12, 22, 35))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((5, 19, 42))) (Tree8.leaf ((13, 22, 35))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((6, 11, 49))) (Tree8.leaf ((14, 23, 35))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))))) (Tree8.node (Tree8.node (Tree8.leaf ((1, 6, 50))) (Tree8.leaf ((7, 27, 42))) (Tree8.leaf ((15, 23, 39))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((1, 22, 38))) (Tree8.leaf ((8, 22, 38))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((2, 9, 36))) (Tree8.leaf ((9, 22, 38))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((3, 5, 57))) (Tree8.leaf ((10, 23, 38))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((3, 29, 37))) (Tree8.leaf ((11, 23, 38))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((4, 11, 19))) (Tree8.leaf ((12, 22, 39))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((5, 19, 43))) (Tree8.leaf ((13, 22, 39))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((6, 11, 51))) (Tree8.leaf ((14, 23, 39))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))))) (Tree8.node (Tree8.node (Tree8.leaf ((1, 16, 32))) (Tree8.leaf ((8, 16, 32))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((2, 4, 8))) (Tree8.leaf ((9, 16, 32))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((2, 12, 33))) (Tree8.leaf ((10, 17, 32))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((3, 24, 32))) (Tree8.leaf ((11, 17, 32))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((4, 8, 16))) (Tree8.leaf ((12, 16, 33))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((5, 16, 40))) (Tree8.leaf ((13, 16, 33))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((6, 8, 48))) (Tree8.leaf ((14, 17, 33))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))) (Tree8.node (Tree8.leaf ((7, 24, 40))) (Tree8.leaf ((15, 17, 33))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4))) (Tree8.leaf ((1, 2, 4)))))

def lagGens (L : Fin 135) : Fin 64 × Fin 64 × Fin 64 :=
  let t := lagGensTree.get L.1
  (⟨t.1 % 64, Nat.mod_lt _ (by decide)⟩,
   ⟨t.2.1 % 64, Nat.mod_lt _ (by decide)⟩,
   ⟨t.2.2 % 64, Nat.mod_lt _ (by decide)⟩)

def isValidLagTriple (g₁ g₂ g₃ : Fin 64) : Bool :=
  !sympIP g₁ g₂ && !sympIP g₁ g₃ && !sympIP g₂ g₃ &&
  (g₁.1 != 0) && (g₂.1 != 0) && (g₃.1 != 0) &&
  (g₁ != g₂) && (g₁ != g₃) && (g₂ != g₃) && (g₃ != pauliXor g₁ g₂)

lemma lagGens_valid : ∀ L : Fin 135,
    isValidLagTriple (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 = true :=
  forall_fin_of_allRange 8 (by decide) _ (by rfl)

lemma tripleProdIdx_injective_of_valid {g₁ g₂ g₃ : Fin 64}
    (hv : isValidLagTriple g₁ g₂ g₃ = true) :
    Function.Injective (tripleProdIdx g₁ g₂ g₃) := by
  have hzero : ∀ e : Fin 8, tripleProdIdx g₁ g₂ g₃ e = 0 → e = 0 := by
    intro e he
    simp only [isValidLagTriple, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h1⟩, h2⟩, h3⟩, h12⟩, h13⟩, h23⟩, h123⟩
    fin_cases e
    · rfl
    · simp [tripleProdIdx, pauliXor_zero_right] at he
      exact absurd (congr_arg Fin.val he) h1
    · simp [tripleProdIdx, pauliXor_zero_left, pauliXor_zero_right] at he
      exact absurd (congr_arg Fin.val he) h2
    · simp [tripleProdIdx, pauliXor_zero_right] at he
      exact absurd ((pauliXor_eq_zero_iff g₁ g₂).mp he) h12
    · simp [tripleProdIdx, pauliXor_zero_left, pauliXor_zero_right] at he
      exact absurd (congr_arg Fin.val he) h3
    · simp [tripleProdIdx, pauliXor_zero_right] at he
      exact absurd ((pauliXor_eq_zero_iff g₁ g₃).mp he) h13
    · simp [tripleProdIdx, pauliXor_zero_left] at he
      exact absurd ((pauliXor_eq_zero_iff g₂ g₃).mp he) h23
    · simp [tripleProdIdx] at he
      exact absurd ((pauliXor_eq_zero_iff (pauliXor g₁ g₂) g₃).mp he).symm h123
  intro e1 e2 heq
  have hd : tripleProdIdx g₁ g₂ g₃ (xor3 e1 e2) = 0 := by
    rw [tripleProdIdx_xor, heq, pauliXor_self]
  exact (xor3_eq_zero_iff e1 e2).mp (hzero _ hd)

def stabVertInt (L : Fin 135) (j : Fin 8) (a : Fin 63) : Int :=
  let t := lagGens L
  let s1 := (j.1 % 2) == 0
  let s2 := ((j.1 / 2) % 2) == 0
  let s3 := (j.1 / 4) == 0
  ∑ e : Fin 8, if tripleProdIdx t.1 t.2.1 t.2.2 e == a.succ then tripleProdSign s1 s2 s3 t.1 t.2.1 t.2.2 e else 0

def stabBasis (L : Fin 135) (j : Fin 8) : Fin 1080 :=
  ⟨8 * L.1 + j.1, by omega⟩

def stabVerts (k : Fin 1080) (a : Fin 63) : ℝ :=
  (stabVertInt ⟨k.1 / 8, by omega⟩ ⟨k.1 % 8, by omega⟩ a : ℝ)

lemma stabBasis_surj (k : Fin 1080) : ∃ L : Fin 135, ∃ j : Fin 8, stabBasis L j = k :=
  ⟨⟨k.1 / 8, by omega⟩, ⟨k.1 % 8, by omega⟩, Fin.ext (by dsimp [stabBasis]; omega)⟩

lemma fromBloch_stabVerts_mem (k : Fin 1080) :
    fromBloch (stabVerts k) ∈ StabilizerStates3 := by
  set L : Fin 135 := ⟨k.1 / 8, by omega⟩
  set j : Fin 8 := ⟨k.1 % 8, by omega⟩
  set t := lagGens L
  set s1 : Bool := (j.1 % 2) == 0
  set s2 : Bool := ((j.1 / 2) % 2) == 0
  set s3 : Bool := (j.1 / 4) == 0
  have hv := lagGens_valid L
  have hv' := hv
  simp only [isValidLagTriple, Bool.and_eq_true, Bool.not_eq_true'] at hv'
  have h12 : sympIP t.1 t.2.1 = false := hv'.1.1.1.1.1.1.1.1.1
  have h13 : sympIP t.1 t.2.2 = false := hv'.1.1.1.1.1.1.1.1.2
  have h23 : sympIP t.2.1 t.2.2 = false := hv'.1.1.1.1.1.1.1.2
  have hinj := tripleProdIdx_injective_of_valid hv
  set p1 := pauliIdxToTriple t.1
  set p2 := pauliIdxToTriple t.2.1
  set p3 := pauliIdxToTriple t.2.2
  refine ⟨s1, s2, s3, p1.1, p1.2.1, p1.2.2, p2.1, p2.2.1, p2.2.2, p3.1, p3.2.1, p3.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [signedPauli3, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hc : pauli3 p1.1 p1.2.1 p1.2.2 * pauli3 p2.1 p2.2.1 p2.2.2 =
        pauli3 p2.1 p2.2.1 p2.2.2 * pauli3 p1.1 p1.2.1 p1.2.2 := (pauli64_comm_iff t.1 t.2.1).mpr h12
    rw [hc, mul_comm]
  · simp only [signedPauli3, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hc : pauli3 p1.1 p1.2.1 p1.2.2 * pauli3 p3.1 p3.2.1 p3.2.2 =
        pauli3 p3.1 p3.2.1 p3.2.2 * pauli3 p1.1 p1.2.1 p1.2.2 := (pauli64_comm_iff t.1 t.2.2).mpr h13
    rw [hc, mul_comm]
  · simp only [signedPauli3, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hc : pauli3 p2.1 p2.2.1 p2.2.2 * pauli3 p3.1 p3.2.1 p3.2.2 =
        pauli3 p3.1 p3.2.1 p3.2.2 * pauli3 p2.1 p2.2.1 p2.2.2 := (pauli64_comm_iff t.2.1 t.2.2).mpr h23
    rw [hc, mul_comm]
  · have hsp1 : signedPauli3 s1 p1.1 p1.2.1 p1.2.2 = (boolSign s1 : ℂ) • pauli64 t.1 := by
      simp [signedPauli3, boolSign_cast, pauli64, p1]
    have hsp2 : signedPauli3 s2 p2.1 p2.2.1 p2.2.2 = (boolSign s2 : ℂ) • pauli64 t.2.1 := by
      simp [signedPauli3, boolSign_cast, pauli64, p2]
    have hsp3 : signedPauli3 s3 p3.1 p3.2.1 p3.2.2 = (boolSign s3 : ℂ) • pauli64 t.2.2 := by
      simp [signedPauli3, boolSign_cast, pauli64, p3]
    rw [hsp1, hsp2, hsp3, expand_triple_stabilizer s1 s2 s3 t.1 t.2.1 t.2.2 h12 h13 h23]
    unfold fromBloch
    congr 1
    conv_rhs => rw [Fin.sum_univ_succ]
    have h0_idx : tripleProdIdx t.1 t.2.1 t.2.2 0 = 0 := tripleProdIdx_zero _ _ _
    have h0_sgn : tripleProdSign s1 s2 s3 t.1 t.2.1 t.2.2 0 = 1 := tripleProdSign_zero _ _ _ _ _ _
    rw [h0_idx, h0_sgn, pauli64_zero, Int.cast_one, one_smul]
    congr 1
    have hsum : (∑ a : Fin 63, (stabVerts k a : ℂ) • pauli64 a.succ) =
        ∑ e : Fin 7, (tripleProdSign s1 s2 s3 t.1 t.2.1 t.2.2 e.succ : ℂ) • pauli64 (tripleProdIdx t.1 t.2.1 t.2.2 e.succ) := by
      simp only [stabVerts, stabVertInt, Int.cast_sum, Complex.ofReal_sum, Complex.ofReal_intCast, Finset.sum_smul]
      rw [Finset.sum_comm, Fin.sum_univ_succ]
      have hzero_term : (∑ a : Fin 63,
          ((if tripleProdIdx t.1 t.2.1 t.2.2 0 == a.succ then tripleProdSign s1 s2 s3 t.1 t.2.1 t.2.2 0 else 0 : Int) : ℂ) • pauli64 a.succ) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne : (tripleProdIdx t.1 t.2.1 t.2.2 0 == a.succ) = false := by
          simp [h0_idx, beq_false_of_ne (Fin.succ_ne_zero a).symm]
        simp [hne]
      rw [hzero_term, zero_add]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hne0 : tripleProdIdx t.1 t.2.1 t.2.2 e.succ ≠ 0 := by
        intro h; have := hinj (h.trans h0_idx.symm); exact Fin.succ_ne_zero e this
      let a0 : Fin 63 := (tripleProdIdx t.1 t.2.1 t.2.2 e.succ).pred hne0
      have ha0 : a0.succ = tripleProdIdx t.1 t.2.1 t.2.2 e.succ := Fin.succ_pred _ _
      rw [Finset.sum_eq_single a0]
      · change ((if tripleProdIdx t.1 t.2.1 t.2.2 e.succ == a0.succ then
          tripleProdSign s1 s2 s3 t.1 t.2.1 t.2.2 e.succ else 0 : Int) : ℂ) • pauli64 a0.succ = _
        simp [ha0]
      · intro b _ hba
        have hneq : tripleProdIdx t.1 t.2.1 t.2.2 e.succ ≠ b.succ := by
          rw [← ha0]; intro h; exact hba (Fin.succ_inj.mp h).symm
        change ((if tripleProdIdx t.1 t.2.1 t.2.2 e.succ == b.succ then
          tripleProdSign s1 s2 s3 t.1 t.2.1 t.2.2 e.succ else 0 : Int) : ℂ) • pauli64 b.succ = 0
        simp [beq_false_of_ne hneq]
      · intro h; exact absurd (Finset.mem_univ a0) h
    exact hsum
  · exact fromBloch_trace (stabVerts k)

lemma stabBasis_sum_zero (L : Fin 135) (a : Fin 63) :
    ∑ j : Fin 8, stabVerts (stabBasis L j) a = 0 := by
  have hcast : ∀ j : Fin 8, stabVerts (stabBasis L j) a = (stabVertInt L j a : ℝ) := by
    intro j; unfold stabVerts
    have hL : (⟨(stabBasis L j).1 / 8, by omega⟩ : Fin 135) = L := Fin.ext (by dsimp [stabBasis]; omega)
    have hj : (⟨(stabBasis L j).1 % 8, by omega⟩ : Fin 8) = j := Fin.ext (by dsimp [stabBasis]; omega)
    rw [hL, hj]
  simp_rw [hcast]
  norm_cast
  unfold stabVertInt
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases he0 : e = 0
  · subst he0
    have hne : (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 0 == a.succ) = false := by
      rw [tripleProdIdx_zero]; exact beq_false_of_ne (Fin.succ_ne_zero a).symm
    simp [hne]
  · by_cases hmatch : (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e == a.succ) = true
    · simp only [hmatch, ↓reduceIte, tripleProdSign]
      rw [← Finset.sum_mul]
      have hs0 : (∑ j : Fin 8,
          (if e.1 % 2 == 1 then boolSign ((j.1 % 2) == 0) else 1) *
          (if (e.1 / 2) % 2 == 1 then boolSign (((j.1 / 2) % 2) == 0) else 1) *
          (if e.1 / 4 == 1 then boolSign ((j.1 / 4) == 0) else 1)) = 0 := by
        rw [Fin.sum_univ_eight]
        fin_cases e
        · exact absurd rfl he0
        all_goals decide
      rw [hs0, zero_mul]
    · simp [hmatch]

lemma stabVerts_overlap_sum_zero (x : Fin 63 → ℝ) :
    ∑ k : Fin 1080, ∑ a : Fin 63, x a * stabVerts k a = 0 := by
  let e : Fin 135 × Fin 8 ≃ Fin 1080 :=
    { toFun := fun p => stabBasis p.1 p.2
      invFun := fun k => (⟨k.1 / 8, by omega⟩, ⟨k.1 % 8, by omega⟩)
      left_inv := fun ⟨L, j⟩ => Prod.ext (Fin.ext (by dsimp [stabBasis]; omega)) (Fin.ext (by dsimp [stabBasis]; omega))
      right_inv := fun k => Fin.ext (by dsimp [stabBasis]; omega) }
  have heq : (∑ k : Fin 1080, ∑ a : Fin 63, x a * stabVerts k a) =
      ∑ L : Fin 135, ∑ j : Fin 8, ∑ a : Fin 63, x a * stabVerts (stabBasis L j) a := by
    rw [← Fintype.sum_prod_type (f := fun p : Fin 135 × Fin 8 => ∑ a : Fin 63, x a * stabVerts (stabBasis p.1 p.2) a)]
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [heq]
  refine Finset.sum_eq_zero fun L _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.mul_sum, stabBasis_sum_zero, mul_zero]

def lagContains (L : Fin 135) (a : Fin 63) : Bool :=
  let t := lagGens L
  let g12 := pauliXor t.1 t.2.1
  (t.1 == a.succ) || (t.2.1 == a.succ) || (g12 == a.succ) || (t.2.2 == a.succ) ||
  (pauliXor t.1 t.2.2 == a.succ) || (pauliXor t.2.1 t.2.2 == a.succ) || (pauliXor g12 t.2.2 == a.succ)

lemma lagContains_iff (L : Fin 135) (a : Fin 63) :
    lagContains L a = true ↔ ∃ e : Fin 7, tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ = a.succ := by
  set t := lagGens L
  have h1 : tripleProdIdx t.1 t.2.1 t.2.2 1 = t.1 := by simp [tripleProdIdx, pauliXor_zero_right]
  have h2 : tripleProdIdx t.1 t.2.1 t.2.2 2 = t.2.1 := by simp [tripleProdIdx, pauliXor_zero_left, pauliXor_zero_right]
  have h3 : tripleProdIdx t.1 t.2.1 t.2.2 3 = pauliXor t.1 t.2.1 := by simp [tripleProdIdx, pauliXor_zero_right]
  have h4 : tripleProdIdx t.1 t.2.1 t.2.2 4 = t.2.2 := by simp [tripleProdIdx, pauliXor_zero_left, pauliXor_zero_right]
  have h5 : tripleProdIdx t.1 t.2.1 t.2.2 5 = pauliXor t.1 t.2.2 := by simp [tripleProdIdx, pauliXor_zero_right]
  have h6 : tripleProdIdx t.1 t.2.1 t.2.2 6 = pauliXor t.2.1 t.2.2 := by simp [tripleProdIdx, pauliXor_zero_left]
  have h7 : tripleProdIdx t.1 t.2.1 t.2.2 7 = pauliXor (pauliXor t.1 t.2.1) t.2.2 := by simp [tripleProdIdx]
  unfold lagContains
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ((((((r | r) | r) | r) | r) | r) | r)
    · exact ⟨0, h1.trans r⟩
    · exact ⟨1, h2.trans r⟩
    · exact ⟨2, h3.trans r⟩
    · exact ⟨3, h4.trans r⟩
    · exact ⟨4, h5.trans r⟩
    · exact ⟨5, h6.trans r⟩
    · exact ⟨6, h7.trans r⟩
  · rintro ⟨e, he⟩
    fin_cases e
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1.symm.trans he))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h2.symm.trans he))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h3.symm.trans he)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (h4.symm.trans he))))
    · exact Or.inl (Or.inl (Or.inr (h5.symm.trans he)))
    · exact Or.inl (Or.inr (h6.symm.trans he))
    · exact Or.inr (h7.symm.trans he)

def countLagsContaining (a : Fin 63) : ℕ :=
  sumRangePow2 8 0 135 fun i => if hi : i < 135 then (if lagContains ⟨i, hi⟩ a then 1 else 0) else 0

lemma lagContains_count_aux : ∀ a : Fin 63, (countLagsContaining a == 15) = true :=
  forall_fin_of_allRange 6 (by decide) _ (by rfl)

lemma lagContains_count (a : Fin 63) :
    (Finset.univ.filter fun L : Fin 135 => lagContains L a = true).card = 15 := by
  have h1 := beq_iff_eq.mp (lagContains_count_aux a)
  have h2 : countLagsContaining a = ∑ L : Fin 135, if lagContains L a = true then 1 else 0 :=
    sumRangePow2_fin 8 (by decide) (fun L : Fin 135 => if lagContains L a = true then 1 else 0)
  rw [h2, Finset.sum_boole, Nat.cast_id] at h1
  exact h1

def walshProd (e1 e2 j : ℕ) : Int :=
  ((if e1 % 2 == 1 then boolSign ((j % 2) == 0) else 1) *
   (if (e1 / 2) % 2 == 1 then boolSign (((j / 2) % 2) == 0) else 1) *
   (if e1 / 4 == 1 then boolSign ((j / 4) == 0) else 1)) *
  ((if e2 % 2 == 1 then boolSign ((j % 2) == 0) else 1) *
   (if (e2 / 2) % 2 == 1 then boolSign (((j / 2) % 2) == 0) else 1) *
   (if e2 / 4 == 1 then boolSign ((j / 4) == 0) else 1))

lemma walshProd_sum (e1 e2 : Fin 8) :
    ∑ j : Fin 8, walshProd e1.1 e2.1 j.1 = if e1 = e2 then 8 else 0 := by
  rw [Fin.sum_univ_eight]
  have h64 : ∀ k : Fin 64,
      let a := k.1 / 8
      let b := k.1 % 8
      ((walshProd a b 0 + walshProd a b 1 + walshProd a b 2 + walshProd a b 3 +
        walshProd a b 4 + walshProd a b 5 + walshProd a b 6 + walshProd a b 7) ==
        if a == b then (8 : Int) else 0) = true :=
    forall_fin_of_allRange 6 (by decide) _ (by rfl)
  have hk := beq_iff_eq.mp (h64 ⟨8 * e1.1 + e2.1, by omega⟩)
  have h1 : (8 * e1.1 + e2.1) / 8 = e1.1 := by omega
  have h2 : (8 * e1.1 + e2.1) % 8 = e2.1 := by omega
  simp only [h1, h2] at hk
  have heq : (e1.1 == e2.1) = true ↔ e1 = e2 := by simp [Fin.ext_iff]
  by_cases h : e1 = e2
  · have hb : (e1.1 == e2.1) = true := heq.mpr h
    simpa [h, hb] using hk
  · have hb : (e1.1 == e2.1) = false := Bool.eq_false_iff.mpr (mt heq.mp h)
    simpa [h, hb] using hk

lemma stabBasis_gram_int (L : Fin 135) (a b : Fin 63) :
    ∑ j : Fin 8, stabVertInt L j a * stabVertInt L j b =
      if a = b ∧ lagContains L a = true then 8 else 0 := by
  have hv := lagGens_valid L
  have hinj := tripleProdIdx_injective_of_valid hv
  set t := lagGens L
  have hexp : ∀ j : Fin 8, stabVertInt L j a * stabVertInt L j b =
      ∑ e1 : Fin 8, ∑ e2 : Fin 8,
        (if tripleProdIdx t.1 t.2.1 t.2.2 e1 = a.succ ∧ tripleProdIdx t.1 t.2.1 t.2.2 e2 = b.succ then
          tripleProdSign ((j.1 % 2) == 0) (((j.1 / 2) % 2) == 0) ((j.1 / 4) == 0) t.1 t.2.1 t.2.2 e1 *
          tripleProdSign ((j.1 % 2) == 0) (((j.1 / 2) % 2) == 0) ((j.1 / 4) == 0) t.1 t.2.1 t.2.2 e2
        else 0) := by
    intro j
    unfold stabVertInt
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e2 _ => ?_
    simp only [beq_iff_eq, t]
    split_ifs <;> simp_all
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ e1 : Fin 8,
      (∑ j : Fin 8, ∑ e2 : Fin 8,
        if tripleProdIdx t.1 t.2.1 t.2.2 e1 = a.succ ∧ tripleProdIdx t.1 t.2.1 t.2.2 e2 = b.succ then
          tripleProdSign ((j.1 % 2) == 0) (((j.1 / 2) % 2) == 0) ((j.1 / 4) == 0) t.1 t.2.1 t.2.2 e1 *
          tripleProdSign ((j.1 % 2) == 0) (((j.1 / 2) % 2) == 0) ((j.1 / 4) == 0) t.1 t.2.1 t.2.2 e2
        else 0) =
      ∑ e2 : Fin 8, if tripleProdIdx t.1 t.2.1 t.2.2 e1 = a.succ ∧ tripleProdIdx t.1 t.2.1 t.2.2 e2 = b.succ then
        (if e1 = e2 then 8 else 0) else 0 := by
    intro e1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e2 _ => ?_
    by_cases hm : tripleProdIdx t.1 t.2.1 t.2.2 e1 = a.succ ∧ tripleProdIdx t.1 t.2.1 t.2.2 e2 = b.succ
    · simp only [hm.1, hm.2, true_and, ↓reduceIte, tripleProdSign]
      have hbase_sq : ∀ e : Fin 8, (tripleProdBaseSign t.1 t.2.1 t.2.2 e) ^ 2 = 1 := by
        intro e; rcases tripleProdBaseSign_pm t.1 t.2.1 t.2.2 e with h | h <;> simp [h]
      have hfac : ∀ j : Fin 8,
          ((if e1.1 % 2 == 1 then boolSign ((j.1 % 2) == 0) else 1) *
           (if (e1.1 / 2) % 2 == 1 then boolSign (((j.1 / 2) % 2) == 0) else 1) *
           (if e1.1 / 4 == 1 then boolSign ((j.1 / 4) == 0) else 1) * tripleProdBaseSign t.1 t.2.1 t.2.2 e1) *
          ((if e2.1 % 2 == 1 then boolSign ((j.1 % 2) == 0) else 1) *
           (if (e2.1 / 2) % 2 == 1 then boolSign (((j.1 / 2) % 2) == 0) else 1) *
           (if e2.1 / 4 == 1 then boolSign ((j.1 / 4) == 0) else 1) * tripleProdBaseSign t.1 t.2.1 t.2.2 e2) =
          walshProd e1.1 e2.1 j.1 *
          (tripleProdBaseSign t.1 t.2.1 t.2.2 e1 * tripleProdBaseSign t.1 t.2.1 t.2.2 e2) := by
        intro j; unfold walshProd; ring
      have hsum_eq : (∑ j : Fin 8,
          ((if e1.1 % 2 == 1 then boolSign ((j.1 % 2) == 0) else 1) *
           (if (e1.1 / 2) % 2 == 1 then boolSign (((j.1 / 2) % 2) == 0) else 1) *
           (if e1.1 / 4 == 1 then boolSign ((j.1 / 4) == 0) else 1) * tripleProdBaseSign t.1 t.2.1 t.2.2 e1) *
          ((if e2.1 % 2 == 1 then boolSign ((j.1 % 2) == 0) else 1) *
           (if (e2.1 / 2) % 2 == 1 then boolSign (((j.1 / 2) % 2) == 0) else 1) *
           (if e2.1 / 4 == 1 then boolSign ((j.1 / 4) == 0) else 1) * tripleProdBaseSign t.1 t.2.1 t.2.2 e2)) =
          (if e1 = e2 then 8 else 0) * (tripleProdBaseSign t.1 t.2.1 t.2.2 e1 * tripleProdBaseSign t.1 t.2.1 t.2.2 e2) := by
        simp_rw [hfac]
        rw [← Finset.sum_mul, walshProd_sum e1 e2]
      rw [hsum_eq]
      by_cases he : e1 = e2
      · subst he; have hb2 := hbase_sq e1; simp only [↓reduceIte]; nlinarith
      · simp [he]
    · simp [hm]
  simp_rw [hswap]
  have hdiag : (∑ e1 : Fin 8, ∑ e2 : Fin 8,
      if tripleProdIdx t.1 t.2.1 t.2.2 e1 = a.succ ∧ tripleProdIdx t.1 t.2.1 t.2.2 e2 = b.succ then
        (if e1 = e2 then (8 : Int) else 0) else 0) =
      ∑ e : Fin 8, if tripleProdIdx t.1 t.2.1 t.2.2 e = a.succ ∧ tripleProdIdx t.1 t.2.1 t.2.2 e = b.succ then 8 else 0 := by
    refine Finset.sum_congr rfl fun e1 _ => ?_
    rw [Finset.sum_eq_single e1]
    · simp
    · intro e2 _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ e1) h
  rw [hdiag]
  by_cases hab : a = b
  · subst hab
    simp only [true_and]
    by_cases hc : lagContains L a = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨e0, he0⟩ := (lagContains_iff L a).mp hc
      rw [Finset.sum_eq_single e0.succ]
      · simp [he0, t]
      · intro e _ hne
        have : tripleProdIdx t.1 t.2.1 t.2.2 e ≠ a.succ := fun h => hne (hinj (h.trans he0.symm))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ e0.succ) h
    · simp only [hc]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hne : tripleProdIdx t.1 t.2.1 t.2.2 e ≠ a.succ := by
        intro h
        have hne0 : e ≠ 0 := by
          intro h0; subst h0; rw [tripleProdIdx_zero] at h; exact Fin.succ_ne_zero a h.symm
        have hmem : lagContains L a = true := (lagContains_iff L a).mpr ⟨e.pred hne0, by rwa [Fin.succ_pred]⟩
        exact hc hmem
      simp [hne]
  · simp only [hab, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hnot : ¬ (tripleProdIdx t.1 t.2.1 t.2.2 e = a.succ ∧ tripleProdIdx t.1 t.2.1 t.2.2 e = b.succ) := by
      rintro ⟨h1, h2⟩; exact hab (Fin.succ_inj.mp (h1.symm.trans h2))
    simp [hnot]

lemma stabVerts_overlap_sum_sq (x : Fin 63 → ℝ) :
    ∑ k : Fin 1080, (∑ a : Fin 63, x a * stabVerts k a) ^ 2 = 120 * ∑ a : Fin 63, (x a) ^ 2 := by
  let e : Fin 135 × Fin 8 ≃ Fin 1080 :=
    { toFun := fun p => stabBasis p.1 p.2
      invFun := fun k => (⟨k.1 / 8, by omega⟩, ⟨k.1 % 8, by omega⟩)
      left_inv := fun ⟨L, j⟩ => Prod.ext (Fin.ext (by dsimp [stabBasis]; omega)) (Fin.ext (by dsimp [stabBasis]; omega))
      right_inv := fun k => Fin.ext (by dsimp [stabBasis]; omega) }
  have heq : (∑ k : Fin 1080, (∑ a : Fin 63, x a * stabVerts k a) ^ 2) =
      ∑ L : Fin 135, ∑ j : Fin 8, (∑ a : Fin 63, x a * (stabVertInt L j a : ℝ)) ^ 2 := by
    rw [← Fintype.sum_prod_type (f := fun p : Fin 135 × Fin 8 => (∑ a : Fin 63, x a * (stabVertInt p.1 p.2 a : ℝ)) ^ 2)]
    refine (Fintype.sum_equiv e _ _ (fun p => ?_)).symm
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    unfold stabVerts
    have hL : (⟨(stabBasis p.1 p.2).1 / 8, by omega⟩ : Fin 135) = p.1 := Fin.ext (by dsimp [stabBasis]; omega)
    have hj : (⟨(stabBasis p.1 p.2).1 % 8, by omega⟩ : Fin 8) = p.2 := Fin.ext (by dsimp [stabBasis]; omega)
    change (stabVertInt p.1 p.2 a : ℝ) = (stabVertInt ⟨(stabBasis p.1 p.2).1 / 8, by omega⟩ ⟨(stabBasis p.1 p.2).1 % 8, by omega⟩ a : ℝ)
    rw [hL, hj]
  rw [heq]
  have hsq : ∀ L : Fin 135, ∀ j : Fin 8,
      (∑ a : Fin 63, x a * (stabVertInt L j a : ℝ)) ^ 2 =
      ∑ a : Fin 63, ∑ b : Fin 63, (x a * x b) * ((stabVertInt L j a * stabVertInt L j b : Int) : ℝ) := by
    intro L j
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by push_cast; ring
  simp_rw [hsq]
  have hinner : ∀ L : Fin 135,
      (∑ j : Fin 8, ∑ a : Fin 63, ∑ b : Fin 63, (x a * x b) * ((stabVertInt L j a * stabVertInt L j b : Int) : ℝ)) =
      ∑ a : Fin 63, (x a) ^ 2 * (if lagContains L a = true then (8 : ℝ) else 0) := by
    intro L
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have h1 : ∀ b : Fin 63,
        (∑ j : Fin 8, (x a * x b) * ((stabVertInt L j a * stabVertInt L j b : Int) : ℝ)) =
        (x a * x b) * ((if a = b ∧ lagContains L a = true then (8 : Int) else 0 : Int) : ℝ) := by
      intro b
      rw [← Finset.mul_sum, ← Int.cast_sum, stabBasis_gram_int L a b]
    simp_rw [h1]
    rw [Finset.sum_eq_single a]
    · by_cases hc : lagContains L a = true <;> simp [hc, sq]
    · intro b _ hba; simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  have hcnt : (∑ L : Fin 135, if lagContains L a = true then (8 : ℝ) else 0) = 120 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, lagContains_count a]
    norm_num
  rw [hcnt]; ring

/-! ## Exact Sharpness Facet Witness `x^* ∈ {-1, 0, +1}⁶³` and Complete Proof of `stab3_purity_threshold_sharp` -/

def xStarTree : Tree8 Int := Tree8.node (Tree8.leaf (0)) (Tree8.leaf (0)) (Tree8.node (Tree8.leaf (0)) (Tree8.leaf (1)) (Tree8.leaf (1)) (Tree8.leaf (0)) (Tree8.leaf (0)) (Tree8.leaf (1)) (Tree8.leaf (1)) (Tree8.leaf (0))) (Tree8.node (Tree8.leaf (1)) (Tree8.leaf (0)) (Tree8.leaf (0)) (Tree8.leaf (1)) (Tree8.leaf (1)) (Tree8.leaf (0)) (Tree8.leaf (0)) (Tree8.leaf (1))) (Tree8.leaf (0)) (Tree8.leaf (0)) (Tree8.node (Tree8.leaf (0)) (Tree8.leaf (-1)) (Tree8.leaf (-1)) (Tree8.leaf (0)) (Tree8.leaf (0)) (Tree8.leaf (-1)) (Tree8.leaf (-1)) (Tree8.leaf (0))) (Tree8.node (Tree8.leaf (0)) (Tree8.leaf (0)) (Tree8.leaf (-1)) (Tree8.leaf (-1)) (Tree8.leaf (0)) (Tree8.leaf (0)) (Tree8.leaf (-1)) (Tree8.leaf (0)))
def xStarInt (a : Fin 63) : Int := xStarTree.get a.1
def xStar (a : Fin 63) : ℝ := (xStarInt a : ℝ)

lemma xStar_norm_sq : ∑ a : Fin 63, (xStar a) ^ 2 = 15 := by
  have hnat : sumRangePow2 6 0 63 (fun i => if hi : i < 63 then (xStarInt ⟨i, hi⟩).natAbs ^ 2 else 0) = 15 := rfl
  rw [sumRangePow2_fin 6 (by decide) (fun a : Fin 63 => (xStarInt a).natAbs ^ 2)] at hnat
  have hint : ∑ a : Fin 63, (xStarInt a) ^ 2 = 15 := by
    have h1 : ∀ a : Fin 63, (xStarInt a) ^ 2 = (((xStarInt a).natAbs ^ 2 : ℕ) : Int) := fun a => by
      rw [Nat.cast_pow, Int.natAbs_sq]
    simp_rw [h1, ← Nat.cast_sum, hnat]; rfl
  unfold xStar
  exact_mod_cast hint

def xStarAt64 (idx : Fin 64) : Int :=
  if idx.1 = 0 then 0 else xStarInt ⟨idx.1 - 1, by omega⟩

def lagOverlapTerm (s1 s2 s3 : Bool) (g1 g2 g3 : Fin 64) (e : Fin 8) : Int :=
  tripleProdSign s1 s2 s3 g1 g2 g3 e * xStarAt64 (tripleProdIdx g1 g2 g3 e)

def lagOverlapInt (L : Fin 135) (j : Fin 8) : Int :=
  let t := lagGens L
  let s1 := (j.1 % 2) == 0
  let s2 := ((j.1 / 2) % 2) == 0
  let s3 := (j.1 / 4) == 0
  ∑ e : Fin 7, lagOverlapTerm s1 s2 s3 t.1 t.2.1 t.2.2 e.succ

/-- Factor per-Lagrangian `L : Fin 135`: computes the 7 base weights ONCE per Lagrangian (`135` calls, 8x faster!). -/
def lagBaseWeight (g1 g2 g3 : Fin 64) (e : Fin 8) : Int :=
  tripleProdBaseSign g1 g2 g3 e * xStarAt64 (tripleProdIdx g1 g2 g3 e)

def lagOverlapFromWeights (w1 w2 w3 w4 w5 w6 w7 : Int) (j : Fin 8) : Int :=
  let b1 := boolSign ((j.1 % 2) == 0)
  let b2 := boolSign (((j.1 / 2) % 2) == 0)
  let b3 := boolSign ((j.1 / 4) == 0)
  b1 * w1 + b2 * w2 + b1 * b2 * w3 + b3 * w4 + b1 * b3 * w5 + b2 * b3 * w6 + b1 * b2 * b3 * w7

def checkLagAll8 (L : Fin 135) : Bool :=
  let t := lagGens L
  let g1 := t.1; let g2 := t.2.1; let g3 := t.2.2
  let g12 := pauliXor g1 g2
  let g13 := pauliXor g1 g3
  let g23 := pauliXor g2 g3
  let g123 := pauliXor g12 g3
  let w1 := xStarAt64 g1
  let w2 := xStarAt64 g2
  let w3 := commSign g1 g2 * xStarAt64 g12
  let w4 := xStarAt64 g3
  let w5 := commSign g1 g3 * xStarAt64 g13
  let w6 := commSign g2 g3 * xStarAt64 g23
  let w7 := commSign g1 g2 * commSign g12 g3 * xStarAt64 g123
  decide (lagOverlapFromWeights w1 w2 w3 w4 w5 w6 w7 0 ≤ 1) &&
  decide (lagOverlapFromWeights w1 w2 w3 w4 w5 w6 w7 1 ≤ 1) &&
  decide (lagOverlapFromWeights w1 w2 w3 w4 w5 w6 w7 2 ≤ 1) &&
  decide (lagOverlapFromWeights w1 w2 w3 w4 w5 w6 w7 3 ≤ 1) &&
  decide (lagOverlapFromWeights w1 w2 w3 w4 w5 w6 w7 4 ≤ 1) &&
  decide (lagOverlapFromWeights w1 w2 w3 w4 w5 w6 w7 5 ≤ 1) &&
  decide (lagOverlapFromWeights w1 w2 w3 w4 w5 w6 w7 6 ≤ 1) &&
  decide (lagOverlapFromWeights w1 w2 w3 w4 w5 w6 w7 7 ≤ 1)

lemma checkLagAll8_true : ∀ L : Fin 135, checkLagAll8 L = true :=
  forall_fin_of_allRange 8 (by decide) _ (by rfl)

lemma commSign_zero_left (v : Fin 64) : commSign 0 v = 1 := by
  have h := forall_fin_of_allRange 6 (by decide) (fun v : Fin 64 => commSign 0 v == 1) (by rfl) v
  exact beq_iff_eq.mp h

lemma commSign_zero_right (u : Fin 64) : commSign u 0 = 1 := by
  have h := forall_fin_of_allRange 6 (by decide) (fun u : Fin 64 => commSign u 0 == 1) (by rfl) u
  exact beq_iff_eq.mp h

lemma lagOverlap_eq_weights (g1 g2 g3 : Fin 64) (j : Fin 8) :
    let s1 := (j.1 % 2) == 0
    let s2 := ((j.1 / 2) % 2) == 0
    let s3 := (j.1 / 4) == 0
    let g12 := pauliXor g1 g2
    let g13 := pauliXor g1 g3
    let g23 := pauliXor g2 g3
    let g123 := pauliXor g12 g3
    let w1 := xStarAt64 g1
    let w2 := xStarAt64 g2
    let w3 := commSign g1 g2 * xStarAt64 g12
    let w4 := xStarAt64 g3
    let w5 := commSign g1 g3 * xStarAt64 g13
    let w6 := commSign g2 g3 * xStarAt64 g23
    let w7 := commSign g1 g2 * commSign g12 g3 * xStarAt64 g123
    (∑ e : Fin 7, lagOverlapTerm s1 s2 s3 g1 g2 g3 e.succ) =
      lagOverlapFromWeights w1 w2 w3 w4 w5 w6 w7 j := by
  intro s1 s2 s3 g12 g13 g23 g123 w1 w2 w3 w4 w5 w6 w7
  unfold lagOverlapFromWeights
  rw [Fin.sum_univ_seven]
  change lagOverlapTerm s1 s2 s3 g1 g2 g3 1 +
    lagOverlapTerm s1 s2 s3 g1 g2 g3 2 +
    lagOverlapTerm s1 s2 s3 g1 g2 g3 3 +
    lagOverlapTerm s1 s2 s3 g1 g2 g3 4 +
    lagOverlapTerm s1 s2 s3 g1 g2 g3 5 +
    lagOverlapTerm s1 s2 s3 g1 g2 g3 6 +
    lagOverlapTerm s1 s2 s3 g1 g2 g3 7 = _
  have ht1 : lagOverlapTerm s1 s2 s3 g1 g2 g3 1 = boolSign s1 * w1 := by
    simp only [lagOverlapTerm, tripleProdSign, tripleProdBaseSign, tripleProdIdx, w1]
    simp only [show ((1 : Fin 8).1 % 2 == 1) = true from rfl,
      show (((1 : Fin 8).1 / 2) % 2 == 1) = false from rfl,
      show ((1 : Fin 8).1 / 4 == 1) = false from rfl,
      ↓reduceIte, Bool.false_eq_true, pauliXor_zero_right, commSign_zero_right]; ring
  have ht2 : lagOverlapTerm s1 s2 s3 g1 g2 g3 2 = boolSign s2 * w2 := by
    simp only [lagOverlapTerm, tripleProdSign, tripleProdBaseSign, tripleProdIdx, w2]
    simp only [show ((2 : Fin 8).1 % 2 == 1) = false from rfl,
      show (((2 : Fin 8).1 / 2) % 2 == 1) = true from rfl,
      show ((2 : Fin 8).1 / 4 == 1) = false from rfl,
      ↓reduceIte, Bool.false_eq_true, pauliXor_zero_left, pauliXor_zero_right, commSign_zero_left, commSign_zero_right]; ring
  have ht3 : lagOverlapTerm s1 s2 s3 g1 g2 g3 3 = boolSign s1 * boolSign s2 * w3 := by
    simp only [lagOverlapTerm, tripleProdSign, tripleProdBaseSign, tripleProdIdx, w3, g12]
    simp only [show ((3 : Fin 8).1 % 2 == 1) = true from rfl,
      show (((3 : Fin 8).1 / 2) % 2 == 1) = true from rfl,
      show ((3 : Fin 8).1 / 4 == 1) = false from rfl,
      ↓reduceIte, Bool.false_eq_true, pauliXor_zero_right, commSign_zero_right]; ring
  have ht4 : lagOverlapTerm s1 s2 s3 g1 g2 g3 4 = boolSign s3 * w4 := by
    simp only [lagOverlapTerm, tripleProdSign, tripleProdBaseSign, tripleProdIdx, w4]
    simp only [show ((4 : Fin 8).1 % 2 == 1) = false from rfl,
      show (((4 : Fin 8).1 / 2) % 2 == 1) = false from rfl,
      show ((4 : Fin 8).1 / 4 == 1) = true from rfl,
      ↓reduceIte, Bool.false_eq_true, pauliXor_self, pauliXor_zero_left, commSign_zero_left]; ring
  have ht5 : lagOverlapTerm s1 s2 s3 g1 g2 g3 5 = boolSign s1 * boolSign s3 * w5 := by
    simp only [lagOverlapTerm, tripleProdSign, tripleProdBaseSign, tripleProdIdx, w5, g13]
    simp only [show ((5 : Fin 8).1 % 2 == 1) = true from rfl,
      show (((5 : Fin 8).1 / 2) % 2 == 1) = false from rfl,
      show ((5 : Fin 8).1 / 4 == 1) = true from rfl,
      ↓reduceIte, Bool.false_eq_true, pauliXor_zero_right, commSign_zero_right]; ring
  have ht6 : lagOverlapTerm s1 s2 s3 g1 g2 g3 6 = boolSign s2 * boolSign s3 * w6 := by
    simp only [lagOverlapTerm, tripleProdSign, tripleProdBaseSign, tripleProdIdx, w6, g23]
    simp only [show ((6 : Fin 8).1 % 2 == 1) = false from rfl,
      show (((6 : Fin 8).1 / 2) % 2 == 1) = true from rfl,
      show ((6 : Fin 8).1 / 4 == 1) = true from rfl,
      ↓reduceIte, Bool.false_eq_true, pauliXor_zero_left, commSign_zero_left]; ring
  have ht7 : lagOverlapTerm s1 s2 s3 g1 g2 g3 7 = boolSign s1 * boolSign s2 * boolSign s3 * w7 := by
    simp only [lagOverlapTerm, tripleProdSign, tripleProdBaseSign, tripleProdIdx, w7, g12, g123]
    simp only [show ((7 : Fin 8).1 % 2 == 1) = true from rfl,
      show (((7 : Fin 8).1 / 2) % 2 == 1) = true from rfl,
      show ((7 : Fin 8).1 / 4 == 1) = true from rfl, ↓reduceIte]; ring
  rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7]

lemma lagOverlapInt_le_one (L : Fin 135) (j : Fin 8) : lagOverlapInt L j ≤ 1 := by
  have hlag_eq := lagOverlap_eq_weights (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 j
  change lagOverlapInt L j = _ at hlag_eq
  rw [hlag_eq]
  have hchk := checkLagAll8_true L
  unfold checkLagAll8 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  fin_cases j
  · exact hchk.1.1.1.1.1.1.1
  · exact hchk.1.1.1.1.1.1.2
  · exact hchk.1.1.1.1.1.2
  · exact hchk.1.1.1.1.2
  · exact hchk.1.1.1.2
  · exact hchk.1.1.2
  · exact hchk.1.2
  · exact hchk.2

def minInSpan (g₁ g₂ g₃ : Fin 64) (p : Fin 64 → Bool) : Fin 64 :=
  let vals : List (Fin 64) := (List.finRange 7).map (fun e => tripleProdIdx g₁ g₂ g₃ e.succ)
  (vals.filter p).foldl (fun acc x => if x.1 < acc.1 then x else acc) ⟨63, by decide⟩

/-- Ultra-fast canonical-minimal Lagrangian predicate (ZERO `List` or `minInSpan` allocation!):
Since `0 < m₁ < m₂ < m₃`, `(m₁, m₂, m₃)` is the greedy-minimum canonical basis iff
`m₂ < m₁ ⊕ m₂` and `m₃ < min(m₁ ⊕ m₃, m₂ ⊕ m₃, m₁ ⊕ m₂ ⊕ m₃)`. -/
def isCanonMinLag (m₁ m₂ m₃ : Fin 64) : Bool :=
  let m12 := pauliXor m₁ m₂
  (0 < m₁.1) && (m₁.1 < m₂.1) && (m₂.1 < m₃.1) &&
  !sympIP m₁ m₂ && !sympIP m₁ m₃ && !sympIP m₂ m₃ &&
  (m₂.1 < m12.1) &&
  (m₃.1 < (pauliXor m₁ m₃).1) &&
  (m₃.1 < (pauliXor m₂ m₃).1) &&
  (m₃.1 < (pauliXor m12 m₃).1)

/-- O(log 135) binary search on the sorted `lagGensTree` (depth-3 `Tree8` lookups!). -/
def tripleKey (m₁ m₂ m₃ : Fin 64) : ℕ := 4096 * m₁.1 + 64 * m₂.1 + m₃.1

def bsearchLag : ℕ → ℕ → ℕ → ℕ → Option (Fin 135)
  | 0, _, _, _ => none
  | fuel + 1, lo, hi, key =>
    if lo ≥ hi then none
    else
      let mid := (lo + hi) / 2
      if hmid : mid < 135 then
        let t := lagGens ⟨mid, hmid⟩
        let k := tripleKey t.1 t.2.1 t.2.2
        if k == key then some ⟨mid, hmid⟩
        else if k < key then bsearchLag fuel (mid + 1) hi key
        else bsearchLag fuel lo mid key
      else none

def findLag (m₁ m₂ m₃ : Fin 64) : Option (Fin 135) :=
  bsearchLag 9 0 135 (tripleKey m₁ m₂ m₃)

lemma findLag_spec {m₁ m₂ m₃ : Fin 64} {L : Fin 135} (h : findLag m₁ m₂ m₃ = some L) :
    lagGens L = (m₁, m₂, m₃) := by
  have haux : ∀ fuel lo hi key L, bsearchLag fuel lo hi key = some L →
      tripleKey (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 = key := by
    intro fuel
    induction fuel with
    | zero => intro lo hi key L h; simp [bsearchLag] at h
    | succ f ih =>
      intro lo hi key L h
      unfold bsearchLag at h
      by_cases hge : lo ≥ hi
      · simp [hge] at h
      · simp only [hge, ↓reduceIte] at h
        by_cases hmid : (lo + hi) / 2 < 135
        · simp only [hmid, ↓reduceDIte] at h
          split_ifs at h with heq hlt
          · injection h with hL; subst hL; exact beq_iff_eq.mp heq
          · exact ih _ _ _ _ h
          · exact ih _ _ _ _ h
        · simp [hmid] at h
  have hkey := haux 9 0 135 (tripleKey m₁ m₂ m₃) L h
  rcases hL : lagGens L with ⟨a1, a2, a3⟩
  rw [hL] at hkey
  unfold tripleKey at hkey
  dsimp only at hkey
  have h1 := a1.2; have h2 := a2.2; have h3 := a3.2
  have hm1 := m₁.2; have hm2 := m₂.2; have hm3 := m₃.2
  exact Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))

/-- Nested 3-level structurally-recursive pure-kernel check over `0 < a < b < c` (`< 0.2s`!). -/
def checkCanonLags : Bool :=
  allRangePow2 4 1 16 fun a =>
    allRangePow2 5 (a + 1) 32 fun b =>
      if ha : a < 64 then
        if hb : b < 64 then
          let g1 : Fin 64 := ⟨a, ha⟩
          let g2 : Fin 64 := ⟨b, hb⟩
          if sympIP g1 g2 then true
          else
            let g12 := pauliXor g1 g2
            if !(b < g12.1) then true
            else
              allRangePow2 6 (b + 1) 64 fun c =>
                if hc : c < 64 then
                  let g3 : Fin 64 := ⟨c, hc⟩
                  if sympIP g1 g3 || sympIP g2 g3 then true
                  else if !(c < (pauliXor g1 g3).1) || !(c < (pauliXor g2 g3).1) || !(c < (pauliXor g12 g3).1) then true
                  else (findLag g1 g2 g3).isSome
                else true
        else true
      else true

lemma checkCanonLags_true : checkCanonLags = true := rfl

lemma findLag_some_of_canonMin (m₁ : Fin 16) (m₂ : Fin 32) (m₃ : Fin 64) :
    let g₁ : Fin 64 := ⟨m₁.1, by omega⟩
    let g₂ : Fin 64 := ⟨m₂.1, by omega⟩
    isCanonMinLag g₁ g₂ m₃ = true → (findLag g₁ g₂ m₃).isSome = true := by
  intro g₁ g₂ hc
  have hc' := hc
  simp only [isCanonMinLag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc'
  have ha_pos : 0 < m₁.1 := hc'.1.1.1.1.1.1.1.1.1
  have hab : m₁.1 < m₂.1 := hc'.1.1.1.1.1.1.1.1.2
  have hbc : m₂.1 < m₃.1 := hc'.1.1.1.1.1.1.1.2
  have hs12 : sympIP g₁ g₂ = false := hc'.1.1.1.1.1.1.2
  have hs13 : sympIP g₁ m₃ = false := hc'.1.1.1.1.1.2
  have hs23 : sympIP g₂ m₃ = false := hc'.1.1.1.1.2
  have hlt12 : m₂.1 < (pauliXor g₁ g₂).1 := hc'.1.1.1.2
  have hlt13 : m₃.1 < (pauliXor g₁ m₃).1 := hc'.1.1.2
  have hlt23 : m₃.1 < (pauliXor g₂ m₃).1 := hc'.1.2
  have hlt123 : m₃.1 < (pauliXor (pauliXor g₁ g₂) m₃).1 := hc'.2
  have h1 := allRangePow2_spec 4 1 16 _ checkCanonLags_true m₁.1 (by omega) m₁.2 (by omega)
  have h2 := allRangePow2_spec 5 (m₁.1 + 1) 32 _ h1 m₂.1 (by omega) m₂.2 (by omega)
  have hha : m₁.1 < 64 := by omega
  have hhb : m₂.1 < 64 := by omega
  have hhc : m₃.1 < 64 := m₃.2
  have hg1 : (⟨m₁.1, hha⟩ : Fin 64) = g₁ := rfl
  have hg2 : (⟨m₂.1, hhb⟩ : Fin 64) = g₂ := rfl
  have hg3 : (⟨m₃.1, hhc⟩ : Fin 64) = m₃ := Fin.ext rfl
  simp only [hha, hhb, ↓reduceDIte, hg1, hg2, hs12, hlt12, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := allRangePow2_spec 6 (m₂.1 + 1) 64 _ h2 m₃.1 (by omega) m₃.2 (by omega)
  simp only [hhc, ↓reduceDIte, hg3, hs13, hs23, hlt13, hlt23, hlt123,
    decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h3
  exact h3

def makeFin8 (t1 t2 t3 : Bool) : Fin 8 :=
  ⟨(if t1 then 0 else 1) + 2 * (if t2 then 0 else 1) + 4 * (if t3 then 0 else 1), by
    cases t1 <;> cases t2 <;> cases t3 <;> decide⟩

lemma fin8_div4_mod2 (a : Fin 8) : a.1 / 4 = (a.1 / 4) % 2 := by
  have := a.2; omega

lemma matrix_bit_mul (M : Matrix (Fin 8) (Fin 8) ℂ) (hsq : M * M = 1) (p q : ℕ) :
    (if p % 2 == 1 then M else 1) * (if q % 2 == 1 then M else 1) =
    if ((p + q) % 2 == 1) then M else 1 := by
  have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · have hs : (p + q) % 2 = 0 := by omega
    simp [hp, hq, hs]
  · have hs : (p + q) % 2 = 1 := by omega
    simp [hp, hq, hs]
  · have hs : (p + q) % 2 = 1 := by omega
    simp [hp, hq, hs]
  · have hs : (p + q) % 2 = 0 := by omega
    simp [hp, hq, hs, hsq]

lemma any_valid_triple_overlap_le_one (s₁ s₂ s₃ : Bool) (g₁ g₂ g₃ : Fin 64)
    (hv : isValidLagTriple g₁ g₂ g₃ = true) :
    (∑ e : Fin 7,
      let idx := tripleProdIdx g₁ g₂ g₃ e.succ
      let xval := if idx.1 = 0 then (0 : Int) else xStarInt ⟨idx.1 - 1, by omega⟩
      tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e.succ * xval) ≤ 1 := by
  have hv' := hv
  simp only [isValidLagTriple, Bool.and_eq_true, Bool.not_eq_true'] at hv'
  have h12 : sympIP g₁ g₂ = false := hv'.1.1.1.1.1.1.1.1.1
  have h13 : sympIP g₁ g₃ = false := hv'.1.1.1.1.1.1.1.1.2
  have h23 : sympIP g₂ g₃ = false := hv'.1.1.1.1.1.1.1.2
  have hinj := tripleProdIdx_injective_of_valid hv
  let S_fn : Fin 8 → Fin 64 := tripleProdIdx g₁ g₂ g₃
  have hS_xor : ∀ a b : Fin 8, S_fn (xor3 a b) = pauliXor (S_fn a) (S_fn b) := tripleProdIdx_xor g₁ g₂ g₃
  have hS_comm : ∀ a b : Fin 8, sympIP (S_fn a) (S_fn b) = false := by
    have h21 : sympIP g₂ g₁ = false := by rw [← pauli64_comm_iff]; exact ((pauli64_comm_iff _ _).mpr h12).symm
    have h31 : sympIP g₃ g₁ = false := by rw [← pauli64_comm_iff]; exact ((pauli64_comm_iff _ _).mpr h13).symm
    have h32 : sympIP g₃ g₂ = false := by rw [← pauli64_comm_iff]; exact ((pauli64_comm_iff _ _).mpr h23).symm
    have hsym : ∀ u v : Fin 64, sympIP u v = false → sympIP v u = false := by
      intro u v h; rw [← pauli64_comm_iff] at h ⊢; exact h.symm
    have hself : ∀ u : Fin 64, sympIP u u = false := fun u => (pauli64_comm_iff u u).mp rfl
    have h_span_comm : ∀ (a : Fin 8) (w : Fin 64),
        sympIP g₁ w = false → sympIP g₂ w = false → sympIP g₃ w = false →
        sympIP (S_fn a) w = false := by
      intro a w hw1 hw2 hw3
      unfold S_fn tripleProdIdx
      refine sympIP_xor_left _ _ w (sympIP_xor_left _ _ w ?_ ?_) ?_
      · split_ifs; exact hw1; exact sympIP_zero_left w
      · split_ifs; exact hw2; exact sympIP_zero_left w
      · split_ifs; exact hw3; exact sympIP_zero_left w
    intro a b
    have h_a_g1 := h_span_comm a g₁ (hself g₁) h21 h31
    have h_a_g2 := h_span_comm a g₂ h12 (hself g₂) h32
    have h_a_g3 := h_span_comm a g₃ h13 h23 (hself g₃)
    exact hsym _ _ (h_span_comm b (S_fn a) (hsym _ _ h_a_g1) (hsym _ _ h_a_g2) (hsym _ _ h_a_g3))
  have hfold_mem_le : ∀ (l : List (Fin 64)) (init : Fin 64) (hl : l ≠ []),
      (l.foldl (fun acc x => if x.1 < acc.1 then x else acc) init ∈ l ∨
       l.foldl (fun acc x => if x.1 < acc.1 then x else acc) init = init) ∧
      ∀ x ∈ l, (l.foldl (fun acc x => if x.1 < acc.1 then x else acc) init).1 ≤ x.1 := by
    intro l
    induction l with
    | nil => intro init h; exact absurd rfl h
    | cons a t ih =>
      intro init _
      cases t with
      | nil =>
        simp only [List.foldl_cons, List.foldl_nil, List.mem_singleton]
        split_ifs with hlt
        · exact ⟨Or.inl rfl, fun x hx => by subst hx; omega⟩
        · exact ⟨Or.inr rfl, fun x hx => by subst hx; omega⟩
      | cons b t' =>
        have hne : (b :: t') ≠ [] := List.cons_ne_nil _ _
        obtain ⟨hmem, hle⟩ := ih (if a.1 < init.1 then a else init) hne
        have hstep : (a :: b :: t').foldl (fun acc x => if x.1 < acc.1 then x else acc) init =
            (b :: t').foldl (fun acc x => if x.1 < acc.1 then x else acc) (if a.1 < init.1 then a else init) := rfl
        rw [hstep]
        constructor
        · rcases hmem with hm | heq
          · exact Or.inl (List.mem_cons_of_mem a hm)
          · rw [heq]; split_ifs
            · exact Or.inl List.mem_cons_self
            · exact Or.inr rfl
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · have hacc_le : ∀ (ls : List (Fin 64)) (acc : Fin 64),
                (ls.foldl (fun acc y => if y.1 < acc.1 then y else acc) acc).1 ≤ acc.1 := by
              intro ls; induction ls with
              | nil => intro acc; exact le_rfl
              | cons c cs ihc =>
                intro acc
                simp only [List.foldl_cons]
                refine le_trans (ihc _) ?_
                split_ifs <;> omega
            refine le_trans (hacc_le (b :: t') _) ?_
            split_ifs <;> omega
          · exact hle x hx'
  have hmin_prop : ∀ (p : Fin 64 → Bool) (e0 : Fin 7), p (S_fn e0.succ) = true →
      (∃ e : Fin 7, S_fn e.succ = minInSpan g₁ g₂ g₃ p ∧ p (S_fn e.succ) = true) ∧
      (∀ e : Fin 7, p (S_fn e.succ) = true → (minInSpan g₁ g₂ g₃ p).1 ≤ (S_fn e.succ).1) := by
    intro p e0 he0
    set filt := ((List.finRange 7).map (fun e => S_fn e.succ)).filter p
    have hmem0 : S_fn e0.succ ∈ filt := by simp [filt, he0]
    have hne : filt ≠ [] := List.ne_nil_of_mem hmem0
    obtain ⟨hmem, hle⟩ := hfold_mem_le filt ⟨63, by decide⟩ hne
    have hres_le : ∀ e : Fin 7, p (S_fn e.succ) = true → (minInSpan g₁ g₂ g₃ p).1 ≤ (S_fn e.succ).1 := by
      intro e he; exact hle (S_fn e.succ) (by simp [filt, he])
    have hres_mem : minInSpan g₁ g₂ g₃ p ∈ filt := by
      unfold minInSpan
      change filt.foldl (fun acc x => if x.1 < acc.1 then x else acc) ⟨63, by decide⟩ ∈ filt
      rcases hmem with hm | heq
      · exact hm
      · have h63 : (63 : ℕ) ≤ (S_fn e0.succ).1 := by
          have := hres_le e0 he0
          unfold minInSpan at this
          change (filt.foldl (fun acc x => if x.1 < acc.1 then x else acc) ⟨63, by decide⟩).1 ≤ _ at this
          rw [heq] at this
          exact this
        have hlt : (S_fn e0.succ).1 < 64 := (S_fn e0.succ).2
        have h63eq : S_fn e0.succ = ⟨63, by decide⟩ := Fin.ext (by dsimp; omega)
        rw [heq, ← h63eq]; exact hmem0
    simp only [filt, List.mem_filter, List.mem_map, List.mem_finRange, true_and] at hres_mem
    obtain ⟨⟨e, he⟩, hp⟩ := hres_mem
    exact ⟨⟨e, he, by rwa [he]⟩, hres_le⟩
  obtain ⟨m₁, hm₁_def⟩ : ∃ x, x = minInSpan g₁ g₂ g₃ (fun _ => true) := ⟨_, rfl⟩
  obtain ⟨⟨e₁, he₁, _⟩, hm₁_le⟩ := hmin_prop (fun _ => true) 0 rfl
  rw [← hm₁_def] at he₁ hm₁_le
  have hex2 : ∃ e : Fin 7, (S_fn e.succ != m₁) = true := by
    by_cases h0 : e₁ = 0
    · refine ⟨1, bne_iff_ne.mpr fun h => ?_⟩
      have h1 : S_fn (1 : Fin 7).succ = S_fn e₁.succ := h.trans he₁.symm
      have := hinj h1; subst h0; exact absurd this (by decide)
    · refine ⟨0, bne_iff_ne.mpr fun h => ?_⟩
      have h1 : S_fn (0 : Fin 7).succ = S_fn e₁.succ := h.trans he₁.symm
      exact h0 (Fin.succ_inj.mp (hinj h1)).symm
  obtain ⟨e2w, he2w⟩ := hex2
  obtain ⟨m₂, hm₂_def⟩ : ∃ x, x = minInSpan g₁ g₂ g₃ (fun x => x != m₁) := ⟨_, rfl⟩
  obtain ⟨⟨e₂, he₂, hp₂⟩, hm₂_le⟩ := hmin_prop (fun x => x != m₁) e2w he2w
  rw [← hm₂_def] at he₂ hm₂_le
  have hex3 : ∃ e : Fin 7, (S_fn e.succ != m₁ && S_fn e.succ != m₂ && S_fn e.succ != pauliXor m₁ m₂) = true := by
    by_contra hall
    have hsub : ∀ e : Fin 7, S_fn e.succ ∈ ({m₁, m₂, pauliXor m₁ m₂} : Finset (Fin 64)) := by
      intro e
      by_contra hnotmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotmem
      apply hall
      refine ⟨e, ?_⟩
      simp [bne_iff_ne, hnotmem.1, hnotmem.2.1, hnotmem.2.2]
    have hcard : (Finset.univ.image (fun e : Fin 7 => S_fn e.succ)).card ≤ ({m₁, m₂, pauliXor m₁ m₂} : Finset (Fin 64)).card := by
      refine Finset.card_le_card ?_
      intro x hx; rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩; exact hsub e
    have h7 : (Finset.univ.image (fun e : Fin 7 => S_fn e.succ)).card = 7 := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.succ_inj.mp (hinj h))]
      simp
    have h3 : ({m₁, m₂, pauliXor m₁ m₂} : Finset (Fin 64)).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    omega
  obtain ⟨e3w, he3w⟩ := hex3
  obtain ⟨m₃, hm₃_def⟩ : ∃ x, x = minInSpan g₁ g₂ g₃ (fun x => x != m₁ && x != m₂ && x != pauliXor m₁ m₂) := ⟨_, rfl⟩
  obtain ⟨⟨e₃, he₃, hp₃⟩, hm₃_le⟩ := hmin_prop (fun x => x != m₁ && x != m₂ && x != pauliXor m₁ m₂) e3w he3w
  rw [← hm₃_def] at he₃ hm₃_le
  have hm_valid : isValidLagTriple m₁ m₂ m₃ = true := by
    have hS0 : S_fn 0 = 0 := tripleProdIdx_zero _ _ _
    have hm1_ne0 : m₁.1 ≠ 0 := fun h0 => Fin.succ_ne_zero e₁ (hinj (he₁.trans ((Fin.ext h0 : m₁ = 0).trans hS0.symm)))
    have hm2_ne0 : m₂.1 ≠ 0 := fun h0 => Fin.succ_ne_zero e₂ (hinj (he₂.trans ((Fin.ext h0 : m₂ = 0).trans hS0.symm)))
    have hm3_ne0 : m₃.1 ≠ 0 := fun h0 => Fin.succ_ne_zero e₃ (hinj (he₃.trans ((Fin.ext h0 : m₃ = 0).trans hS0.symm)))
    have hm12 : sympIP m₁ m₂ = false := by rw [← he₁, ← he₂]; exact hS_comm _ _
    have hm13 : sympIP m₁ m₃ = false := by rw [← he₁, ← he₃]; exact hS_comm _ _
    have hm23 : sympIP m₂ m₃ = false := by rw [← he₂, ← he₃]; exact hS_comm _ _
    simp only [bne_iff_ne] at hp₂
    simp only [Bool.and_eq_true, bne_iff_ne] at hp₃
    have h12n : m₁ ≠ m₂ := by rw [← he₂]; exact hp₂.symm
    have h13n : m₁ ≠ m₃ := by rw [← he₃]; exact hp₃.1.1.symm
    have h23n : m₂ ≠ m₃ := by rw [← he₃]; exact hp₃.1.2.symm
    have h3n : m₃ ≠ pauliXor m₁ m₂ := by rw [← he₃]; exact hp₃.2
    simp [isValidLagTriple, hm12, hm13, hm23, hm1_ne0, hm2_ne0, hm3_ne0, h12n, h13n, h23n, h3n]
  have hm_inj := tripleProdIdx_injective_of_valid hm_valid
  have hm_lt12 : m₁.1 < m₂.1 := by
    have hle := hm₁_le e₂ rfl; rw [he₂] at hle
    simp only [bne_iff_ne] at hp₂
    have hne : m₁.1 ≠ m₂.1 := fun h => hp₂ (he₂.trans (Fin.ext h.symm))
    omega
  have hm_lt23 : m₂.1 < m₃.1 := by
    simp only [Bool.and_eq_true, bne_iff_ne] at hp₃
    have hle := hm₂_le e₃ (bne_iff_ne.mpr hp₃.1.1)
    rw [he₃] at hle
    have hne : m₂.1 ≠ m₃.1 := fun h => hp₃.1.2 (he₃.trans (Fin.ext h.symm))
    omega
  let phi : Fin 8 → Fin 8 := fun f =>
    let x1 : Fin 8 := if f.1 % 2 == 1 then e₁.succ else 0
    let x2 : Fin 8 := if (f.1 / 2) % 2 == 1 then e₂.succ else 0
    let x3 : Fin 8 := if f.1 / 4 == 1 then e₃.succ else 0
    xor3 (xor3 x1 x2) x3
  have hphi0 : phi 0 = 0 := by simp [phi, xor3_self]
  have hphi_eq : ∀ f : Fin 8, S_fn (phi f) = tripleProdIdx m₁ m₂ m₃ f := by
    intro f
    fin_cases f
    · change S_fn (phi 0) = tripleProdIdx m₁ m₂ m₃ 0
      rw [hphi0]; exact (tripleProdIdx_zero _ _ _).trans (tripleProdIdx_zero _ _ _).symm
    · change S_fn (xor3 (xor3 e₁.succ 0) 0) = pauliXor (pauliXor m₁ 0) 0
      rw [xor3_zero, xor3_zero, he₁, pauliXor_zero_right, pauliXor_zero_right]
    · change S_fn (xor3 (xor3 0 e₂.succ) 0) = pauliXor (pauliXor 0 m₂) 0
      rw [xor3_zero, xor3_comm 0 e₂.succ, xor3_zero, he₂, pauliXor_zero_left, pauliXor_zero_right]
    · change S_fn (xor3 (xor3 e₁.succ e₂.succ) 0) = pauliXor (pauliXor m₁ m₂) 0
      rw [xor3_zero, hS_xor, he₁, he₂, pauliXor_zero_right]
    · change S_fn (xor3 (xor3 0 0) e₃.succ) = pauliXor (pauliXor 0 0) m₃
      rw [xor3_self, xor3_comm 0 e₃.succ, xor3_zero, he₃, pauliXor_self, pauliXor_zero_left]
    · change S_fn (xor3 (xor3 e₁.succ 0) e₃.succ) = pauliXor (pauliXor m₁ 0) m₃
      rw [xor3_zero, hS_xor, he₁, he₃, pauliXor_zero_right]
    · change S_fn (xor3 (xor3 0 e₂.succ) e₃.succ) = pauliXor (pauliXor 0 m₂) m₃
      rw [xor3_comm 0 e₂.succ, xor3_zero, hS_xor, he₂, he₃, pauliXor_zero_left]
    · change S_fn (xor3 (xor3 e₁.succ e₂.succ) e₃.succ) = pauliXor (pauliXor m₁ m₂) m₃
      rw [hS_xor, hS_xor, he₁, he₂, he₃]
  have hphi_inj : Function.Injective phi := by
    intro a b h
    have : tripleProdIdx m₁ m₂ m₃ a = tripleProdIdx m₁ m₂ m₃ b := by rw [← hphi_eq, ← hphi_eq, h]
    exact hm_inj this
  have hphi_bij : Function.Bijective phi := (Finite.injective_iff_bijective).mp hphi_inj
  have hm1_lt16 : m₁.1 < 16 := by
    have hcard : Fintype.card (Fin 4) < Fintype.card (Fin 8) := by decide
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin 8 => (⟨(S_fn x).1 / 16, by omega⟩ : Fin 4)) hcard
    let d : Fin 8 := xor3 a b
    have hd_ne0 : d ≠ 0 := fun h0 => hab ((xor3_eq_zero_iff a b).mp h0)
    have hd_lt16 : (S_fn d).1 < 16 := by
      have hdiv : (S_fn a).1 / 16 = (S_fn b).1 / 16 := congr_arg Fin.val heq
      have hq0 : (S_fn d).1 / 16 = 0 := by
        rw [show S_fn d = pauliXor (S_fn a) (S_fn b) from hS_xor a b]
        exact (pauliXor_div16 (S_fn a) (S_fn b)).mpr hdiv
      omega
    have hle := hm₁_le (d.pred hd_ne0) rfl
    rw [Fin.succ_pred] at hle
    omega
  have hm2_lt32 : m₂.1 < 32 := by
    have hne_m1 : ∀ f : Fin 7, f.succ ≠ 1 → tripleProdIdx m₁ m₂ m₃ f.succ ≠ m₁ := by
      intro f hf h
      have h1 : tripleProdIdx m₁ m₂ m₃ 1 = m₁ := by simp [tripleProdIdx, pauliXor_zero_right]
      exact hf (hm_inj (h.trans h1.symm))
    have h2_le : m₂.1 ≤ (pauliXor m₂ m₃).1 := by
      obtain ⟨f, hf⟩ : ∃ f : Fin 7, S_fn f.succ = pauliXor m₂ m₃ := by
        have h6 : tripleProdIdx m₁ m₂ m₃ 6 = pauliXor m₂ m₃ := by simp [tripleProdIdx, pauliXor_zero_left]
        have hne0 : phi 6 ≠ 0 := fun h => absurd (hphi_inj (h.trans hphi0.symm)) (by decide)
        refine ⟨(phi 6).pred hne0, ?_⟩
        rw [Fin.succ_pred, hphi_eq, h6]
      have hfne : S_fn f.succ ≠ m₁ := by
        rw [hf]; have h6 : tripleProdIdx m₁ m₂ m₃ 6 = pauliXor m₂ m₃ := by simp [tripleProdIdx, pauliXor_zero_left]
        rw [← h6]; exact hne_m1 5 (by decide)
      have := hm₂_le f (bne_iff_ne.mpr hfne)
      rwa [hf] at this
    have hbit := pauliXor_div32 m₂ m₃
    by_contra hge
    have hm2_1 : m₂.1 / 32 = 1 := by omega
    have hm3_1 : m₃.1 / 32 = 1 := by omega
    rw [hm2_1, hm3_1] at hbit
    omega
  have hspan_mem : ∀ f : Fin 7, ∃ e : Fin 7, S_fn e.succ = tripleProdIdx m₁ m₂ m₃ f.succ := by
    intro f
    have hne0 : phi f.succ ≠ 0 := fun h => Fin.succ_ne_zero f (hphi_inj (h.trans hphi0.symm))
    exact ⟨(phi f.succ).pred hne0, by rw [Fin.succ_pred, hphi_eq]⟩
  have hm_span_distinct : ∀ f1 f2 : Fin 8, f1 ≠ f2 → tripleProdIdx m₁ m₂ m₃ f1 ≠ tripleProdIdx m₁ m₂ m₃ f2 :=
    fun f1 f2 hne heq => hne (hm_inj heq)
  have ht1 : tripleProdIdx m₁ m₂ m₃ 1 = m₁ := by simp [tripleProdIdx, pauliXor_zero_right]
  have ht2 : tripleProdIdx m₁ m₂ m₃ 2 = m₂ := by simp [tripleProdIdx, pauliXor_zero_left, pauliXor_zero_right]
  have ht3 : tripleProdIdx m₁ m₂ m₃ 3 = pauliXor m₁ m₂ := by simp [tripleProdIdx, pauliXor_zero_right]
  have ht4 : tripleProdIdx m₁ m₂ m₃ 4 = m₃ := by simp [tripleProdIdx, pauliXor_self, pauliXor_zero_left]
  have ht5 : tripleProdIdx m₁ m₂ m₃ 5 = pauliXor m₁ m₃ := by simp [tripleProdIdx, pauliXor_zero_right]
  have ht6 : tripleProdIdx m₁ m₂ m₃ 6 = pauliXor m₂ m₃ := by simp [tripleProdIdx, pauliXor_zero_left]
  have ht7 : tripleProdIdx m₁ m₂ m₃ 7 = pauliXor (pauliXor m₁ m₂) m₃ := by simp [tripleProdIdx]
  have hlt12 : m₂.1 < (pauliXor m₁ m₂).1 := by
    obtain ⟨e, he⟩ := hspan_mem 2
    rw [show (2 : Fin 7).succ = 3 from rfl, ht3] at he
    have hne1 : S_fn e.succ ≠ m₁ := fun h => hm_span_distinct 3 1 (by decide) (ht3.trans (he.symm.trans (h.trans ht1.symm)))
    have hne2 : m₂ ≠ pauliXor m₁ m₂ := fun h => hm_span_distinct 2 3 (by decide) (ht2.trans (h.trans ht3.symm))
    have hle := hm₂_le e (bne_iff_ne.mpr hne1)
    rw [he] at hle
    have : m₂.1 ≠ (pauliXor m₁ m₂).1 := fun h => hne2 (Fin.ext h)
    omega
  have hlt_m3 : ∀ (f : Fin 7) (hf : f.succ ≠ 1 ∧ f.succ ≠ 2 ∧ f.succ ≠ 3 ∧ f.succ ≠ 4),
      m₃.1 < (tripleProdIdx m₁ m₂ m₃ f.succ).1 := by
    intro f ⟨h1, h2, h3, h4⟩
    obtain ⟨e, he⟩ := hspan_mem f
    have hne1 : S_fn e.succ ≠ m₁ := fun h => hm_span_distinct f.succ 1 h1 (he.symm.trans (h.trans ht1.symm))
    have hne2 : S_fn e.succ ≠ m₂ := fun h => hm_span_distinct f.succ 2 h2 (he.symm.trans (h.trans ht2.symm))
    have hne3 : S_fn e.succ ≠ pauliXor m₁ m₂ := fun h => hm_span_distinct f.succ 3 h3 (he.symm.trans (h.trans ht3.symm))
    have hne4 : m₃ ≠ tripleProdIdx m₁ m₂ m₃ f.succ := fun h => hm_span_distinct 4 f.succ h4.symm (ht4.trans h)
    have hp : (S_fn e.succ != m₁ && S_fn e.succ != m₂ && S_fn e.succ != pauliXor m₁ m₂) = true := by
      simp [bne_iff_ne, hne1, hne2, hne3]
    have hle := hm₃_le e hp
    rw [he] at hle
    have : m₃.1 ≠ (tripleProdIdx m₁ m₂ m₃ f.succ).1 := fun h => hne4 (Fin.ext h)
    omega
  have hlt13 : m₃.1 < (pauliXor m₁ m₃).1 := by
    simpa [ht5] using hlt_m3 4 (by decide)
  have hlt23 : m₃.1 < (pauliXor m₂ m₃).1 := by
    simpa [ht6] using hlt_m3 5 (by decide)
  have hlt123 : m₃.1 < (pauliXor (pauliXor m₁ m₂) m₃).1 := by
    simpa [ht7] using hlt_m3 6 (by decide)
  have hcanon : isCanonMinLag m₁ m₂ m₃ = true := by
    have hv' := hm_valid
    simp only [isValidLagTriple, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hv'
    have hm1_pos : 0 < m₁.1 := Nat.pos_of_ne_zero hv'.1.1.1.1.1.1.2
    simp [isCanonMinLag, hm1_pos, hm_lt12, hm_lt23, hv'.1.1.1.1.1.1.1.1.1,
      hv'.1.1.1.1.1.1.1.1.2, hv'.1.1.1.1.1.1.1.2, hlt12, hlt13, hlt23, hlt123]
  have hsome := findLag_some_of_canonMin ⟨m₁.1, hm1_lt16⟩ ⟨m₂.1, hm2_lt32⟩ m₃ hcanon
  cases hfind : findLag m₁ m₂ m₃ with
  | none => simp [hfind] at hsome
  | some L =>
    have hL_eq : lagGens L = (m₁, m₂, m₃) := findLag_spec hfind
    let t1 : Bool := tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e₁.succ == 1
    let t2 : Bool := tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e₂.succ == 1
    let t3 : Bool := tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e₃.succ == 1
    let j : Fin 8 := makeFin8 t1 t2 t3
    have hsign_pm : ∀ e : Fin 8, tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e = 1 ∨ tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e = -1 :=
      tripleProdSign_pm s₁ s₂ s₃ g₁ g₂ g₃
    have hbool_t1 : boolSign t1 = tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e₁.succ := by
      rcases hsign_pm e₁.succ with h | h <;> simp [t1, boolSign, h]
    have hbool_t2 : boolSign t2 = tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e₂.succ := by
      rcases hsign_pm e₂.succ with h | h <;> simp [t2, boolSign, h]
    have hbool_t3 : boolSign t3 = tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e₃.succ := by
      rcases hsign_pm e₃.succ with h | h <;> simp [t3, boolSign, h]
    let G_mat : Fin 8 → Matrix (Fin 8) (Fin 8) ℂ :=
      fun e => (tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e : ℂ) • pauli64 (S_fn e)
    have hG_mul : ∀ a b : Fin 8, G_mat a * G_mat b = G_mat (xor3 a b) := by
      set m1 := (boolSign s₁ : ℂ) • pauli64 g₁
      set m2 := (boolSign s₂ : ℂ) • pauli64 g₂
      set m3 := (boolSign s₃ : ℂ) • pauli64 g₃
      have hm12 : m1 * m2 = m2 * m1 := by
        simp only [m1, m2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, (pauli64_comm_iff _ _).mpr h12, mul_comm]
      have hm13 : m1 * m3 = m3 * m1 := by
        simp only [m1, m3, Matrix.smul_mul, Matrix.mul_smul, smul_smul, (pauli64_comm_iff _ _).mpr h13, mul_comm]
      have hm23 : m2 * m3 = m3 * m2 := by
        simp only [m2, m3, Matrix.smul_mul, Matrix.mul_smul, smul_smul, (pauli64_comm_iff _ _).mpr h23, mul_comm]
      have hm1sq : m1 * m1 = 1 := by
        simp only [m1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli64_sq]; cases s₁ <;> simp [boolSign]
      have hm2sq : m2 * m2 = 1 := by
        simp only [m2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli64_sq]; cases s₂ <;> simp [boolSign]
      have hm3sq : m3 * m3 = 1 := by
        simp only [m3, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli64_sq]; cases s₃ <;> simp [boolSign]
      have hG_pow : ∀ e : Fin 8, G_mat e =
          (if e.1 % 2 == 1 then m1 else 1) * (if (e.1 / 2) % 2 == 1 then m2 else 1) *
            (if e.1 / 4 == 1 then m3 else 1) := by
        intro e
        set a := if e.1 % 2 == 1 then g₁ else 0
        set b := if (e.1 / 2) % 2 == 1 then g₂ else 0
        set c := if e.1 / 4 == 1 then g₃ else 0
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
        simp only [G_mat, S_fn, tripleProdSign, tripleProdBaseSign, tripleProdIdx, a, b, c, f1, f2, f3]
        congr 1; push_cast; ring
      intro a b
      rw [hG_pow a, hG_pow b, hG_pow]
      have hc12 : (if (a.1 / 2) % 2 == 1 then m2 else 1) * (if b.1 % 2 == 1 then m1 else 1) =
          (if b.1 % 2 == 1 then m1 else 1) * (if (a.1 / 2) % 2 == 1 then m2 else 1) := by
        split_ifs <;> simp [hm12]
      have hc13 : (if a.1 / 4 == 1 then m3 else 1) * (if b.1 % 2 == 1 then m1 else 1) =
          (if b.1 % 2 == 1 then m1 else 1) * (if a.1 / 4 == 1 then m3 else 1) := by
        split_ifs <;> simp [hm13]
      have hc23 : (if a.1 / 4 == 1 then m3 else 1) * (if (b.1 / 2) % 2 == 1 then m2 else 1) =
          (if (b.1 / 2) % 2 == 1 then m2 else 1) * (if a.1 / 4 == 1 then m3 else 1) := by
        split_ifs <;> simp [hm23]
      have hrearr :
          ((if a.1 % 2 == 1 then m1 else 1) * (if (a.1 / 2) % 2 == 1 then m2 else 1) * (if a.1 / 4 == 1 then m3 else 1)) *
          ((if b.1 % 2 == 1 then m1 else 1) * (if (b.1 / 2) % 2 == 1 then m2 else 1) * (if b.1 / 4 == 1 then m3 else 1)) =
          ((if a.1 % 2 == 1 then m1 else 1) * (if b.1 % 2 == 1 then m1 else 1)) *
          ((if (a.1 / 2) % 2 == 1 then m2 else 1) * (if (b.1 / 2) % 2 == 1 then m2 else 1)) *
          ((if a.1 / 4 == 1 then m3 else 1) * (if b.1 / 4 == 1 then m3 else 1)) := by
        calc
          _ = (if a.1 % 2 == 1 then m1 else 1) * (if (a.1 / 2) % 2 == 1 then m2 else 1) *
              ((if a.1 / 4 == 1 then m3 else 1) * (if b.1 % 2 == 1 then m1 else 1)) *
              (if (b.1 / 2) % 2 == 1 then m2 else 1) * (if b.1 / 4 == 1 then m3 else 1) := by simp only [Matrix.mul_assoc]
          _ = (if a.1 % 2 == 1 then m1 else 1) *
              ((if (a.1 / 2) % 2 == 1 then m2 else 1) * (if b.1 % 2 == 1 then m1 else 1)) *
              ((if a.1 / 4 == 1 then m3 else 1) * (if (b.1 / 2) % 2 == 1 then m2 else 1)) *
              (if b.1 / 4 == 1 then m3 else 1) := by rw [hc13]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [hc12, hc23]; simp only [Matrix.mul_assoc]
      rw [hrearr]
      have hxb := xor3Nat_bits a.1 b.1
      have ha4 : a.1 / 4 = (a.1 / 4) % 2 := fin8_div4_mod2 a
      have hb4 : b.1 / 4 = (b.1 / 4) % 2 := fin8_div4_mod2 b
      have hx0 : (xor3 a b).1 % 2 = (a.1 + b.1) % 2 := hxb.1
      have hx1 : ((xor3 a b).1 / 2) % 2 = (a.1 / 2 + b.1 / 2) % 2 := hxb.2.1
      have hx2 : (xor3 a b).1 / 4 = (a.1 / 4 + b.1 / 4) % 2 := hxb.2.2.1
      rw [hx0, hx1, hx2, matrix_bit_mul m1 hm1sq a.1 b.1, matrix_bit_mul m2 hm2sq (a.1 / 2) (b.1 / 2)]
      have hm3 := matrix_bit_mul m3 hm3sq (a.1 / 4) (b.1 / 4)
      rw [← ha4, ← hb4] at hm3
      rw [hm3]
    have hsign_eq : ∀ f : Fin 8,
        tripleProdSign t1 t2 t3 m₁ m₂ m₃ f = tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ (phi f) := by
      intro f
      have hG_phi : G_mat (phi f) =
          (tripleProdSign t1 t2 t3 m₁ m₂ m₃ f : ℂ) • pauli64 (tripleProdIdx m₁ m₂ m₃ f) := by
        have hstep : G_mat (phi f) =
            G_mat (if f.1 % 2 == 1 then e₁.succ else 0) *
            G_mat (if (f.1 / 2) % 2 == 1 then e₂.succ else 0) *
            G_mat (if f.1 / 4 == 1 then e₃.succ else 0) := by
          rw [hG_mul, hG_mul]
        rw [hstep]
        have hG0 : G_mat 0 = 1 := by
          simp only [G_mat, S_fn, tripleProdIdx_zero, tripleProdSign_zero, pauli64_zero, Int.cast_one, one_smul]
        have hGe1 : G_mat e₁.succ = (boolSign t1 : ℂ) • pauli64 m₁ := by simp [G_mat, he₁, hbool_t1]
        have hGe2 : G_mat e₂.succ = (boolSign t2 : ℂ) • pauli64 m₂ := by simp [G_mat, he₂, hbool_t2]
        have hGe3 : G_mat e₃.succ = (boolSign t3 : ℂ) • pauli64 m₃ := by simp [G_mat, he₃, hbool_t3]
        set a := if f.1 % 2 == 1 then m₁ else 0
        set b := if (f.1 / 2) % 2 == 1 then m₂ else 0
        set c := if f.1 / 4 == 1 then m₃ else 0
        set f1 : Int := if f.1 % 2 == 1 then boolSign t1 else 1
        set f2 : Int := if (f.1 / 2) % 2 == 1 then boolSign t2 else 1
        set f3 : Int := if f.1 / 4 == 1 then boolSign t3 else 1
        have h1 : G_mat (if f.1 % 2 == 1 then e₁.succ else 0) = (f1 : ℂ) • pauli64 a := by
          by_cases hc : (f.1 % 2 == 1) = true <;> simp [hc, a, f1, hG0, hGe1, pauli64_zero]
        have h2 : G_mat (if (f.1 / 2) % 2 == 1 then e₂.succ else 0) = (f2 : ℂ) • pauli64 b := by
          by_cases hc : ((f.1 / 2) % 2 == 1) = true <;> simp [hc, b, f2, hG0, hGe2, pauli64_zero]
        have h3 : G_mat (if f.1 / 4 == 1 then e₃.succ else 0) = (f3 : ℂ) • pauli64 c := by
          by_cases hc : (f.1 / 4 == 1) = true <;> simp [hc, c, f3, hG0, hGe3, pauli64_zero]
        have hm_valid' := hm_valid
        simp only [isValidLagTriple, Bool.and_eq_true, Bool.not_eq_true'] at hm_valid'
        have hm12 : sympIP m₁ m₂ = false := hm_valid'.1.1.1.1.1.1.1.1.1
        have hm13 : sympIP m₁ m₃ = false := hm_valid'.1.1.1.1.1.1.1.1.2
        have hm23 : sympIP m₂ m₃ = false := hm_valid'.1.1.1.1.1.1.1.2
        have hab : sympIP a b = false := by
          by_cases hA : (f.1 % 2 == 1) = true <;> by_cases hB : ((f.1 / 2) % 2 == 1) = true <;>
            simp [a, b, hA, hB, sympIP_zero_left, sympIP_zero_right, hm12]
        have hac : sympIP a c = false := by
          by_cases hA : (f.1 % 2 == 1) = true <;> by_cases hC : (f.1 / 4 == 1) = true <;>
            simp [a, c, hA, hC, sympIP_zero_left, sympIP_zero_right, hm13]
        have hbc : sympIP b c = false := by
          by_cases hB : ((f.1 / 2) % 2 == 1) = true <;> by_cases hC : (f.1 / 4 == 1) = true <;>
            simp [b, c, hB, hC, sympIP_zero_left, sympIP_zero_right, hm23]
        have habc : sympIP (pauliXor a b) c = false := sympIP_xor_left a b c hac hbc
        rw [h1, h2, h3]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli64_mul_eq,
          iPow_eq_commSign a b hab, iPow_eq_commSign (pauliXor a b) c habc]
        simp only [tripleProdSign, tripleProdBaseSign, tripleProdIdx, a, b, c, f1, f2, f3]
        congr 1; push_cast; ring
      have hG_phi' : (tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ (phi f) : ℂ) • pauli64 (tripleProdIdx m₁ m₂ m₃ f) =
          (tripleProdSign t1 t2 t3 m₁ m₂ m₃ f : ℂ) • pauli64 (tripleProdIdx m₁ m₂ m₃ f) := by
        simpa [G_mat, hphi_eq f] using hG_phi
      have htr := congr_arg (fun M => (M * pauli64 (tripleProdIdx m₁ m₂ m₃ f)).trace) hG_phi'
      simp only [Matrix.smul_mul, Matrix.trace_smul, pauli64_mul_trace, ↓reduceIte, smul_eq_mul] at htr
      have hceq := mul_right_cancel₀ (by norm_num : (8 : ℂ) ≠ 0) htr
      exact_mod_cast hceq.symm
    have hsum_eq : (∑ e : Fin 7,
        let idx := tripleProdIdx g₁ g₂ g₃ e.succ
        let xval := if idx.1 = 0 then (0 : Int) else xStarInt ⟨idx.1 - 1, by omega⟩
        tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ e.succ * xval) = lagOverlapInt L j := by
      have hj1 : ((j.1 % 2) == 0) = t1 := by unfold j makeFin8; cases t1 <;> cases t2 <;> cases t3 <;> decide
      have hj2 : (((j.1 / 2) % 2) == 0) = t2 := by unfold j makeFin8; cases t1 <;> cases t2 <;> cases t3 <;> decide
      have hj3 : ((j.1 / 4) == 0) = t3 := by unfold j makeFin8; cases t1 <;> cases t2 <;> cases t3 <;> decide
      have hlag : lagOverlapInt L j = ∑ f : Fin 7,
          let idx := tripleProdIdx m₁ m₂ m₃ f.succ
          let xval := if idx.1 = 0 then (0 : Int) else xStarInt ⟨idx.1 - 1, by omega⟩
          tripleProdSign t1 t2 t3 m₁ m₂ m₃ f.succ * xval := by
        unfold lagOverlapInt lagOverlapTerm xStarAt64
        rw [hL_eq, hj1, hj2, hj3]
      rw [hlag]
      have hphi_nz : ∀ f : Fin 7, phi f.succ ≠ 0 := fun f h => Fin.succ_ne_zero f (hphi_inj (h.trans hphi0.symm))
      let phi7 : Fin 7 → Fin 7 := fun f => (phi f.succ).pred (hphi_nz f)
      have hphi7_inj : Function.Injective phi7 := by
        intro a b h
        have h1 : phi a.succ = phi b.succ := by
          have := congr_arg Fin.succ h; simpa [phi7] using this
        exact Fin.succ_inj.mp (hphi_inj h1)
      let e7 : Fin 7 ≃ Fin 7 := Equiv.ofBijective phi7 ((Finite.injective_iff_bijective).mp hphi7_inj)
      refine (Fintype.sum_equiv e7 _ _ fun f => ?_).symm
      have he_eq : (e7 f).succ = phi f.succ := Fin.succ_pred _ (hphi_nz f)
      have hidx : tripleProdIdx g₁ g₂ g₃ (e7 f).succ = tripleProdIdx m₁ m₂ m₃ f.succ := by
        rw [he_eq]; exact hphi_eq f.succ
      change tripleProdSign t1 t2 t3 m₁ m₂ m₃ f.succ * xStarAt64 (tripleProdIdx m₁ m₂ m₃ f.succ) =
        tripleProdSign s₁ s₂ s₃ g₁ g₂ g₃ (e7 f).succ * xStarAt64 (tripleProdIdx g₁ g₂ g₃ (e7 f).succ)
      rw [he_eq, ← hsign_eq f.succ, ← he_eq, hidx]
    rw [hsum_eq]
    exact lagOverlapInt_le_one L j

lemma xStar_dot_blochVec_le_one {ρ : Matrix (Fin 8) (Fin 8) ℂ} (hρ : ρ ∈ StabilizerStates3) :
    ∑ a : Fin 63, xStar a * blochVec ρ a ≤ 1 := by
  rcases hρ with ⟨s1, s2, s3, a1, b1, c1, a2, b2, c2, a3, b3, c3, hc12, hc13, hc23, hrho, htr⟩
  set g1 := tripleToPauliIdx (a1, b1, c1)
  set g2 := tripleToPauliIdx (a2, b2, c2)
  set g3 := tripleToPauliIdx (a3, b3, c3)
  have hp1 : pauli64 g1 = pauli3 a1 b1 c1 := by unfold pauli64; rw [tripleToPauliIdx_rightInv (a1, b1, c1)]
  have hp2 : pauli64 g2 = pauli3 a2 b2 c2 := by unfold pauli64; rw [tripleToPauliIdx_rightInv (a2, b2, c2)]
  have hp3 : pauli64 g3 = pauli3 a3 b3 c3 := by unfold pauli64; rw [tripleToPauliIdx_rightInv (a3, b3, c3)]
  have hs1 : signedPauli3 s1 a1 b1 c1 = (boolSign s1 : ℂ) • pauli64 g1 := by simp [signedPauli3, boolSign_cast, hp1]
  have hs2 : signedPauli3 s2 a2 b2 c2 = (boolSign s2 : ℂ) • pauli64 g2 := by simp [signedPauli3, boolSign_cast, hp2]
  have hs3 : signedPauli3 s3 a3 b3 c3 = (boolSign s3 : ℂ) • pauli64 g3 := by simp [signedPauli3, boolSign_cast, hp3]
  have h12 : sympIP g1 g2 = false := by
    rw [← pauli64_comm_iff]
    rw [hs1, hs2, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul] at hc12
    have hnz : ((boolSign s1 : ℂ) * (boolSign s2 : ℂ)) ≠ 0 := by cases s1 <;> cases s2 <;> norm_num [boolSign]
    rw [mul_comm (boolSign s2 : ℂ) (boolSign s1 : ℂ)] at hc12
    exact smul_right_injective _ hnz hc12
  have h13 : sympIP g1 g3 = false := by
    rw [← pauli64_comm_iff]
    rw [hs1, hs3, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul] at hc13
    have hnz : ((boolSign s1 : ℂ) * (boolSign s3 : ℂ)) ≠ 0 := by cases s1 <;> cases s3 <;> norm_num [boolSign]
    rw [mul_comm (boolSign s3 : ℂ) (boolSign s1 : ℂ)] at hc13
    exact smul_right_injective _ hnz hc13
  have h23 : sympIP g2 g3 = false := by
    rw [← pauli64_comm_iff]
    rw [hs2, hs3, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul] at hc23
    have hnz : ((boolSign s2 : ℂ) * (boolSign s3 : ℂ)) ≠ 0 := by cases s2 <;> cases s3 <;> norm_num [boolSign]
    rw [mul_comm (boolSign s3 : ℂ) (boolSign s2 : ℂ)] at hc23
    exact smul_right_injective _ hnz hc23
  have hrho_exp : ρ = ((1 / 8 : ℂ) • ∑ e : Fin 8, (tripleProdSign s1 s2 s3 g1 g2 g3 e : ℂ) • pauli64 (tripleProdIdx g1 g2 g3 e)) := by
    rw [hrho, hs1, hs2, hs3, expand_triple_stabilizer s1 s2 s3 g1 g2 g3 h12 h13 h23]
  have htr_sum : (∑ e : Fin 8, if tripleProdIdx g1 g2 g3 e = 0 then tripleProdSign s1 s2 s3 g1 g2 g3 e else 0) = 1 := by
    have h1 : ρ.trace = ((∑ e : Fin 8, if tripleProdIdx g1 g2 g3 e = 0 then tripleProdSign s1 s2 s3 g1 g2 g3 e else 0 : Int) : ℂ) := by
      rw [hrho_exp, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
      have hterm : ∀ e : Fin 8,
          (((tripleProdSign s1 s2 s3 g1 g2 g3 e : ℂ) • pauli64 (tripleProdIdx g1 g2 g3 e))).trace =
          8 * (if tripleProdIdx g1 g2 g3 e = 0 then (tripleProdSign s1 s2 s3 g1 g2 g3 e : ℂ) else 0) := by
        intro e
        rw [Matrix.trace_smul, smul_eq_mul]
        have ht := pauli64_mul_trace (tripleProdIdx g1 g2 g3 e) 0
        rw [pauli64_zero, Matrix.mul_one] at ht
        rw [ht]
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum]
      have h8 : (1 / 8 : ℂ) * (8 * ∑ e : Fin 8, if tripleProdIdx g1 g2 g3 e = 0 then (tripleProdSign s1 s2 s3 g1 g2 g3 e : ℂ) else 0) =
          ∑ e : Fin 8, if tripleProdIdx g1 g2 g3 e = 0 then (tripleProdSign s1 s2 s3 g1 g2 g3 e : ℂ) else 0 := by ring
      rw [h8]
      push_cast
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [htr] at h1
    exact_mod_cast h1.symm
  have hv : isValidLagTriple g1 g2 g3 = true := by
    by_contra hnot
    have hex_d : ∃ d : Fin 8, d ≠ 0 ∧ tripleProdIdx g1 g2 g3 d = 0 := by
      simp only [isValidLagTriple, h12, h13, h23, Bool.not_false, Bool.true_and,
        Bool.and_eq_true, bne_iff_ne, not_and_or, not_not] at hnot
      rcases hnot with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
      · exact ⟨1, by decide, by simp [tripleProdIdx, pauliXor_zero_right]; exact Fin.ext h1⟩
      · exact ⟨2, by decide, by simp [tripleProdIdx, pauliXor_zero_left, pauliXor_zero_right]; exact Fin.ext h2⟩
      · exact ⟨4, by decide, by simp [tripleProdIdx, pauliXor_self, pauliXor_zero_left]; exact Fin.ext h3⟩
      · exact ⟨3, by decide, by simp [tripleProdIdx, h4, pauliXor_self]⟩
      · exact ⟨5, by decide, by simp [tripleProdIdx, pauliXor_zero_right, h5, pauliXor_self]⟩
      · exact ⟨6, by decide, by simp [tripleProdIdx, pauliXor_zero_left, h6, pauliXor_self]⟩
      · exact ⟨7, by decide, by simp [tripleProdIdx, h7, pauliXor_self]⟩
    obtain ⟨d, hd0, hd_ker⟩ := hex_d
    let K : Finset (Fin 8) := Finset.univ.filter fun e => tripleProdIdx g1 g2 g3 e = 0
    have hK_even : Even K.card := by
      have hxor_ker : ∀ e : Fin 8, tripleProdIdx g1 g2 g3 (xor3 e d) = 0 ↔ tripleProdIdx g1 g2 g3 e = 0 := by
        intro e; rw [tripleProdIdx_xor, hd_ker, pauliXor_zero_right]
      let K_lo := K.filter fun e => e.1 < (xor3 e d).1
      let K_hi := K.filter fun e => (xor3 e d).1 < e.1
      have hdisj : Disjoint K_lo K_hi := Finset.disjoint_filter.mpr fun e _ h1 h2 => by omega
      have hunion : K_lo ∪ K_hi = K := by
        ext e; simp only [K_lo, K_hi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
        · intro h
          have hne : e.1 ≠ (xor3 e d).1 := by
            intro heq
            have h1 : xor3 e d = e := Fin.ext heq.symm
            have h2 : d = 0 := by
              have := congr_arg (xor3 e) h1
              rw [← xor3_assoc, xor3_self, xor3_comm 0 d, xor3_zero] at this
              exact this
            exact hd0 h2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hgt⟩
      have hbij : K_lo.card = K_hi.card := by
        refine Finset.card_bij (fun e _ => xor3 e d) ?_ ?_ ?_
        · intro e he
          simp only [K_lo, K_hi, K, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          refine ⟨(hxor_ker e).mpr he.1, ?_⟩
          have hinv : xor3 (xor3 e d) d = e := by rw [xor3_assoc, xor3_self, xor3_zero]
          simpa [hinv] using he.2
        · intro a _ b _ heq
          have h2 := congr_arg (fun z => xor3 z d) heq
          simpa [xor3_assoc, xor3_self, xor3_zero] using h2
        · intro b hb
          simp only [K_hi, K, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨xor3 b d, ?_, by rw [xor3_assoc, xor3_self, xor3_zero]⟩
          simp only [K_lo, K, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(hxor_ker b).mpr hb.1, ?_⟩
          have hinv : xor3 (xor3 b d) d = b := by rw [xor3_assoc, xor3_self, xor3_zero]
          simpa [hinv] using hb.2
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
      exact ⟨K_hi.card, by ring⟩
    have hmod : (∑ e : Fin 8, if tripleProdIdx g1 g2 g3 e = 0 then tripleProdSign s1 s2 s3 g1 g2 g3 e else 0) % 2 = 0 := by
      have h1 : (∑ e : Fin 8, if tripleProdIdx g1 g2 g3 e = 0 then tripleProdSign s1 s2 s3 g1 g2 g3 e else 0) =
          ∑ e ∈ K, tripleProdSign s1 s2 s3 g1 g2 g3 e := by simp [K, Finset.sum_filter]
      rw [h1]
      have hodd : ∀ e ∈ K, ∃ k : Int, tripleProdSign s1 s2 s3 g1 g2 g3 e = 2 * k + 1 := by
        intro e _
        rcases tripleProdSign_pm s1 s2 s3 g1 g2 g3 e with h | h
        · exact ⟨0, by omega⟩
        · exact ⟨-1, by omega⟩
      have hsum_mod : (∑ e ∈ K, tripleProdSign s1 s2 s3 g1 g2 g3 e) % 2 = (K.card : Int) % 2 := by
        have h2 : ∑ e ∈ K, (tripleProdSign s1 s2 s3 g1 g2 g3 e - 1) =
            (∑ e ∈ K, tripleProdSign s1 s2 s3 g1 g2 g3 e) - (K.card : Int) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hdvd : (2 : Int) ∣ ∑ e ∈ K, (tripleProdSign s1 s2 s3 g1 g2 g3 e - 1) := by
          refine Finset.dvd_sum fun e he => ?_
          obtain ⟨k, hk⟩ := hodd e he
          exact ⟨k, by omega⟩
        obtain ⟨m, hm⟩ := hdvd
        omega
      rw [hsum_mod]
      obtain ⟨c, hc⟩ := hK_even
      omega
    omega
  have hbloch : ∀ a : Fin 63, blochVec ρ a =
      ((∑ e : Fin 7, if tripleProdIdx g1 g2 g3 e.succ = a.succ then tripleProdSign s1 s2 s3 g1 g2 g3 e.succ else 0 : Int) : ℝ) := by
    intro a
    unfold blochVec
    rw [hrho_exp, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Fin.sum_univ_succ]
    have h0 : (((tripleProdSign s1 s2 s3 g1 g2 g3 0 : ℂ) • pauli64 (tripleProdIdx g1 g2 g3 0)) * pauli64 a.succ).trace = 0 := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, tripleProdIdx_zero, pauli64_mul_trace]
      simp [(Fin.succ_ne_zero a).symm]
    rw [h0, zero_add]
    have hterm : ∀ e : Fin 7,
        (((tripleProdSign s1 s2 s3 g1 g2 g3 e.succ : ℂ) • pauli64 (tripleProdIdx g1 g2 g3 e.succ)) * pauli64 a.succ).trace =
        8 * (if tripleProdIdx g1 g2 g3 e.succ = a.succ then (tripleProdSign s1 s2 s3 g1 g2 g3 e.succ : ℂ) else 0) := by
      intro e
      rw [Matrix.smul_mul, Matrix.trace_smul, pauli64_mul_trace, smul_eq_mul]
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum]
    have h8 : (1 / 8 : ℂ) * (8 * ∑ e : Fin 7, if tripleProdIdx g1 g2 g3 e.succ = a.succ then (tripleProdSign s1 s2 s3 g1 g2 g3 e.succ : ℂ) else 0) =
        ((∑ e : Fin 7, if tripleProdIdx g1 g2 g3 e.succ = a.succ then tripleProdSign s1 s2 s3 g1 g2 g3 e.succ else 0 : Int) : ℂ) := by
      have hc : (1 / 8 : ℂ) * (8 * ∑ e : Fin 7, if tripleProdIdx g1 g2 g3 e.succ = a.succ then (tripleProdSign s1 s2 s3 g1 g2 g3 e.succ : ℂ) else 0) =
          ∑ e : Fin 7, if tripleProdIdx g1 g2 g3 e.succ = a.succ then (tripleProdSign s1 s2 s3 g1 g2 g3 e.succ : ℂ) else 0 := by ring
      rw [hc]; push_cast; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [h8, Complex.intCast_re]
  simp_rw [hbloch, xStar]
  norm_cast
  have hreidx : (∑ a : Fin 63, xStarInt a *
      ∑ e : Fin 7, if tripleProdIdx g1 g2 g3 e.succ = a.succ then tripleProdSign s1 s2 s3 g1 g2 g3 e.succ else 0) =
      ∑ e : Fin 7,
        let idx := tripleProdIdx g1 g2 g3 e.succ
        let xval := if idx.1 = 0 then (0 : Int) else xStarInt ⟨idx.1 - 1, by omega⟩
        tripleProdSign s1 s2 s3 g1 g2 g3 e.succ * xval := by
    have hinj := tripleProdIdx_injective_of_valid hv
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hne0 : tripleProdIdx g1 g2 g3 e.succ ≠ 0 := by
      intro h; exact Fin.succ_ne_zero e (hinj (h.trans (tripleProdIdx_zero g1 g2 g3).symm))
    have hne0_val : (tripleProdIdx g1 g2 g3 e.succ).1 ≠ 0 := fun h => hne0 (Fin.ext h)
    let a0 : Fin 63 := ⟨(tripleProdIdx g1 g2 g3 e.succ).1 - 1, by omega⟩
    have ha0 : a0.succ = tripleProdIdx g1 g2 g3 e.succ := Fin.ext (by simp [a0]; omega)
    rw [Finset.sum_eq_single a0]
    · simp only [ha0, ↓reduceIte, hne0_val, a0]; ring
    · intro b _ hba
      have hneq : tripleProdIdx g1 g2 g3 e.succ ≠ b.succ := by
        rw [← ha0]; intro h; exact hba (Fin.succ_inj.mp h).symm
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ a0) h
  rw [hreidx]
  exact any_valid_triple_overlap_le_one s1 s2 s3 g1 g2 g3 hv

/-- **SHARPNESS THEOREM (100% PROVED, 0 SORRY, 0 `native_decide`)**:
For every `ε > 0`, there exists a 3-qubit density matrix `ρ` with `Tr(ρ²) ≤ 2/15 + ε`
strictly outside `convexHull ℝ StabilizerStates3`! -/
theorem stab3_purity_threshold_sharp_impl :
    ∀ ε : ℝ, 0 < ε →
      ∃ ρ : Matrix (Fin 8) (Fin 8) ℂ,
        ρ.PosSemidef ∧ ρ.trace = 1 ∧
        (ρ * ρ).trace.re ≤ 2 / 15 + ε ∧
        ρ ∉ convexHull ℝ StabilizerStates3 := by
  intro ε hε
  let δ : ℝ := min (1 / 10) (40 * ε)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le1 : δ ≤ 1 / 10 := min_le_left _ _
  have hδ_le2 : δ ≤ 40 * ε := min_le_right _ _
  let r : Fin 63 → ℝ := fun a => ((1 + δ) / 15) * xStar a
  let ρ : Matrix (Fin 8) (Fin 8) ℂ := fromBloch r
  have hH : ρ.IsHermitian := fromBloch_isHermitian r
  have htr : ρ.trace = 1 := fromBloch_trace r
  have hr_sq : ∑ a : Fin 63, (r a) ^ 2 = (1 + δ) ^ 2 / 15 := by
    simp only [r, mul_pow, ← Finset.mul_sum, xStar_norm_sq]
    ring
  have hpur : (ρ * ρ).trace.re = 2 / 15 + (2 * δ + δ ^ 2) / 120 := by
    rw [fromBloch_purity, hr_sq]; ring
  have hpur_le_eps : (ρ * ρ).trace.re ≤ 2 / 15 + ε := by
    rw [hpur]
    have : 2 * δ + δ ^ 2 ≤ 3 * δ := by nlinarith
    linarith
  have hpur_le_seventh : (ρ * ρ).trace.re ≤ 1 / 7 := by
    rw [hpur]; nlinarith
  have hpsd : ρ.PosSemidef := posSemidef_of_trace_one_purity_le_one_seventh hH htr hpur_le_seventh
  have hnot : ρ ∉ convexHull ℝ StabilizerStates3 := by
    intro hmem
    let W : Matrix (Fin 8) (Fin 8) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun M => ∑ a : Fin 63, xStar a * (M * pauli64 a.succ).trace.re
        map_add' := fun A B => by
          simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c A => by
          simp only [RingHom.id_apply]
          have h1 : ∀ a : Fin 63, ((c • A) * pauli64 a.succ).trace.re = c * (A * pauli64 a.succ).trace.re := by
            intro a
            have hsm : (c • A) * pauli64 a.succ = ((c : ℂ) • (A * pauli64 a.succ)) := by
              ext i j; simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc]
            rw [hsm, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
            ring
          simp_rw [h1, ← mul_assoc, mul_comm (xStar _) c, mul_assoc, ← Finset.mul_sum]
          rfl }
    have hconv : Convex ℝ { M : Matrix (Fin 8) (Fin 8) ℂ | W M ≤ 1 } := by
      intro A hA B hB u v hu hv huv
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hA hB ⊢
      nlinarith
    have hsub : StabilizerStates3 ⊆ { M : Matrix (Fin 8) (Fin 8) ℂ | W M ≤ 1 } := by
      intro M hM
      exact xStar_dot_blochVec_le_one hM
    have hle1 : W ρ ≤ 1 := convexHull_min hsub hconv hmem
    have hW_rho : W ρ = 1 + δ := by
      change ∑ a : Fin 63, xStar a * blochVec (fromBloch r) a = 1 + δ
      simp_rw [blochVec_fromBloch]
      have hcalc : ∑ a : Fin 63, xStar a * r a = ((1 + δ) / 15) * ∑ a : Fin 63, (xStar a) ^ 2 := by
        simp only [r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hcalc, xStar_norm_sq]; ring
    linarith
  exact ⟨ρ, hpsd, htr, hpur_le_eps, hnot⟩

end Stab3Purity
