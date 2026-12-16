module

public import Stab3Purity.CommutantEngine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open BigOperators Finset

namespace Stab3Purity

/-! # Zero-Division Shift-Only Chunked Kronecker Engine (`<<<`, `>>>`, `&&&`) -/

/-- Structural binary exponentiation for `2 ^ e` (`O(log e)` pure GMP `Nat.mul`; zero `exponentiation.threshold` limit). -/
def pow2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e =>
    if e == 0 then 1
    else
      let h := pow2Fuel f (e / 2)
      if e % 2 == 0 then h * h else 2 * (h * h)

def pow2Fast (e : ℕ) : ℕ := pow2Fuel 20 e

lemma pow2Fuel_eq : ∀ (f e : ℕ), e < 2 ^ f → pow2Fuel f e = 2 ^ e := by
  intro f
  induction f with
  | zero =>
    intro e he
    have he0 : e = 0 := by simp at he; omega
    subst he0; rfl
  | succ f ih =>
    intro e he
    unfold pow2Fuel
    by_cases hz : e = 0
    · subst hz; rfl
    · have hbz : (e == 0) = false := beq_false_of_ne hz
      simp only [hbz, Bool.false_eq_true, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ f := by rw [pow_succ, mul_two] at he; omega
      have hih := ih (e / 2) hhalf
      rw [hih, ← pow_add]
      by_cases hev : e % 2 = 0
      · have hbe : (e % 2 == 0) = true := beq_iff_eq.mpr hev
        simp only [hbe, ↓reduceIte]
        exact congrArg (2 ^ ·) (by omega)
      · have hbe : (e % 2 == 0) = false := beq_false_of_ne hev
        simp only [hbe, Bool.false_eq_true, ↓reduceIte]
        rw [← pow_succ']
        exact congrArg (2 ^ ·) (by omega)

lemma pow2Fast_eq (e : ℕ) (he : e < 2 ^ 20) : pow2Fast e = 2 ^ e :=
  pow2Fuel_eq 20 e he

/-- Pure bit-shift Kronecker packing of `f` on `[lo, hi)` with bit-width `b` per slot (spec definition). -/
def kronShiftPack (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, hi => if lo < hi then f lo else 0
  | k + 1, lo, hi =>
    let half := 2 ^ k
    let mid := lo + half
    if hi ≤ mid then kronShiftPack b f k lo hi
    else kronShiftPack b f k lo mid + kronShiftPack b f k mid hi * 2 ^ (b * half)

lemma kronShiftPack_spec (b : ℕ) (f : ℕ → ℕ) :
    ∀ (k lo hi : ℕ), lo ≤ hi → hi ≤ lo + 2 ^ k →
      kronShiftPack b f k lo hi = ∑ j ∈ Finset.Ico lo hi, f j * (2 ^ b) ^ (j - lo) := by
  intro k
  induction k with
  | zero =>
    intro lo hi hle hhi
    unfold kronShiftPack
    by_cases hlt : lo < hi
    · have heq : hi = lo + 1 := by simp at hhi; omega
      subst heq
      have hico : Finset.Ico lo (lo + 1) = {lo} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      simp [hlt, hico]
    · have heq : hi = lo := by omega
      subst heq
      simp
  | succ k ih =>
    intro lo hi hle hhi
    unfold kronShiftPack
    dsimp only
    have h2p : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    by_cases hmid : hi ≤ lo + 2 ^ k
    · simp only [hmid, ↓reduceIte]
      exact ih lo hi hle hmid
    · simp only [hmid, ↓reduceIte]
      have h1 := ih lo (lo + 2 ^ k) (Nat.le_add_right _ _) (le_refl _)
      have h2 := ih (lo + 2 ^ k) hi (by omega) (by rw [h2p] at hhi; omega)
      rw [h1, h2]
      have hpow : 2 ^ (b * 2 ^ k) = (2 ^ b) ^ (2 ^ k) := pow_mul 2 b (2 ^ k)
      rw [hpow]
      have hsplit : ∑ j ∈ Finset.Ico lo hi, f j * (2 ^ b) ^ (j - lo) =
          (∑ j ∈ Finset.Ico lo (lo + 2 ^ k), f j * (2 ^ b) ^ (j - lo)) +
          ∑ j ∈ Finset.Ico (lo + 2 ^ k) hi, f j * (2 ^ b) ^ (j - lo) :=
        (Finset.sum_Ico_consecutive (fun j => f j * (2 ^ b) ^ (j - lo)) (Nat.le_add_right _ _) (by omega)).symm
      rw [hsplit]
      refine congrArg (_ + ·) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjge : lo + 2 ^ k ≤ j := (Finset.mem_Ico.mp hj).1
      calc f j * (2 ^ b) ^ (j - (lo + 2 ^ k)) * (2 ^ b) ^ (2 ^ k)
          = f j * ((2 ^ b) ^ (j - (lo + 2 ^ k)) * (2 ^ b) ^ (2 ^ k)) := by ring
        _ = f j * (2 ^ b) ^ (j - (lo + 2 ^ k) + 2 ^ k) := by rw [← pow_add]
        _ = f j * (2 ^ b) ^ (j - lo) := by congr 2; omega

/-- Bridge between precomputed-power `kronPackList` (`makePow2List (pow2Fast b) k []`) and `kronShiftPack`! -/
lemma kronPackList_makePow2_eq (b : ℕ) (hb : b < 2 ^ 20) (f : ℕ → ℕ) (k lo hi : ℕ)
    (hle : lo ≤ hi) (hhi : hi ≤ lo + 2 ^ k) :
    kronPackList f (makePow2List (pow2Fast b) k []) lo hi = kronShiftPack b f k lo hi := by
  have hml := makePow2List_spec (pow2Fast b) k [] (fun _ hi => by simp at hi)
  simp only [List.length_nil, pow_zero, pow_one, add_zero] at hml
  rw [kronPackList_spec f (pow2Fast b) _ hml.2 lo hi hle (by rw [hml.1]; exact hhi),
      kronShiftPack_spec b f k lo hi hle hhi, pow2Fast_eq b hb]

/-- Extract exact chunk dot product using precomputed `B = 2^b` and `powBm1 = 2^(b*(m-1))` (ZERO `Nat.pow`!). -/
def kronShiftDotFast (B powBm1 pF pG : ℕ) : ℕ :=
  ((pF * pG) / powBm1) % B

/-- Extract exact chunk dot product using ONLY GMP kernel primitives (`Nat.mul`, `Nat.pow`, `Nat.div`, `Nat.mod`). -/
def kronShiftDot (b m : ℕ) (pF pG : ℕ) : ℕ :=
  ((pF * pG) / 2 ^ (b * (m - 1))) % 2 ^ b

lemma kronShiftDotFast_eq (b m B powBm1 pF pG : ℕ)
    (hB : B = 2 ^ b) (hP : powBm1 = 2 ^ (b * (m - 1))) :
    kronShiftDotFast B powBm1 pF pG = kronShiftDot b m pF pG := by
  unfold kronShiftDotFast kronShiftDot
  rw [hB, hP]

lemma kronShiftDot_eq_div_mod (b m : ℕ) (pF pG : ℕ) :
    kronShiftDot b m pF pG = ((pF * pG) / (2 ^ b) ^ (m - 1)) % (2 ^ b) := by
  unfold kronShiftDot
  rw [pow_mul]

/-- Exact signed dot product on a single chunk `[lo, hi)` of length `m = hi - lo ≤ 2 ^ k`! -/
lemma kronShiftDot_signed_chunk (b k lo hi M1 M2 : ℕ)
    (hlt : lo < hi) (hhi : hi ≤ lo + 2 ^ k)
    (a b_fn : ℕ → ℤ)
    (ha : ∀ j, lo ≤ j → j < hi → -(M1 : ℤ) < a j ∧ a j < (M1 : ℤ))
    (hb : ∀ j, lo ≤ j → j < hi → -(M2 : ℤ) < b_fn j ∧ b_fn j < (M2 : ℤ))
    (hB : (hi - lo) * (2 * M1) * (2 * M2) < 2 ^ b) :
    let m := hi - lo
    let f : ℕ → ℕ := fun j => (a j + (M1 : ℤ)).toNat
    let g : ℕ → ℕ := fun j => (b_fn j + (M2 : ℤ)).toNat
    let pF := kronShiftPack b f k lo hi
    let pG := kronShiftPack b (fun j => g (lo + hi - 1 - j)) k lo hi
    ((kronShiftDot b m pF pG : ℕ) : ℤ) =
      (∑ j ∈ Finset.Ico lo hi, a j * b_fn j) +
      (M2 : ℤ) * (∑ j ∈ Finset.Ico lo hi, a j) +
      (M1 : ℤ) * (∑ j ∈ Finset.Ico lo hi, b_fn j) +
      (m : ℤ) * (M1 : ℤ) * (M2 : ℤ) := by
  intro m f g pF pG
  have hm_pos : 0 < m := by omega
  let a' : Fin m → ℤ := fun i => a (lo + i.1)
  let b' : Fin m → ℤ := fun i => b_fn (lo + i.1)
  have ha' : ∀ i : Fin m, -(M1 : ℤ) < a' i ∧ a' i < (M1 : ℤ) := fun i => ha (lo + i.1) (by omega) (by have := i.2; omega)
  have hb' : ∀ i : Fin m, -(M2 : ℤ) < b' i ∧ b' i < (M2 : ℤ) := fun i => hb (lo + i.1) (by omega) (by have := i.2; omega)
  have hpF : pF = kronPack (2 ^ b) (fun i : Fin m => (a' i + (M1 : ℤ)).toNat) := by
    dsimp only [pF]
    rw [kronShiftPack_spec b f k lo hi (by omega) hhi]
    unfold kronPack
    refine Finset.sum_bij (fun j hj => (⟨j - lo, by have := Finset.mem_Ico.mp hj; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x hx y hy h
      have hx' := Finset.mem_Ico.mp hx; have hy' := Finset.mem_Ico.mp hy
      have hv := congr_arg Fin.val h; dsimp only at hv; omega
    · intro i _
      refine ⟨lo + i.1, Finset.mem_Ico.mpr ⟨by omega, by have := i.2; omega⟩, Fin.ext (by dsimp only; omega)⟩
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      have heq : lo + (j - lo) = j := by omega
      simp only [f, a', heq]
  have hpG : pG = kronPackRev (2 ^ b) (fun i : Fin m => (b' i + (M2 : ℤ)).toNat) := by
    dsimp only [pG]
    rw [kronShiftPack_spec b _ k lo hi (by omega) hhi]
    unfold kronPackRev
    refine Finset.sum_bij (fun j hj => (⟨hi - 1 - j, by have := Finset.mem_Ico.mp hj; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x hx y hy h
      have hx' := Finset.mem_Ico.mp hx; have hy' := Finset.mem_Ico.mp hy
      have hv := congr_arg Fin.val h; dsimp only at hv; omega
    · intro i _
      refine ⟨hi - 1 - i.1, Finset.mem_Ico.mpr ⟨by have := i.2; omega, by omega⟩, Fin.ext (by dsimp only; have := i.2; omega)⟩
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      have heq1 : lo + (hi - 1 - j) = lo + hi - 1 - j := by omega
      have heq2 : m - 1 - (hi - 1 - j) = j - lo := by omega
      simp only [g, b', heq1, heq2]
  rw [kronShiftDot_eq_div_mod, hpF, hpG]
  have hmain := kronecker_signed_dot_eq_asym hm_pos (2 ^ b) M1 M2 a' b' ha' hb' hB
  dsimp only at hmain
  rw [hmain]
  have hsum_eq : ∀ (F : ℕ → ℤ), ∑ i : Fin m, F (lo + i.1) = ∑ j ∈ Finset.Ico lo hi, F j := by
    intro F
    refine Finset.sum_bij (fun (i : Fin m) _ => lo + i.1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_Ico.mpr ⟨by omega, by have := i.2; omega⟩
    · intro x _ y _ h; exact Fin.ext (by omega)
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      exact ⟨⟨j - lo, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hsum_eq (fun j => a j * b_fn j), hsum_eq a, hsum_eq b_fn]

/-- Exact signed dot product on `[lo, hi)` accumulated recursively across chunks of size `2 ^ c_bits`! -/
def kronChunkSum (b c_bits : ℕ) (fPack gPack : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, hi =>
    if lo < hi then kronShiftDot b (hi - lo) (fPack lo hi) (gPack lo hi) else 0
  | k + 1, lo, hi =>
    let mid := lo + 2 ^ (k + c_bits)
    if hi ≤ mid then kronChunkSum b c_bits fPack gPack k lo hi
    else kronChunkSum b c_bits fPack gPack k lo mid + kronChunkSum b c_bits fPack gPack k mid hi

lemma kronChunkSum_spec (b c_bits M1 M2 : ℕ) (a b_fn : ℕ → ℤ)
    (fPack gPack : ℕ → ℕ → ℕ)
    (hfPack : ∀ lo hi, lo < hi → hi ≤ lo + 2 ^ c_bits →
      fPack lo hi = kronShiftPack b (fun j => (a j + (M1 : ℤ)).toNat) c_bits lo hi)
    (hgPack : ∀ lo hi, lo < hi → hi ≤ lo + 2 ^ c_bits →
      gPack lo hi = kronShiftPack b (fun j => (b_fn (lo + hi - 1 - j) + (M2 : ℤ)).toNat) c_bits lo hi)
    (hB : (2 ^ c_bits) * (2 * M1) * (2 * M2) < 2 ^ b) :
    ∀ (k lo hi : ℕ), lo ≤ hi → hi ≤ lo + 2 ^ (k + c_bits) →
      (∀ j, lo ≤ j → j < hi → -(M1 : ℤ) < a j ∧ a j < (M1 : ℤ)) →
      (∀ j, lo ≤ j → j < hi → -(M2 : ℤ) < b_fn j ∧ b_fn j < (M2 : ℤ)) →
      ((kronChunkSum b c_bits fPack gPack k lo hi : ℕ) : ℤ) =
        (∑ j ∈ Finset.Ico lo hi, a j * b_fn j) +
        (M2 : ℤ) * (∑ j ∈ Finset.Ico lo hi, a j) +
        (M1 : ℤ) * (∑ j ∈ Finset.Ico lo hi, b_fn j) +
        ((hi - lo : ℕ) : ℤ) * (M1 : ℤ) * (M2 : ℤ) := by
  intro k
  induction k with
  | zero =>
    intro lo hi hle hhi ha hb
    unfold kronChunkSum
    simp only [Nat.zero_add] at hhi
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      rw [hfPack lo hi hlt hhi, hgPack lo hi hlt hhi]
      have hB' : (hi - lo) * (2 * M1) * (2 * M2) < 2 ^ b := by
        have h1 : hi - lo ≤ 2 ^ c_bits := by omega
        have h2 : (hi - lo) * (2 * M1) ≤ 2 ^ c_bits * (2 * M1) := Nat.mul_le_mul_right _ h1
        have h3 : (hi - lo) * (2 * M1) * (2 * M2) ≤ 2 ^ c_bits * (2 * M1) * (2 * M2) := Nat.mul_le_mul_right _ h2
        omega
      exact kronShiftDot_signed_chunk b c_bits lo hi M1 M2 hlt hhi a b_fn ha hb hB'
    · have heq : hi = lo := by omega
      subst heq; simp
  | succ k ih =>
    intro lo hi hle hhi ha hb
    unfold kronChunkSum
    dsimp only
    have h2p : 2 ^ (k + 1 + c_bits) = 2 ^ (k + c_bits) + 2 ^ (k + c_bits) := by
      have : k + 1 + c_bits = (k + c_bits) + 1 := by omega
      rw [this, pow_succ, mul_two]
    by_cases hmid : hi ≤ lo + 2 ^ (k + c_bits)
    · simp only [hmid, ↓reduceIte]
      exact ih lo hi hle hmid ha hb
    · simp only [hmid, ↓reduceIte]
      push_cast
      have h1 := ih lo (lo + 2 ^ (k + c_bits)) (Nat.le_add_right _ _) (le_refl _)
        (fun j h1 h2 => ha j h1 (by omega)) (fun j h1 h2 => hb j h1 (by omega))
      have h2 := ih (lo + 2 ^ (k + c_bits)) hi (by omega) (by rw [h2p] at hhi; omega)
        (fun j h1 h2 => ha j (by omega) h2) (fun j h1 h2 => hb j (by omega) h2)
      rw [h1, h2]
      have hsplit : ∀ F : ℕ → ℤ,
          (∑ j ∈ Finset.Ico lo (lo + 2 ^ (k + c_bits)), F j) + ∑ j ∈ Finset.Ico (lo + 2 ^ (k + c_bits)) hi, F j =
          ∑ j ∈ Finset.Ico lo hi, F j :=
        fun F => Finset.sum_Ico_consecutive F (Nat.le_add_right _ _) (by omega)
      have hlen : ((lo + 2 ^ (k + c_bits) - lo : ℕ) : ℤ) + ((hi - (lo + 2 ^ (k + c_bits)) : ℕ) : ℤ) = ((hi - lo : ℕ) : ℤ) := by
        have : (lo + 2 ^ (k + c_bits) - lo) + (hi - (lo + 2 ^ (k + c_bits))) = hi - lo := by omega
        exact_mod_cast this
      rw [← hsplit (fun j => a j * b_fn j), ← hsplit a, ← hsplit b_fn, ← hlen]
      ring

/-- Fast depth-`k` pure-`ℤ` range sum (for row sums `∑ j, a j` in `kronChunkSum`!). -/
def sumIntPow2 (f : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, lo, hi => if lo < hi then f lo else 0
  | k + 1, lo, hi =>
    let mid := lo + 2 ^ k
    if hi ≤ mid then sumIntPow2 f k lo hi
    else sumIntPow2 f k lo mid + sumIntPow2 f k mid hi

lemma sumIntPow2_spec (f : ℕ → ℤ) :
    ∀ (k lo hi : ℕ), lo ≤ hi → hi ≤ lo + 2 ^ k →
      sumIntPow2 f k lo hi = ∑ j ∈ Finset.Ico lo hi, f j := by
  intro k
  induction k with
  | zero =>
    intro lo hi hle hhi
    unfold sumIntPow2
    by_cases hlt : lo < hi
    · have heq : hi = lo + 1 := by simp at hhi; omega
      subst heq
      have hico : Finset.Ico lo (lo + 1) = {lo} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      simp [hlt, hico]
    · have heq : hi = lo := by omega
      subst heq; simp
  | succ k ih =>
    intro lo hi hle hhi
    unfold sumIntPow2
    dsimp only
    have h2p : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    by_cases hmid : hi ≤ lo + 2 ^ k
    · simp only [hmid, ↓reduceIte]
      exact ih lo hi hle hmid
    · simp only [hmid, ↓reduceIte]
      rw [ih lo (lo + 2 ^ k) (Nat.le_add_right _ _) (le_refl _),
          ih (lo + 2 ^ k) hi (by omega) (by rw [h2p] at hhi; omega)]
      exact Finset.sum_Ico_consecutive f (Nat.le_add_right _ _) (by omega)

end Stab3Purity
