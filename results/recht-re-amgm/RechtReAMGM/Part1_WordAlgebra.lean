module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
open Matrix BigOperators Finset
open scoped ComplexOrder

namespace RechtReAMGM

/-! ## 1. Verbatim Definitions (Matching `Challenge.lean` Identically) -/

/-- Ordered distinct-index sum `∑_{σ : Fin m ↪ Fin n} ∏_{k < m} A_{σ(k)}`. -/
noncomputable def distinctWordSum (m : ℕ) {d n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜 :=
  ∑ σ : Fin m ↪ Fin n, (List.ofFn fun k => A (σ k)).prod

/-- Real part of the Hermitian quadratic form `vᴴ M v` (equals `vᵀ M v` when `𝕜 = ℝ`). -/
noncomputable def qForm {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) : ℝ :=
  RCLike.re (star v ⬝ᵥ (M *ᵥ v))

/-! ## 2. Pure-Kernel `Nat × Nat` Integer & Polynomial Reflection (Zero `native_decide`) -/

/-- Signed integer as `(pos, neg)` representing `(pos : ℝ) - (neg : ℝ)`. -/
abbrev NP := Nat × Nat

noncomputable def npVal (a : NP) : ℝ := (a.1 : ℝ) - (a.2 : ℝ)

@[inline] def npNorm (p n : Nat) : NP :=
  if Nat.ble p n then (0, Nat.sub n p) else (Nat.sub p n, 0)

@[inline] def npAdd (a b : NP) : NP :=
  npNorm (Nat.add a.1 b.1) (Nat.add a.2 b.2)

@[inline] def npSub (a b : NP) : NP :=
  npNorm (Nat.add a.1 b.2) (Nat.add a.2 b.1)

@[inline] def npNeg (a : NP) : NP := (a.2, a.1)

@[inline] def npMul (a b : NP) : NP :=
  npNorm (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2))
         (Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1))

@[inline] def npEq (a b : NP) : Bool :=
  Nat.beq (Nat.add a.1 b.2) (Nat.add b.1 a.2)

@[inline] def npLe (a b : NP) : Bool :=
  Nat.ble (Nat.add a.1 b.2) (Nat.add b.1 a.2)

@[inline] def npLt (a b : NP) : Bool :=
  Nat.ble (Nat.succ (Nat.add a.1 b.2)) (Nat.add b.1 a.2)

lemma npVal_norm (p n : Nat) : npVal (npNorm p n) = (p : ℝ) - (n : ℝ) := by
  unfold npNorm npVal
  cases h : Nat.ble p n with
  | true =>
    have hle : p ≤ n := Nat.le_of_ble_eq_true h
    simp only [↓reduceIte, Nat.cast_zero, zero_sub, Nat.sub_eq, Nat.cast_sub hle]
    ring
  | false =>
    have hgt : n ≤ p := le_of_lt (Nat.lt_of_not_le (fun hle => by
      rw [Nat.ble_eq_true_of_le hle] at h; cases h))
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, sub_zero, Nat.sub_eq, Nat.cast_sub hgt]

lemma npVal_add (a b : NP) : npVal (npAdd a b) = npVal a + npVal b := by
  unfold npAdd; rw [npVal_norm]; unfold npVal
  simp only [Nat.add_eq, Nat.cast_add]; ring

lemma npVal_sub (a b : NP) : npVal (npSub a b) = npVal a - npVal b := by
  unfold npSub; rw [npVal_norm]; unfold npVal
  simp only [Nat.add_eq, Nat.cast_add]; ring

lemma npVal_neg (a : NP) : npVal (npNeg a) = -npVal a := by
  unfold npNeg npVal; ring

lemma npVal_mul (a b : NP) : npVal (npMul a b) = npVal a * npVal b := by
  unfold npMul; rw [npVal_norm]; unfold npVal
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]; ring

lemma npVal_eq {a b : NP} (h : npEq a b = true) : npVal a = npVal b := by
  unfold npEq at h
  have heq : a.1 + b.2 = b.1 + a.2 := Nat.eq_of_beq_eq_true h
  have hr : ((a.1 + b.2 : Nat) : ℝ) = ((b.1 + a.2 : Nat) : ℝ) := congrArg Nat.cast heq
  push_cast at hr; unfold npVal; linarith

lemma npVal_le {a b : NP} (h : npLe a b = true) : npVal a ≤ npVal b := by
  unfold npLe at h
  have hle : a.1 + b.2 ≤ b.1 + a.2 := Nat.le_of_ble_eq_true h
  have hr : ((a.1 + b.2 : Nat) : ℝ) ≤ ((b.1 + a.2 : Nat) : ℝ) := Nat.cast_le.mpr hle
  push_cast at hr; unfold npVal; linarith

lemma npVal_lt {a b : NP} (h : npLt a b = true) : npVal a < npVal b := by
  unfold npLt at h
  have hlt : a.1 + b.2 < b.1 + a.2 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)
  have hr : ((a.1 + b.2 : Nat) : ℝ) < ((b.1 + a.2 : Nat) : ℝ) := Nat.cast_lt.mpr hlt
  push_cast at hr; unfold npVal; linarith

/-- Univariate polynomial evaluation (Horner form, single-arg recursion for pure `rfl` reduction). -/
noncomputable def evalPolyNP : List NP → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => npVal c + x * evalPolyNP cs x

/-- Check all coefficients of a polynomial in `NP` are `≥ 0` (`a.2 ≤ a.1`). -/
def allNonnegNP : List NP → Bool
  | [] => true
  | c :: cs => Nat.ble c.2 c.1 && allNonnegNP cs

lemma evalPolyNP_nonneg_of_allNonneg {cs : List NP} {x : ℝ} (hx : 0 ≤ x)
    (h : allNonnegNP cs = true) : 0 ≤ evalPolyNP cs x := by
  induction cs with
  | nil => simp [evalPolyNP]
  | cons c cs ih =>
    simp only [allNonnegNP, Bool.and_eq_true] at h
    have hc : 0 ≤ npVal c := by
      have hle : (c.2 : ℝ) ≤ (c.1 : ℝ) := Nat.cast_le.mpr (Nat.le_of_ble_eq_true h.1)
      unfold npVal; linarith
    have hcs : 0 ≤ evalPolyNP cs x := ih h.2
    unfold evalPolyNP
    nlinarith

/-- Check all coefficients of a polynomial in `NP` are `= 0` (`a.1 == a.2`). -/
def allZeroNP : List NP → Bool
  | [] => true
  | c :: cs => Nat.beq c.1 c.2 && allZeroNP cs

lemma evalPolyNP_zero_of_allZero {cs : List NP} {x : ℝ}
    (h : allZeroNP cs = true) : evalPolyNP cs x = 0 := by
  induction cs with
  | nil => simp [evalPolyNP]
  | cons c cs ih =>
    simp only [allZeroNP, Bool.and_eq_true] at h
    have hc : npVal c = 0 := by
      have heq : (c.1 : ℝ) = (c.2 : ℝ) := congrArg Nat.cast (Nat.eq_of_beq_eq_true h.1)
      unfold npVal; linarith
    unfold evalPolyNP
    rw [hc, ih h.2]; ring

/-- Homogeneous bivariate polynomial evaluation `∑_{k} c_k u^k v^{len-1-k}` (for Bernstein intervals). -/
noncomputable def evalHomogNP : List NP → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: cs, u, v => npVal c * v ^ cs.length + u * evalHomogNP cs u v

lemma evalHomogNP_nonneg_of_allNonneg {cs : List NP} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : allNonnegNP cs = true) : 0 ≤ evalHomogNP cs u v := by
  induction cs with
  | nil => simp [evalHomogNP]
  | cons c cs ih =>
    simp only [allNonnegNP, Bool.and_eq_true] at h
    have hc : 0 ≤ npVal c := by
      have hle : (c.2 : ℝ) ≤ (c.1 : ℝ) := Nat.cast_le.mpr (Nat.le_of_ble_eq_true h.1)
      unfold npVal; linarith
    have hcs : 0 ≤ evalHomogNP cs u v := ih h.2
    unfold evalHomogNP
    have hvpow : 0 ≤ v ^ cs.length := pow_nonneg hv _
    nlinarith

/-! ## 3. General `[RCLike 𝕜]` Hermitian `qForm` Algebra & Diagonally-Dominant Congruence -/

lemma qForm_zero {d : ℕ} {𝕜 : Type*} [RCLike 𝕜] (v : Fin d → 𝕜) :
    qForm (0 : Matrix (Fin d) (Fin d) 𝕜) v = 0 := by
  unfold qForm; simp

lemma qForm_add {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    qForm (A + B) v = qForm A v + qForm B v := by
  unfold qForm
  rw [Matrix.add_mulVec, dotProduct_add, map_add]

lemma qForm_sub {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    qForm (A - B) v = qForm A v - qForm B v := by
  unfold qForm
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub]

lemma qForm_neg {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    qForm (-A) v = -qForm A v := by
  unfold qForm
  rw [Matrix.neg_mulVec, dotProduct_neg, map_neg]

lemma qForm_smul_real {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (r : ℝ) (A : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    qForm ((r : 𝕜) • A) v = r * qForm A v := by
  unfold qForm
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RCLike.re_ofReal_mul]

lemma qForm_sum {ι : Type*} {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    qForm (∑ i ∈ s, f i) v = ∑ i ∈ s, qForm (f i) v := by
  unfold qForm
  rw [Matrix.sum_mulVec, dotProduct_sum, map_sum]

lemma qForm_conjTranspose {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    qForm Aᴴ v = qForm A v := by
  unfold qForm
  have hstar : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (Aᴴ *ᵥ v) := by
    rw [star_dotProduct, star_star, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  rw [← hstar, RCLike.star_def, RCLike.conj_re]

lemma qForm_conj {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (P H : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    qForm (Pᴴ * H * P) v = qForm H (P *ᵥ v) := by
  unfold qForm
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, Matrix.mulVec_mulVec]

lemma qForm_posSemidef_nonneg {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix (Fin d) (Fin d) 𝕜} (hH : H.PosSemidef) (w : Fin d → 𝕜) :
    0 ≤ qForm H w := by
  unfold qForm
  have h0 : 0 ≤ star w ⬝ᵥ (H *ᵥ w) := hH.dotProduct_mulVec_nonneg w
  exact (RCLike.nonneg_iff.mp h0).1

lemma qForm_conj_nonneg {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix (Fin d) (Fin d) 𝕜} (hH : H.PosSemidef)
    (P : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    0 ≤ qForm (Pᴴ * H * P) v := by
  rw [qForm_conj]
  exact qForm_posSemidef_nonneg hH (P *ᵥ v)

lemma qForm_hermitian_cross {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix (Fin d) (Fin d) 𝕜} (hH : H.IsHermitian)
    (P Q : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    qForm (Qᴴ * H * P) v = qForm (Pᴴ * H * Q) v := by
  have hct : (Pᴴ * H * Q)ᴴ = Qᴴ * H * P := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hH.eq, Matrix.mul_assoc]
  rw [← hct]
  exact qForm_conjTranspose (Pᴴ * H * Q) v

lemma qForm_conj_add {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix (Fin d) (Fin d) 𝕜} (hH : H.IsHermitian)
    (P Q : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    qForm ((P + Q)ᴴ * H * (P + Q)) v =
      qForm (Pᴴ * H * P) v + qForm (Qᴴ * H * Q) v + 2 * qForm (Pᴴ * H * Q) v := by
  have hexp : (P + Q)ᴴ * H * (P + Q) =
      Pᴴ * H * P + Qᴴ * H * Q + (Pᴴ * H * Q + Qᴴ * H * P) := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    abel
  rw [hexp, qForm_add, qForm_add, qForm_add, qForm_hermitian_cross hH P Q v]
  ring

lemma qForm_conj_sub {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix (Fin d) (Fin d) 𝕜} (hH : H.IsHermitian)
    (P Q : Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    qForm ((P - Q)ᴴ * H * (P - Q)) v =
      qForm (Pᴴ * H * P) v + qForm (Qᴴ * H * Q) v - 2 * qForm (Pᴴ * H * Q) v := by
  have hexp : (P - Q)ᴴ * H * (P - Q) =
      Pᴴ * H * P + Qᴴ * H * Q - (Pᴴ * H * Q + Qᴴ * H * P) := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    abel
  rw [hexp, qForm_sub, qForm_add, qForm_add, qForm_hermitian_cross hH P Q v]
  ring

/-- Universal diagonally-dominant quadratic-form nonnegativity (for symmetric `W`). -/
lemma qForm_dd_nonneg {d k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix (Fin d) (Fin d) 𝕜} (hH : H.PosSemidef)
    (Q : Fin k → Matrix (Fin d) (Fin d) 𝕜)
    (W : Fin k → Fin k → ℝ)
    (hWsym : ∀ i j, W i j = W j i)
    (Wp Wm : Fin k → Fin k → ℝ)
    (hWp : ∀ i j, i < j → 0 ≤ Wp i j)
    (hWm : ∀ i j, i < j → 0 ≤ Wm i j)
    (hoff : ∀ i j, i < j → W i j = Wp i j - Wm i j)
    (hdiag : ∀ i,
      (∑ j ∈ univ.filter (fun j => i < j), (Wp i j + Wm i j)) +
      (∑ j ∈ univ.filter (fun j => j < i), (Wp j i + Wm j i)) ≤ W i i)
    (v : Fin d → 𝕜) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k, W i j * qForm ((Q i)ᴴ * H * Q j) v := by
  let q : Fin k → Fin k → ℝ := fun i j => qForm ((Q i)ᴴ * H * Q j) v
  have hqsym : ∀ i j, q j i = q i j := fun i j => qForm_hermitian_cross hH.1 (Q i) (Q j) v
  have hqdiag : ∀ i, 0 ≤ q i i := fun i => qForm_conj_nonneg hH (Q i) v
  let margin : Fin k → ℝ := fun i =>
    W i i - (∑ j ∈ univ.filter (fun j => i < j), (Wp i j + Wm i j)) -
      (∑ j ∈ univ.filter (fun j => j < i), (Wp j i + Wm j i))
  have hmargin : ∀ i, 0 ≤ margin i := fun i => by
    dsimp only [margin]; linarith [hdiag i]
  have hnonneg_rhs :
      0 ≤ (∑ i : Fin k, margin i * q i i) +
          (∑ i : Fin k, ∑ j ∈ univ.filter (fun j => i < j),
            (Wp i j * qForm ((Q i + Q j)ᴴ * H * (Q i + Q j)) v +
             Wm i j * qForm ((Q i - Q j)ᴴ * H * (Q i - Q j)) v)) := by
    apply add_nonneg
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hmargin i) (hqdiag i)
    · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      exact add_nonneg
        (mul_nonneg (hWp i j hij) (qForm_conj_nonneg hH (Q i + Q j) v))
        (mul_nonneg (hWm i j hij) (qForm_conj_nonneg hH (Q i - Q j) v))
  suffices hEq :
      (∑ i : Fin k, ∑ j : Fin k, W i j * q i j) =
      (∑ i : Fin k, margin i * q i i) +
      (∑ i : Fin k, ∑ j ∈ univ.filter (fun j => i < j),
        (Wp i j * qForm ((Q i + Q j)ᴴ * H * (Q i + Q j)) v +
         Wm i j * qForm ((Q i - Q j)ᴴ * H * (Q i - Q j)) v)) by
    linarith
  -- Expand each upper-triangular pair term
  have hpair : ∀ i : Fin k, ∀ j ∈ univ.filter (fun j => i < j),
      Wp i j * qForm ((Q i + Q j)ᴴ * H * (Q i + Q j)) v +
      Wm i j * qForm ((Q i - Q j)ᴴ * H * (Q i - Q j)) v =
      (Wp i j + Wm i j) * q i i + (Wp i j + Wm i j) * q j j + 2 * W i j * q i j := by
    intro i j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    rw [qForm_conj_add hH.1 (Q i) (Q j) v, qForm_conj_sub hH.1 (Q i) (Q j) v, hoff i j hij]
    dsimp only [q]
    ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hpair i)]
  -- Split LHS `∑ i, ∑ j, W i j * q i j` into `i = j`, `i < j`, `j < i`
  have hsplit : ∀ i : Fin k,
      (∑ j : Fin k, W i j * q i j) =
      W i i * q i i +
      (∑ j ∈ univ.filter (fun j => i < j), W i j * q i j) +
      (∑ j ∈ univ.filter (fun j => j < i), W j i * q j i) := by
    intro i
    have hunion : (univ : Finset (Fin k)) =
        insert i ((univ.filter (fun j => i < j)) ∪ (univ.filter (fun j => j < i))) := by
      ext j; simp only [mem_univ, mem_insert, mem_union, mem_filter, true_and, true_iff]
      rcases lt_trichotomy j i with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hdisj1 : i ∉ (univ.filter (fun j => i < j)) ∪ (univ.filter (fun j => j < i)) := by
      simp
    have hdisj2 : Disjoint (univ.filter (fun j => i < j)) (univ.filter (fun j => j < i)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact lt_asymm (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
    conv_lhs => rw [hunion]
    rw [Finset.sum_insert hdisj1, Finset.sum_union hdisj2]
    have hrev : ∑ j ∈ univ.filter (fun j => j < i), W i j * q i j =
        ∑ j ∈ univ.filter (fun j => j < i), W j i * q j i :=
      Finset.sum_congr rfl fun j _ => by rw [hWsym i j, hqsym i j]
    rw [hrev]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  -- Swap double sum over `j < i` to `i < j`
  have hswap : ∀ f : Fin k → Fin k → ℝ,
      (∑ i : Fin k, ∑ j ∈ univ.filter (fun j => j < i), f j i) =
      (∑ i : Fin k, ∑ j ∈ univ.filter (fun j => i < j), f i j) := by
    intro f
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap (fun a b => W a b * q a b)]
  rw [← hswap (fun a b => (Wp a b + Wm a b) * q b b)]
  have hm_expand :
      (∑ i : Fin k, margin i * q i i) =
      (∑ i : Fin k, W i i * q i i) -
      (∑ i : Fin k, ∑ j ∈ univ.filter (fun j => i < j), (Wp i j + Wm i j) * q i i) -
      (∑ i : Fin k, ∑ j ∈ univ.filter (fun j => j < i), (Wp j i + Wm j i) * q i i) := by
    dsimp only [margin]
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hm_expand]
  have h2 :
      (∑ i : Fin k, ∑ j ∈ univ.filter (fun j => i < j), 2 * W i j * q i j) =
      2 * (∑ i : Fin k, ∑ j ∈ univ.filter (fun j => i < j), W i j * q i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h2]
  ring

/-- Universal congruence lift: if `C` is lower-triangular with nonzero diagonal (`∀ i, C i i ≠ 0`)
and `W = C * M * Cᵀ` is diagonally dominant (`qForm_dd_nonneg`), then `M` itself gives a nonnegative
quadratic form for ANY `H.PosSemidef` and ANY `Q` (without ever inverting `C` symbolically!). -/
lemma qForm_congruence_dd_nonneg {d k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix (Fin d) (Fin d) 𝕜} (hH : H.PosSemidef)
    (Q : Fin k → Matrix (Fin d) (Fin d) 𝕜)
    (M C : Matrix (Fin k) (Fin k) ℝ)
    (hMsym : ∀ i j, M i j = M j i)
    (hClow : C.BlockTriangular OrderDual.toDual)
    (hCdiag : ∀ i, C i i ≠ 0)
    (Wp Wm : Fin k → Fin k → ℝ)
    (hWp : ∀ i j, i < j → 0 ≤ Wp i j)
    (hWm : ∀ i j, i < j → 0 ≤ Wm i j)
    (hoff : ∀ i j, i < j → (C * M * Cᵀ) i j = Wp i j - Wm i j)
    (hdiag : ∀ i,
      (∑ j ∈ univ.filter (fun j => i < j), (Wp i j + Wm i j)) +
      (∑ j ∈ univ.filter (fun j => j < i), (Wp j i + Wm j i)) ≤ (C * M * Cᵀ) i i)
    (v : Fin d → 𝕜) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k, M i j * qForm ((Q i)ᴴ * H * Q j) v := by
  have hdet_ne : C.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular C hClow]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hCdiag i
  have hunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hdet_ne
  let B : Matrix (Fin k) (Fin k) ℝ := C⁻¹
  have hBC : B * C = 1 := Matrix.nonsing_inv_mul C hunit
  have hCTBT : Cᵀ * Bᵀ = 1 := by
    rw [← Matrix.transpose_mul, hBC, Matrix.transpose_one]
  let W : Matrix (Fin k) (Fin k) ℝ := C * M * Cᵀ
  have hM_eq : M = B * W * Bᵀ := by
    dsimp only [W]
    calc M = 1 * M * 1 := by simp
      _ = (B * C) * M * (Cᵀ * Bᵀ) := by rw [hBC, hCTBT]
      _ = B * (C * M * Cᵀ) * Bᵀ := by simp [Matrix.mul_assoc]
  have hWsym : ∀ i j, W i j = W j i := by
    intro i j
    have hWT : Wᵀ = W := by
      dsimp only [W]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hMT : Mᵀ = M := by ext a b; exact hMsym b a
      rw [hMT, Matrix.mul_assoc]
    have := congrFun (congrFun hWT j) i
    simpa [Matrix.transpose_apply] using this
  -- Define `Q̃ r := ∑ a, (B a r : 𝕜) • Q a`
  let Qt : Fin k → Matrix (Fin d) (Fin d) 𝕜 := fun r => ∑ a : Fin k, (B a r : 𝕜) • Q a
  have hQt_qForm : ∀ r s : Fin k,
      qForm ((Qt r)ᴴ * H * Qt s) v =
      ∑ a : Fin k, ∑ b : Fin k, B a r * B b s * qForm ((Q a)ᴴ * H * Q b) v := by
    intro r s
    dsimp only [Qt]
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
    rw [qForm_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, qForm_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
    rw [qForm_smul_real, qForm_smul_real]; ring
  have hrewrite :
      (∑ i : Fin k, ∑ j : Fin k, M i j * qForm ((Q i)ᴴ * H * Q j) v) =
      (∑ r : Fin k, ∑ s : Fin k, W r s * qForm ((Qt r)ᴴ * H * Qt s) v) := by
    simp_rw [hQt_qForm, Finset.mul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext s; rw [Finset.sum_comm]
    -- Rearrange sums directly via `hM_eq`
    have hM_entry : ∀ a b : Fin k, M a b = ∑ r : Fin k, ∑ s : Fin k, B a r * W r s * B b s := by
      intro a b
      rw [hM_eq]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hM_entry, Finset.sum_mul]
    -- Both sides equal `∑ a, ∑ b, ∑ r, ∑ s, B a r * W r s * B b s * qForm ((Q a)ᴴ * H * Q b) v`
    have hrhs_re :
        (∑ s : Fin k, ∑ a : Fin k, ∑ r : Fin k, ∑ b : Fin k,
          W r s * (B a r * B b s * qForm ((Q a)ᴴ * H * Q b) v)) =
        (∑ a : Fin k, ∑ b : Fin k, ∑ r : Fin k, ∑ s : Fin k,
          B a r * W r s * B b s * qForm ((Q a)ᴴ * H * Q b) v) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun s _ => by ring
    exact hrhs_re.symm
  rw [hrewrite]
  exact qForm_dd_nonneg hH Qt (fun i j => W i j) hWsym Wp Wm hWp hWm hoff hdiag v

/-! ## 4. Pure-Kernel `NP` Polynomial Ring & Matrix Congruence DD Reflection -/

def polyScale (s : NP) : List NP → List NP
  | [] => []
  | c :: cs => npMul s c :: polyScale s cs

def polyAdd : List NP → List NP → List NP
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => npAdd a b :: polyAdd as bs

def polyNeg : List NP → List NP
  | [] => []
  | c :: cs => npNeg c :: polyNeg cs

def polySub (p q : List NP) : List NP := polyAdd p (polyNeg q)

def polyMul : List NP → List NP → List NP
  | [], _ => []
  | a :: as, bs => polyAdd (polyScale a bs) ((0, 0) :: polyMul as bs)

def polyPad : Nat → List NP → List NP
  | 0, p => p
  | n + 1, [] => (0, 0) :: polyPad n []
  | n + 1, c :: cs => c :: polyPad n cs

def polyShift (s : NP) : List NP → List NP
  | [] => []
  | c :: cs => polyAdd [c] (polyMul [s, (1, 0)] (polyShift s cs))

def polyPosPart : List NP → List NP
  | [] => []
  | c :: cs => (c.1, 0) :: polyPosPart cs

def polyNegPart : List NP → List NP
  | [] => []
  | c :: cs => (c.2, 0) :: polyNegPart cs

def polyAbsPart : List NP → List NP
  | [] => []
  | c :: cs => (Nat.add c.1 c.2, 0) :: polyAbsPart cs

def evalPolyNat : List NP → Nat → NP
  | [], _ => (0, 0)
  | c :: cs, x => npAdd c (npMul (x, 0) (evalPolyNat cs x))

def polyEq (p q : List NP) : Bool := allZeroNP (polySub p q)

def homogMulLin (a b : NP) (cs : List NP) : List NP :=
  polyAdd (polyScale a (cs ++ [(0, 0)])) (polyScale b ((0, 0) :: cs))

def homogPowSum : Nat → List NP
  | 0 => [(1, 0)]
  | n + 1 => homogMulLin (1, 0) (1, 0) (homogPowSum n)

def polyHomogAux (a b : NP) : List NP → List NP
  | [] => []
  | [c] => [c]
  | c :: d :: ds =>
      polyAdd (polyScale c (homogPowSum (d :: ds).length))
              (homogMulLin a b (polyHomogAux a b (d :: ds)))

lemma evalPolyNP_scale (s : NP) (p : List NP) (x : ℝ) :
    evalPolyNP (polyScale s p) x = npVal s * evalPolyNP p x := by
  induction p with
  | nil => simp [polyScale, evalPolyNP]
  | cons c cs ih =>
    simp only [polyScale, evalPolyNP, npVal_mul, ih]
    ring

lemma evalPolyNP_add (p q : List NP) (x : ℝ) :
    evalPolyNP (polyAdd p q) x = evalPolyNP p x + evalPolyNP q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPolyNP]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, evalPolyNP]
    | cons b bs =>
      simp only [polyAdd, evalPolyNP, npVal_add, ih]
      ring

lemma evalPolyNP_neg (p : List NP) (x : ℝ) :
    evalPolyNP (polyNeg p) x = -evalPolyNP p x := by
  induction p with
  | nil => simp [polyNeg, evalPolyNP]
  | cons c cs ih =>
    simp only [polyNeg, evalPolyNP, npVal_neg, ih]
    ring

lemma evalPolyNP_sub (p q : List NP) (x : ℝ) :
    evalPolyNP (polySub p q) x = evalPolyNP p x - evalPolyNP q x := by
  unfold polySub
  rw [evalPolyNP_add, evalPolyNP_neg]; ring

lemma evalPolyNP_mul (p q : List NP) (x : ℝ) :
    evalPolyNP (polyMul p q) x = evalPolyNP p x * evalPolyNP q x := by
  induction p with
  | nil => simp [polyMul, evalPolyNP]
  | cons a as ih =>
    simp only [polyMul, evalPolyNP_add, evalPolyNP_scale, evalPolyNP, ih]
    unfold npVal; simp only [Nat.cast_zero, sub_self, zero_add]
    ring

lemma evalPolyNP_pad (n : Nat) (p : List NP) (x : ℝ) :
    evalPolyNP (polyPad n p) x = evalPolyNP p x := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | nil =>
      simp only [polyPad, evalPolyNP, ih]
      unfold npVal; simp
    | cons c cs =>
      simp only [polyPad, evalPolyNP, ih]

lemma polyPad_length_of_le (n : Nat) (p : List NP) (h : p.length ≤ n) :
    (polyPad n p).length = n := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => rfl
    | cons _ _ => simp at h
  | succ n ih =>
    cases p with
    | nil => simp [polyPad, ih [] (Nat.zero_le n)]
    | cons c cs =>
      simp only [polyPad, List.length_cons]
      exact congrArg Nat.succ (ih cs (Nat.le_of_succ_le_succ h))

lemma evalPolyNP_shift (s : NP) (p : List NP) (t : ℝ) :
    evalPolyNP (polyShift s p) t = evalPolyNP p (t + npVal s) := by
  induction p with
  | nil => simp [polyShift, evalPolyNP]
  | cons c cs ih =>
    simp only [polyShift, evalPolyNP_add, evalPolyNP_mul, evalPolyNP, ih]
    unfold npVal; simp only [Nat.cast_one, Nat.cast_zero, sub_zero, mul_zero, add_zero]
    ring

lemma evalPolyNP_posPart_nonneg (p : List NP) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ evalPolyNP (polyPosPart p) x := by
  induction p with
  | nil => simp [polyPosPart, evalPolyNP]
  | cons c cs ih =>
    simp only [polyPosPart, evalPolyNP]
    have hc : 0 ≤ npVal (c.1, 0) := by unfold npVal; simp
    nlinarith

lemma evalPolyNP_negPart_nonneg (p : List NP) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ evalPolyNP (polyNegPart p) x := by
  induction p with
  | nil => simp [polyNegPart, evalPolyNP]
  | cons c cs ih =>
    simp only [polyNegPart, evalPolyNP]
    have hc : 0 ≤ npVal (c.2, 0) := by unfold npVal; simp
    nlinarith

lemma evalPolyNP_pos_sub_neg (p : List NP) (x : ℝ) :
    evalPolyNP p x = evalPolyNP (polyPosPart p) x - evalPolyNP (polyNegPart p) x := by
  induction p with
  | nil => simp [polyPosPart, polyNegPart, evalPolyNP]
  | cons c cs ih =>
    simp only [polyPosPart, polyNegPart, evalPolyNP, ih]
    unfold npVal; simp only [Nat.cast_zero, sub_zero]
    ring

lemma evalPolyNP_pos_add_neg (p : List NP) (x : ℝ) :
    evalPolyNP (polyAbsPart p) x = evalPolyNP (polyPosPart p) x + evalPolyNP (polyNegPart p) x := by
  induction p with
  | nil => simp [polyAbsPart, polyPosPart, polyNegPart, evalPolyNP]
  | cons c cs ih =>
    simp only [polyAbsPart, polyPosPart, polyNegPart, evalPolyNP, ih]
    unfold npVal; simp only [Nat.add_eq, Nat.cast_add, Nat.cast_zero, sub_zero]
    ring

lemma evalPolyNP_eq_of_polyEq {p q : List NP} (h : polyEq p q = true) (x : ℝ) :
    evalPolyNP p x = evalPolyNP q x := by
  have h0 : evalPolyNP (polySub p q) x = 0 := evalPolyNP_zero_of_allZero h
  rw [evalPolyNP_sub] at h0
  linarith

lemma npVal_evalPolyNat (p : List NP) (x : Nat) :
    npVal (evalPolyNat p x) = evalPolyNP p (x : ℝ) := by
  induction p with
  | nil => simp [evalPolyNat, evalPolyNP, npVal]
  | cons c cs ih =>
    simp only [evalPolyNat, evalPolyNP, npVal_add, npVal_mul, ih]
    unfold npVal; simp only [Nat.cast_zero, sub_zero]

lemma polyScale_length (s : NP) (p : List NP) : (polyScale s p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [polyScale, ih]

lemma polyNeg_length (p : List NP) : (polyNeg p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [polyNeg, ih]

lemma polyAdd_length_eq {p q : List NP} (h : p.length = q.length) :
    (polyAdd p q).length = p.length := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [polyAdd]
  | cons a as ih =>
    cases q with
    | nil => simp at h
    | cons b bs =>
      simp only [polyAdd, List.length_cons]
      exact congrArg Nat.succ (ih (Nat.succ.inj h))

lemma polyPosPart_length (p : List NP) : (polyPosPart p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [polyPosPart, ih]

lemma polyNegPart_length (p : List NP) : (polyNegPart p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [polyNegPart, ih]

lemma polyAbsPart_length (p : List NP) : (polyAbsPart p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [polyAbsPart, ih]

lemma evalHomogNP_scale (s : NP) (p : List NP) (u v : ℝ) :
    evalHomogNP (polyScale s p) u v = npVal s * evalHomogNP p u v := by
  induction p with
  | nil => simp [polyScale, evalHomogNP]
  | cons c cs ih =>
    simp only [polyScale, evalHomogNP, polyScale_length, npVal_mul, ih]
    ring

lemma evalHomogNP_add {p q : List NP} (h : p.length = q.length) (u v : ℝ) :
    evalHomogNP (polyAdd p q) u v = evalHomogNP p u v + evalHomogNP q u v := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [polyAdd, evalHomogNP]
  | cons a as ih =>
    cases q with
    | nil => simp at h
    | cons b bs =>
      have hlen : as.length = bs.length := Nat.succ.inj h
      simp only [polyAdd, evalHomogNP, polyAdd_length_eq hlen, hlen, npVal_add, ih hlen]
      ring

lemma evalHomogNP_neg (p : List NP) (u v : ℝ) :
    evalHomogNP (polyNeg p) u v = -evalHomogNP p u v := by
  induction p with
  | nil => simp [polyNeg, evalHomogNP]
  | cons c cs ih =>
    simp only [polyNeg, evalHomogNP, polyNeg_length, npVal_neg, ih]
    ring

lemma evalHomogNP_sub {p q : List NP} (h : p.length = q.length) (u v : ℝ) :
    evalHomogNP (polySub p q) u v = evalHomogNP p u v - evalHomogNP q u v := by
  unfold polySub
  rw [evalHomogNP_add (by rw [polyNeg_length]; exact h), evalHomogNP_neg]; ring

lemma evalHomogNP_append_zero (p : List NP) (u v : ℝ) :
    evalHomogNP (p ++ [(0, 0)]) u v = v * evalHomogNP p u v := by
  induction p with
  | nil =>
    simp only [List.nil_append, evalHomogNP]
    unfold npVal; simp
  | cons c cs ih =>
    simp only [List.cons_append, evalHomogNP, List.length_append, List.length_singleton, ih, pow_succ]
    ring

lemma evalHomogNP_cons_zero (p : List NP) (u v : ℝ) :
    evalHomogNP ((0, 0) :: p) u v = u * evalHomogNP p u v := by
  simp only [evalHomogNP]
  unfold npVal; simp

lemma homogMulLin_length (a b : NP) (p : List NP) :
    (homogMulLin a b p).length = p.length + 1 := by
  unfold homogMulLin
  rw [polyAdd_length_eq]
  · simp [polyScale_length]
  · simp [polyScale_length]

lemma evalHomogNP_homogMulLin (a b : NP) (p : List NP) (u v : ℝ) :
    evalHomogNP (homogMulLin a b p) u v = (npVal b * u + npVal a * v) * evalHomogNP p u v := by
  unfold homogMulLin
  have hlen : (polyScale a (p ++ [(0, 0)])).length = (polyScale b ((0, 0) :: p)).length := by
    simp [polyScale_length]
  rw [evalHomogNP_add hlen, evalHomogNP_scale, evalHomogNP_scale,
    evalHomogNP_append_zero, evalHomogNP_cons_zero]
  ring

lemma homogPowSum_length (n : Nat) : (homogPowSum n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [homogPowSum, homogMulLin_length, ih]

lemma evalHomogNP_homogPowSum (n : Nat) (u v : ℝ) :
    evalHomogNP (homogPowSum n) u v = (u + v) ^ n := by
  induction n with
  | zero =>
    simp only [homogPowSum, evalHomogNP, pow_zero]
    unfold npVal; simp
  | succ n ih =>
    simp only [homogPowSum, evalHomogNP_homogMulLin, ih, pow_succ]
    unfold npVal; simp only [Nat.cast_one, Nat.cast_zero, sub_zero]
    ring

lemma polyHomogAux_length (a b : NP) (p : List NP) :
    (polyHomogAux a b p).length = p.length := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      simp only [polyHomogAux]
      have hlen : (polyScale c (homogPowSum (d :: ds).length)).length =
                  (homogMulLin a b (polyHomogAux a b (d :: ds))).length := by
        rw [polyScale_length, homogPowSum_length, homogMulLin_length, ih]
      rw [polyAdd_length_eq hlen, polyScale_length, homogPowSum_length]
      rfl

lemma evalHomogNP_polyHomogAux (a b : NP) (p : List NP) (u v x : ℝ)
    (huv : u + v = npVal b - npVal a)
    (hlin : npVal b * u + npVal a * v = (npVal b - npVal a) * x) :
    evalHomogNP (polyHomogAux a b p) u v = (u + v) ^ (p.length - 1) * evalPolyNP p x := by
  induction p with
  | nil => simp [polyHomogAux, evalHomogNP, evalPolyNP]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [polyHomogAux, evalHomogNP, evalPolyNP, List.length_singleton, List.length_nil,
        Nat.sub_self, pow_zero, one_mul, mul_one, mul_zero, add_zero]
    | cons d ds =>
      simp only [polyHomogAux]
      have hlen : (polyScale c (homogPowSum (d :: ds).length)).length =
                  (homogMulLin a b (polyHomogAux a b (d :: ds))).length := by
        rw [polyScale_length, homogPowSum_length, homogMulLin_length, polyHomogAux_length]
      rw [evalHomogNP_add hlen, evalHomogNP_scale, evalHomogNP_homogPowSum,
        evalHomogNP_homogMulLin, ih, hlin, ← huv]
      simp only [List.length_cons, Nat.add_sub_cancel, evalPolyNP, pow_succ]
      ring

lemma evalHomogNP_posPart_nonneg (p : List NP) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ evalHomogNP (polyPosPart p) u v := by
  induction p with
  | nil => simp [polyPosPart, evalHomogNP]
  | cons c cs ih =>
    simp only [polyPosPart, evalHomogNP, polyPosPart_length]
    have hc : 0 ≤ npVal (c.1, 0) := by unfold npVal; simp
    have hvp : 0 ≤ v ^ cs.length := pow_nonneg hv _
    nlinarith

lemma evalHomogNP_negPart_nonneg (p : List NP) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ evalHomogNP (polyNegPart p) u v := by
  induction p with
  | nil => simp [polyNegPart, evalHomogNP]
  | cons c cs ih =>
    simp only [polyNegPart, evalHomogNP, polyNegPart_length]
    have hc : 0 ≤ npVal (c.2, 0) := by unfold npVal; simp
    have hvp : 0 ≤ v ^ cs.length := pow_nonneg hv _
    nlinarith

lemma evalHomogNP_pos_sub_neg (p : List NP) (u v : ℝ) :
    evalHomogNP p u v = evalHomogNP (polyPosPart p) u v - evalHomogNP (polyNegPart p) u v := by
  induction p with
  | nil => simp [polyPosPart, polyNegPart, evalHomogNP]
  | cons c cs ih =>
    simp only [polyPosPart, polyNegPart, evalHomogNP, polyPosPart_length, polyNegPart_length, ih]
    unfold npVal; simp only [Nat.cast_zero, sub_zero]
    ring

lemma evalHomogNP_pos_add_neg (p : List NP) (u v : ℝ) :
    evalHomogNP (polyAbsPart p) u v =
      evalHomogNP (polyPosPart p) u v + evalHomogNP (polyNegPart p) u v := by
  induction p with
  | nil => simp [polyAbsPart, polyPosPart, polyNegPart, evalHomogNP]
  | cons c cs ih =>
    simp only [polyAbsPart, polyPosPart, polyNegPart, evalHomogNP,
      polyAbsPart_length, polyPosPart_length, polyNegPart_length, ih]
    unfold npVal; simp only [Nat.add_eq, Nat.cast_add, Nat.cast_zero, sub_zero]
    ring

/-- Single-argument structural folds over `Fin k` for pure-kernel `rfl` reduction. -/
def foldFin {α : Type*} : (k : Nat) → (Fin k → α → α) → α → α
  | 0, _, acc => acc
  | k + 1, f, acc => foldFin k (fun i => f i.castSucc) (f (Fin.last k) acc)

def allFin : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p (Fin.last k) && allFin k (fun i => p i.castSucc)

lemma allFin_iff {k : Nat} {p : Fin k → Bool} :
    allFin k p = true ↔ ∀ i : Fin k, p i = true := by
  induction k with
  | zero =>
    simp only [allFin, true_iff]
    intro i; exact Fin.elim0 i
  | succ k ih =>
    simp only [allFin, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hlast, hcast⟩ i
      exact Fin.lastCases hlast hcast i
    · intro h
      exact ⟨h (Fin.last k), fun i => h i.castSucc⟩

lemma foldFin_polyAdd_eval {k : Nat} (f : Fin k → List NP) (acc : List NP) (x : ℝ) :
    evalPolyNP (foldFin k (fun i a => polyAdd (f i) a) acc) x =
      (∑ i : Fin k, evalPolyNP (f i) x) + evalPolyNP acc x := by
  induction k generalizing acc with
  | zero => simp [foldFin]
  | succ k ih =>
    simp only [foldFin, Fin.sum_univ_castSucc]
    rw [ih, evalPolyNP_add]
    ring

lemma foldFin_polyAdd_length {k L : Nat} (f : Fin k → List NP) (acc : List NP)
    (hf : ∀ i, (f i).length = L) (hacc : acc.length = L) :
    (foldFin k (fun i a => polyAdd (f i) a) acc).length = L := by
  induction k generalizing acc with
  | zero => exact hacc
  | succ k ih =>
    simp only [foldFin]
    apply ih (fun i => f i.castSucc) _ (fun i => hf i.castSucc)
    rw [polyAdd_length_eq (by rw [hf, hacc]), hf]

lemma foldFin_polyAdd_homog {k L : Nat} (f : Fin k → List NP) (acc : List NP)
    (hf : ∀ i, (f i).length = L) (hacc : acc.length = L) (u v : ℝ) :
    evalHomogNP (foldFin k (fun i a => polyAdd (f i) a) acc) u v =
      (∑ i : Fin k, evalHomogNP (f i) u v) + evalHomogNP acc u v := by
  induction k generalizing acc with
  | zero => simp [foldFin]
  | succ k ih =>
    simp only [foldFin, Fin.sum_univ_castSucc]
    have hstep : (polyAdd (f (Fin.last k)) acc).length = L := by
      rw [polyAdd_length_eq (by rw [hf, hacc]), hf]
    rw [ih (fun i => f i.castSucc) _ (fun i => hf i.castSucc) hstep,
      evalHomogNP_add (by rw [hf, hacc])]
    ring

lemma foldFin_npAdd_eval {k : Nat} (f : Fin k → NP) (acc : NP) :
    npVal (foldFin k (fun i a => npAdd (f i) a) acc) =
      (∑ i : Fin k, npVal (f i)) + npVal acc := by
  induction k generalizing acc with
  | zero => simp [foldFin]
  | succ k ih =>
    simp only [foldFin, Fin.sum_univ_castSucc]
    rw [ih, npVal_add]
    ring

/-- Polynomial matrix congruence `(C * M * Cᵀ) i j` computed purely in `List NP`
(skipping zero entries of lower-triangular `C`, ~4× faster!). -/
def matCongPoly (k : Nat) (C : Fin k → Fin k → NP) (M : Fin k → Fin k → List NP)
    (i j : Fin k) : List NP :=
  foldFin k (fun a accA =>
    let cia := C i a
    if npEq cia (0, 0) then accA
    else foldFin k (fun b accB =>
      let cjb := C j b
      if npEq cjb (0, 0) then accB
      else polyAdd (polyScale (npMul cia cjb) (M a b)) accB) accA) []

lemma polyAdd_length_le {a b : List NP} {L : Nat} (ha : a.length ≤ L) (hb : b.length ≤ L) :
    (polyAdd a b).length ≤ L := by
  induction a generalizing b L with
  | nil => simpa [polyAdd] using hb
  | cons x xs ih =>
    cases b with
    | nil => simpa [polyAdd] using ha
    | cons y ys =>
      cases L with
      | zero => simp at ha
      | succ L =>
        simp only [polyAdd, List.length_cons] at ha hb ⊢
        exact Nat.succ_le_succ (ih (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

lemma matCongPoly_length_le {k L : Nat} (C : Fin k → Fin k → NP) (M : Fin k → Fin k → List NP)
    (hM : ∀ a b : Fin k, (M a b).length ≤ L) (i j : Fin k) :
    (matCongPoly k C M i j).length ≤ L := by
  unfold matCongPoly
  have hinner : ∀ (m : Nat) (cia : NP) (g : Fin m → NP) (row : Fin m → List NP) (acc : List NP),
      (∀ b, (row b).length ≤ L) → acc.length ≤ L →
      (foldFin m (fun b accB =>
        if npEq (g b) (0, 0) then accB
        else polyAdd (polyScale (npMul cia (g b)) (row b)) accB) acc).length ≤ L := by
    intro m; induction m with
    | zero => intro _ _ _ acc _ hacc; exact hacc
    | succ m ih =>
      intro cia g row acc hrow hacc
      simp only [foldFin]
      apply ih cia (fun b => g b.castSucc) (fun b => row b.castSucc) _ (fun b => hrow b.castSucc)
      split
      · exact hacc
      · exact polyAdd_length_le (by rw [polyScale_length]; exact hrow _) hacc
  have houter : ∀ (m : Nat) (f : Fin m → NP) (rows : Fin m → Fin k → List NP) (acc : List NP),
      (∀ a b, (rows a b).length ≤ L) → acc.length ≤ L →
      (foldFin m (fun a accA =>
        if npEq (f a) (0, 0) then accA
        else foldFin k (fun b accB =>
          if npEq (C j b) (0, 0) then accB
          else polyAdd (polyScale (npMul (f a) (C j b)) (rows a b)) accB) accA) acc).length ≤ L := by
    intro m; induction m with
    | zero => intro _ _ acc _ hacc; exact hacc
    | succ m ih =>
      intro f rows acc hrows hacc
      simp only [foldFin]
      apply ih (fun a => f a.castSucc) (fun a => rows a.castSucc) _ (fun a => hrows a.castSucc)
      split
      · exact hacc
      · exact hinner k (f (Fin.last m)) (fun b => C j b) (rows (Fin.last m)) acc (hrows _) hacc
  exact houter k (fun a => C i a) M [] hM (Nat.zero_le L)

lemma evalPolyNP_matCongPoly {k : Nat} (C : Fin k → Fin k → NP) (M : Fin k → Fin k → List NP)
    (i j : Fin k) (x : ℝ) :
    evalPolyNP (matCongPoly k C M i j) x =
      (Matrix.of (fun r s => npVal (C r s)) *
       Matrix.of (fun r s => evalPolyNP (M r s) x) *
       (Matrix.of (fun r s => npVal (C r s)))ᵀ) i j := by
  unfold matCongPoly
  have hinner : ∀ (m : Nat) (cia : NP) (g : Fin m → NP) (row : Fin m → List NP) (accA : List NP),
      evalPolyNP (foldFin m (fun b accB =>
        if npEq (g b) (0, 0) then accB
        else polyAdd (polyScale (npMul cia (g b)) (row b)) accB) accA) x =
      (∑ b : Fin m, npVal cia * npVal (g b) * evalPolyNP (row b) x) + evalPolyNP accA x := by
    intro m; induction m with
    | zero => intro _ _ _ accA; simp [foldFin]
    | succ m ih =>
      intro cia g row accA
      simp only [foldFin, Fin.sum_univ_castSucc]
      by_cases h0 : npEq (g (Fin.last m)) (0, 0) = true
      · simp only [h0, ↓reduceIte]
        rw [ih cia (fun b => g b.castSucc) (fun b => row b.castSucc)]
        have hz : npVal (g (Fin.last m)) = 0 := by have := npVal_eq h0; simpa [npVal] using this
        rw [hz]; ring
      · have hf : npEq (g (Fin.last m)) (0, 0) = false := Bool.eq_false_iff.mpr h0
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [ih cia (fun b => g b.castSucc) (fun b => row b.castSucc),
          evalPolyNP_add, evalPolyNP_scale, npVal_mul]; ring
  have houter : ∀ (m : Nat) (f : Fin m → NP) (rows : Fin m → Fin k → List NP) (acc : List NP),
      evalPolyNP (foldFin m (fun a accA =>
        if npEq (f a) (0, 0) then accA
        else foldFin k (fun b accB =>
          if npEq (C j b) (0, 0) then accB
          else polyAdd (polyScale (npMul (f a) (C j b)) (rows a b)) accB) accA) acc) x =
      (∑ a : Fin m, ∑ b : Fin k, npVal (f a) * npVal (C j b) * evalPolyNP (rows a b) x) +
        evalPolyNP acc x := by
    intro m; induction m with
    | zero => intro _ _ acc; simp [foldFin]
    | succ m ih =>
      intro f rows acc
      simp only [foldFin, Fin.sum_univ_castSucc]
      by_cases h0 : npEq (f (Fin.last m)) (0, 0) = true
      · simp only [h0, ↓reduceIte]
        rw [ih (fun a => f a.castSucc) (fun a => rows a.castSucc)]
        have hz : npVal (f (Fin.last m)) = 0 := by have := npVal_eq h0; simpa [npVal] using this
        simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
      · have hf : npEq (f (Fin.last m)) (0, 0) = false := Bool.eq_false_iff.mpr h0
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [ih (fun a => f a.castSucc) (fun a => rows a.castSucc),
          hinner k (f (Fin.last m)) (fun b => C j b) (rows (Fin.last m)) acc]; ring
  rw [houter k (fun a => C i a) M []]
  simp only [evalPolyNP, add_zero, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Check `C` is lower-triangular with nonzero diagonal (`i < j → C i j = 0`, `C i i ≠ 0`). -/
def checkLowerTriNZ (k : Nat) (C : Fin k → Fin k → NP) : Bool :=
  allFin k (fun i =>
    !(npEq (C i i) (0, 0)) &&
    allFin k (fun j => if Nat.blt i.1 j.1 then npEq (C i j) (0, 0) else true))

/-- Check polynomial matrix `M` is symmetric. -/
def checkSymPoly (k : Nat) (M : Fin k → Fin k → List NP) : Bool :=
  allFin k (fun i =>
    allFin k (fun j => if Nat.blt i.1 j.1 then polyEq (M i j) (M j i) else true))

/-- Pure-kernel checker for infinite tail `n ≥ N0`: shifted `W = C M Cᵀ` is coeff-wise DD. -/
def checkTailDD (k : Nat) (C : Fin k → Fin k → NP) (M : Fin k → Fin k → List NP)
    (N0 : Nat) : Bool :=
  checkLowerTriNZ k C &&
  checkSymPoly k M &&
  allFin k (fun i =>
    let Wii := polyShift (N0, 0) (matCongPoly k C M i i)
    let offAbove := foldFin k (fun j acc =>
      if Nat.blt i.1 j.1 then
        polyAdd (polyAbsPart (polyShift (N0, 0) (matCongPoly k C M i j))) acc
      else acc) []
    let offBelow := foldFin k (fun j acc =>
      if Nat.blt j.1 i.1 then
        polyAdd (polyAbsPart (polyShift (N0, 0) (matCongPoly k C M j i))) acc
      else acc) []
    allNonnegNP (polySub Wii (polyAdd offAbove offBelow)))

/-- Pure-kernel checker for finite interval `a ≤ n ≤ b` (`a < b`) via degree-`deg` Bernstein form. -/
def checkIntervalDD (k : Nat) (C : Fin k → Fin k → NP) (M : Fin k → Fin k → List NP)
    (deg a b : Nat) : Bool :=
  Nat.blt a b &&
  checkLowerTriNZ k C &&
  checkSymPoly k M &&
  allFin k (fun a =>
    allFin k (fun b => Nat.ble (M a b).length (deg + 1))) &&
  allFin k (fun i =>
    let zeros := polyPad (deg + 1) []
    let Hii := polyHomogAux (a, 0) (b, 0) (polyPad (deg + 1) (matCongPoly k C M i i))
    let offAbove := foldFin k (fun j acc =>
      if Nat.blt i.1 j.1 then
        polyAdd (polyAbsPart (polyHomogAux (a, 0) (b, 0)
          (polyPad (deg + 1) (matCongPoly k C M i j)))) acc
      else acc) zeros
    let offBelow := foldFin k (fun j acc =>
      if Nat.blt j.1 i.1 then
        polyAdd (polyAbsPart (polyHomogAux (a, 0) (b, 0)
          (polyPad (deg + 1) (matCongPoly k C M j i)))) acc
      else acc) zeros
    allNonnegNP (polySub Hii (polyAdd offAbove offBelow)))

/-- Pure-kernel checker for a single integer `n0`: concrete `W(n0) = C M(n0) Cᵀ` is DD. -/
def matCongPoint (k : Nat) (C : Fin k → Fin k → NP) (M : Fin k → Fin k → List NP)
    (n0 : Nat) (i j : Fin k) : NP :=
  foldFin k (fun a accA =>
    let cia := C i a
    if npEq cia (0, 0) then accA
    else foldFin k (fun b accB =>
      let cjb := C j b
      if npEq cjb (0, 0) then accB
      else npAdd (npMul (npMul cia cjb) (evalPolyNat (M a b) n0)) accB) accA) (0, 0)

def npAbs (c : NP) : NP := (Nat.add c.1 c.2, 0)

def checkPointDD (k : Nat) (C : Fin k → Fin k → NP) (M : Fin k → Fin k → List NP)
    (n0 : Nat) : Bool :=
  checkLowerTriNZ k C &&
  checkSymPoly k M &&
  allFin k (fun i =>
    let Wii := matCongPoint k C M n0 i i
    let offAbove := foldFin k (fun j acc =>
      if Nat.blt i.1 j.1 then npAdd (npAbs (matCongPoint k C M n0 i j)) acc else acc) (0, 0)
    let offBelow := foldFin k (fun j acc =>
      if Nat.blt j.1 i.1 then npAdd (npAbs (matCongPoint k C M n0 j i)) acc else acc) (0, 0)
    npLe (npAdd offAbove offBelow) Wii)

lemma checkLowerTriNZ_spec {k : Nat} {C : Fin k → Fin k → NP} (h : checkLowerTriNZ k C = true) :
    (Matrix.of (fun r s => npVal (C r s))).BlockTriangular OrderDual.toDual ∧
    (∀ i : Fin k, npVal (C i i) ≠ 0) := by
  unfold checkLowerTriNZ at h
  rw [allFin_iff] at h
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hi := h i
    simp only [Bool.and_eq_true, allFin_iff] at hi
    have hlt : i.1 < j.1 := hij
    have hblt : Nat.blt i.1 j.1 = true := Nat.ble_eq_true_of_le (Nat.succ_le_of_lt hlt)
    have h0 := hi.2 j
    rw [hblt] at h0
    simp only [Matrix.of_apply]
    have heq := npVal_eq h0
    simpa [npVal] using heq
  · intro i hzero
    have hi := h i
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
    have h1 : (C i i).1 = (C i i).2 := by
      unfold npVal at hzero
      have hcast : ((C i i).1 : ℝ) = ((C i i).2 : ℝ) := by linarith
      exact Nat.cast_injective hcast
    have hbeq : npEq (C i i) (0, 0) = true := by
      unfold npEq
      simp [h1]
    rw [hbeq] at hi
    cases hi.1

lemma checkSymPoly_spec {k : Nat} {M : Fin k → Fin k → List NP} (h : checkSymPoly k M = true)
    (x : ℝ) : ∀ i j : Fin k, evalPolyNP (M i j) x = evalPolyNP (M j i) x := by
  unfold checkSymPoly at h
  rw [allFin_iff] at h
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hi := (allFin_iff.mp (h i)) j
    have hblt : Nat.blt i.1 j.1 = true := Nat.ble_eq_true_of_le (Nat.succ_le_of_lt hij)
    rw [hblt] at hi
    exact evalPolyNP_eq_of_polyEq hi x
  · rfl
  · have hj := (allFin_iff.mp (h j)) i
    have hblt : Nat.blt j.1 i.1 = true := Nat.ble_eq_true_of_le (Nat.succ_le_of_lt hji)
    rw [hblt] at hj
    exact (evalPolyNP_eq_of_polyEq hj x).symm

/-- Master pure-kernel tail certificate (`N0 ≤ n`): one `rfl` certifies a block for ALL `n ≥ N0`! -/
lemma qForm_poly_congruence_tail_nonneg {d k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix (Fin d) (Fin d) 𝕜} (hH : H.PosSemidef)
    (Q : Fin k → Matrix (Fin d) (Fin d) 𝕜)
    (C : Fin k → Fin k → NP) (M : Fin k → Fin k → List NP) (N0 : Nat)
    (hcheck : checkTailDD k C M N0 = true)
    {n : ℕ} (hn : N0 ≤ n) (v : Fin d → 𝕜) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k,
      evalPolyNP (M i j) (n : ℝ) * qForm ((Q i)ᴴ * H * Q j) v := by
  unfold checkTailDD at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨hC, hSym⟩, hDD⟩ := hcheck
  obtain ⟨hClow, hCdiag⟩ := checkLowerTriNZ_spec hC
  have hMsym := checkSymPoly_spec hSym (n : ℝ)
  rw [allFin_iff] at hDD
  let t : ℝ := (n : ℝ) - (N0 : ℝ)
  have ht : 0 ≤ t := by
    have : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hnt : t + npVal (N0, 0) = (n : ℝ) := by
    unfold t npVal; simp
  let Wsh : Fin k → Fin k → List NP := fun i j => polyShift (N0, 0) (matCongPoly k C M i j)
  let Wp : Fin k → Fin k → ℝ := fun i j => evalPolyNP (polyPosPart (Wsh i j)) t
  let Wm : Fin k → Fin k → ℝ := fun i j => evalPolyNP (polyNegPart (Wsh i j)) t
  let Cmat : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun r s => npVal (C r s))
  let Mmat : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun r s => evalPolyNP (M r s) (n : ℝ))
  have hWval : ∀ i j, (Cmat * Mmat * Cmatᵀ) i j = evalPolyNP (Wsh i j) t := by
    intro i j
    dsimp only [Wsh, Cmat, Mmat]
    rw [evalPolyNP_shift, hnt, evalPolyNP_matCongPoly]
  exact qForm_congruence_dd_nonneg hH Q Mmat Cmat hMsym hClow hCdiag Wp Wm
    (fun i j _ => evalPolyNP_posPart_nonneg (Wsh i j) ht)
    (fun i j _ => evalPolyNP_negPart_nonneg (Wsh i j) ht)
    (fun i j _ => by rw [hWval i j]; exact evalPolyNP_pos_sub_neg (Wsh i j) t)
    (fun i => by
      have hi := evalPolyNP_nonneg_of_allNonneg ht (hDD i)
      rw [evalPolyNP_sub, evalPolyNP_add] at hi
      have habove :
          evalPolyNP (foldFin k (fun j acc =>
            if Nat.blt i.1 j.1 then polyAdd (polyAbsPart (Wsh i j)) acc else acc) []) t =
          ∑ j ∈ univ.filter (fun j => i < j), (Wp i j + Wm i j) := by
        have hstep :
            (foldFin k (fun j acc =>
              if Nat.blt i.1 j.1 then polyAdd (polyAbsPart (Wsh i j)) acc else acc) []) =
            foldFin k (fun j acc =>
              polyAdd (if Nat.blt i.1 j.1 then polyAbsPart (Wsh i j) else []) acc) [] := by
          clear hi
          suffices ∀ (m : Nat) (p : Fin m → Bool) (f : Fin m → List NP) (acc : List NP),
              foldFin m (fun j acc => if p j then polyAdd (f j) acc else acc) acc =
              foldFin m (fun j acc => polyAdd (if p j then f j else []) acc) acc by
            exact this k _ _ []
          intro m; induction m with
          | zero => intro _ _ _ ; rfl
          | succ m ih =>
            intro p f acc
            simp only [foldFin]
            rw [ih]
            cases p (Fin.last m) <;> rfl
        rw [hstep, foldFin_polyAdd_eval]
        simp only [evalPolyNP, add_zero, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i < j
        · have hblt : Nat.blt i.1 j.1 = true := Nat.ble_eq_true_of_le (Nat.succ_le_of_lt hij)
          simp only [hij, hblt, ↓reduceIte]
          exact evalPolyNP_pos_add_neg (Wsh i j) t
        · have hblt : Nat.blt i.1 j.1 = false := by
            cases hb : Nat.blt i.1 j.1 with
            | false => rfl
            | true => exact absurd (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hb)) hij
          simp only [hij, hblt, Bool.false_eq_true, ↓reduceIte, evalPolyNP]
      have hbelow :
          evalPolyNP (foldFin k (fun j acc =>
            if Nat.blt j.1 i.1 then polyAdd (polyAbsPart (Wsh j i)) acc else acc) []) t =
          ∑ j ∈ univ.filter (fun j => j < i), (Wp j i + Wm j i) := by
        have hstep :
            (foldFin k (fun j acc =>
              if Nat.blt j.1 i.1 then polyAdd (polyAbsPart (Wsh j i)) acc else acc) []) =
            foldFin k (fun j acc =>
              polyAdd (if Nat.blt j.1 i.1 then polyAbsPart (Wsh j i) else []) acc) [] := by
          clear hi habove
          suffices ∀ (m : Nat) (p : Fin m → Bool) (f : Fin m → List NP) (acc : List NP),
              foldFin m (fun j acc => if p j then polyAdd (f j) acc else acc) acc =
              foldFin m (fun j acc => polyAdd (if p j then f j else []) acc) acc by
            exact this k _ _ []
          intro m; induction m with
          | zero => intro _ _ _ ; rfl
          | succ m ih =>
            intro p f acc
            simp only [foldFin]
            rw [ih]
            cases p (Fin.last m) <;> rfl
        rw [hstep, foldFin_polyAdd_eval]
        simp only [evalPolyNP, add_zero, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j < i
        · have hblt : Nat.blt j.1 i.1 = true := Nat.ble_eq_true_of_le (Nat.succ_le_of_lt hji)
          simp only [hji, hblt, ↓reduceIte]
          exact evalPolyNP_pos_add_neg (Wsh j i) t
        · have hblt : Nat.blt j.1 i.1 = false := by
            cases hb : Nat.blt j.1 i.1 with
            | false => rfl
            | true => exact absurd (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hb)) hji
          simp only [hji, hblt, Bool.false_eq_true, ↓reduceIte, evalPolyNP]
      rw [hWval i i]
      dsimp only [Wsh] at habove hbelow
      linarith)
    v

/-- Master pure-kernel finite-interval certificate (`a ≤ n ≤ b`): one `rfl` certifies `[a, b]`! -/
lemma qForm_poly_congruence_interval_nonneg {d k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix (Fin d) (Fin d) 𝕜} (hH : H.PosSemidef)
    (Q : Fin k → Matrix (Fin d) (Fin d) 𝕜)
    (C : Fin k → Fin k → NP) (M : Fin k → Fin k → List NP) (deg a b : Nat)
    (hcheck : checkIntervalDD k C M deg a b = true)
    {n : ℕ} (ha : a ≤ n) (hb : n ≤ b) (v : Fin d → 𝕜) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k,
      evalPolyNP (M i j) (n : ℝ) * qForm ((Q i)ᴴ * H * Q j) v := by
  unfold checkIntervalDD at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨⟨hab_b, hC⟩, hSym⟩, hLens⟩, hDD⟩ := hcheck
  have hab : a < b := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hab_b)
  obtain ⟨hClow, hCdiag⟩ := checkLowerTriNZ_spec hC
  have hMsym := checkSymPoly_spec hSym (n : ℝ)
  rw [allFin_iff] at hLens hDD
  let u : ℝ := (n : ℝ) - (a : ℝ)
  let w : ℝ := (b : ℝ) - (n : ℝ)
  have hu : 0 ≤ u := by have : (a : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ha; linarith
  have hw : 0 ≤ w := by have : (n : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb; linarith
  have hba_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by
    have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab; linarith
  have huv : u + w = npVal (b, 0) - npVal (a, 0) := by
    unfold u w npVal; simp only [Nat.cast_zero, sub_zero]; ring
  have hlin : npVal (b, 0) * u + npVal (a, 0) * w = (npVal (b, 0) - npVal (a, 0)) * (n : ℝ) := by
    unfold u w npVal; simp only [Nat.cast_zero, sub_zero]; ring
  have hscale_pos : (0 : ℝ) < (u + w) ^ deg := by
    have : (0 : ℝ) < u + w := by rw [huv]; unfold npVal; simp; linarith
    exact pow_pos this deg
  have hMlen : ∀ a b : Fin k, (M a b).length ≤ deg + 1 := fun a b =>
    Nat.le_of_ble_eq_true ((allFin_iff.mp (hLens a)) b)
  let Hmat : Fin k → Fin k → List NP := fun i j =>
    polyHomogAux (a, 0) (b, 0) (polyPad (deg + 1) (matCongPoly k C M i j))
  have hHlen : ∀ i j, i ≤ j → (Hmat i j).length = deg + 1 := by
    intro i j _
    dsimp only [Hmat]
    rw [polyHomogAux_length]
    exact polyPad_length_of_le (deg + 1) _ (matCongPoly_length_le C M hMlen i j)
  have hHval : ∀ i j, i ≤ j →
      evalHomogNP (Hmat i j) u w =
      (u + w) ^ deg * (Matrix.of (fun r s => npVal (C r s)) *
        Matrix.of (fun r s => evalPolyNP (M r s) (n : ℝ)) *
        (Matrix.of (fun r s => npVal (C r s)))ᵀ) i j := by
    intro i j _
    dsimp only [Hmat]
    rw [evalHomogNP_polyHomogAux _ _ _ u w (n : ℝ) huv hlin]
    have hpadlen : (polyPad (deg + 1) (matCongPoly k C M i j)).length = deg + 1 :=
      polyPad_length_of_le (deg + 1) _ (matCongPoly_length_le C M hMlen i j)
    rw [hpadlen, Nat.add_sub_cancel, evalPolyNP_pad, evalPolyNP_matCongPoly]
  -- Apply `qForm_congruence_dd_nonneg` to the scaled matrix `(u + w)^deg • M`
  let scale : ℝ := (u + w) ^ deg
  let Msc : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun r s => scale * evalPolyNP (M r s) (n : ℝ))
  let Cmat : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun r s => npVal (C r s))
  have hMsc_eq : Cmat * Msc * Cmatᵀ =
      scale • (Cmat * Matrix.of (fun r s => evalPolyNP (M r s) (n : ℝ)) * Cmatᵀ) := by
    have h1 : Msc = scale • Matrix.of (fun r s => evalPolyNP (M r s) (n : ℝ)) := by
      ext r s; simp [Msc]
    rw [h1, Matrix.mul_smul, Matrix.smul_mul]
  let Wp : Fin k → Fin k → ℝ := fun i j => evalHomogNP (polyPosPart (Hmat i j)) u w
  let Wm : Fin k → Fin k → ℝ := fun i j => evalHomogNP (polyNegPart (Hmat i j)) u w
  have hnonneg_sc :
      0 ≤ ∑ i : Fin k, ∑ j : Fin k, Msc i j * qForm ((Q i)ᴴ * H * Q j) v := by
    refine qForm_congruence_dd_nonneg hH Q Msc Cmat
      (fun i j => by simp only [Msc, Matrix.of_apply]; rw [hMsym i j])
      hClow hCdiag Wp Wm
      (fun i j _ => evalHomogNP_posPart_nonneg (Hmat i j) hu hw)
      (fun i j _ => evalHomogNP_negPart_nonneg (Hmat i j) hu hw)
      (fun i j hij => by
        rw [hMsc_eq, Matrix.smul_apply, smul_eq_mul, ← hHval i j (le_of_lt hij)]
        exact evalHomogNP_pos_sub_neg (Hmat i j) u w)
      (fun i => by
        have hzeros_len : (polyPad (deg + 1) []).length = deg + 1 :=
          polyPad_length_of_le (deg + 1) [] (Nat.zero_le _)
        have hzeros_eval : evalHomogNP (polyPad (deg + 1) []) u w = 0 := by
          have hz : ∀ m : Nat, evalHomogNP (polyPad m []) u w = 0 := by
            intro m; induction m with
            | zero => simp [polyPad, evalHomogNP]
            | succ m ih =>
              simp only [polyPad, evalHomogNP, ih, mul_zero, add_zero]
              unfold npVal; simp
          exact hz (deg + 1)
        have hfold_helper : ∀ (m : Nat) (p : Fin m → Bool) (f : Fin m → List NP) (z acc : List NP),
            (∀ j, p j = true → (f j).length = deg + 1) → z.length = deg + 1 →
            acc.length = deg + 1 → evalHomogNP z u w = 0 →
            let res := foldFin m (fun j a => if p j then polyAdd (f j) a else a) acc
            res.length = deg + 1 ∧
            evalHomogNP res u w =
              (∑ j : Fin m, if p j = true then evalHomogNP (f j) u w else 0) +
              evalHomogNP acc u w := by
          intro m
          induction m with
          | zero =>
            intro _ _ _ acc _ _ hacc _
            exact ⟨hacc, by simp [foldFin]⟩
          | succ m ih =>
            intro p f z acc hf hz hacc hze
            simp only [foldFin, Fin.sum_univ_castSucc]
            by_cases hlast : p (Fin.last m) = true
            · simp only [hlast, ↓reduceIte]
              have hstep_len : (polyAdd (f (Fin.last m)) acc).length = deg + 1 := by
                rw [polyAdd_length_eq (by rw [hf _ hlast, hacc]), hf _ hlast]
              have hrec := ih (fun j => p j.castSucc) (fun j => f j.castSucc) z
                (polyAdd (f (Fin.last m)) acc) (fun j hj => hf j.castSucc hj) hz hstep_len hze
              refine ⟨hrec.1, ?_⟩
              rw [hrec.2, evalHomogNP_add (by rw [hf _ hlast, hacc])]
              ring
            · have hfalse : p (Fin.last m) = false := Bool.eq_false_iff.mpr hlast
              simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
              have hrec := ih (fun j => p j.castSucc) (fun j => f j.castSucc) z acc
                (fun j hj => hf j.castSucc hj) hz hacc hze
              refine ⟨hrec.1, ?_⟩
              rw [hrec.2]; ring
        have habove := hfold_helper k (fun j => Nat.blt i.1 j.1)
          (fun j => polyAbsPart (Hmat i j)) (polyPad (deg + 1) []) (polyPad (deg + 1) [])
          (fun j hj => by
            rw [polyAbsPart_length]
            exact hHlen i j (le_of_lt (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hj))))
          hzeros_len hzeros_len hzeros_eval
        have hbelow := hfold_helper k (fun j => Nat.blt j.1 i.1)
          (fun j => polyAbsPart (Hmat j i)) (polyPad (deg + 1) []) (polyPad (deg + 1) [])
          (fun j hj => by
            rw [polyAbsPart_length]
            exact hHlen j i (le_of_lt (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hj))))
          hzeros_len hzeros_len hzeros_eval
        have hi := evalHomogNP_nonneg_of_allNonneg hu hw (hDD i)
        have hsum_len : (polyAdd
            (foldFin k (fun j acc =>
              if Nat.blt i.1 j.1 then polyAdd (polyAbsPart (Hmat i j)) acc else acc)
              (polyPad (deg + 1) []))
            (foldFin k (fun j acc =>
              if Nat.blt j.1 i.1 then polyAdd (polyAbsPart (Hmat j i)) acc else acc)
              (polyPad (deg + 1) []))).length = deg + 1 := by
          rw [polyAdd_length_eq (by rw [habove.1, hbelow.1]), habove.1]
        dsimp only [Hmat] at hi habove hbelow hsum_len
        rw [evalHomogNP_sub (by rw [hHlen i i (le_refl i), hsum_len]),
            evalHomogNP_add (by rw [habove.1, hbelow.1])] at hi
        rw [habove.2, hbelow.2, hzeros_eval, add_zero, add_zero] at hi
        have hab_eq : (∑ j : Fin k, if Nat.blt i.1 j.1 = true then
            evalHomogNP (polyAbsPart (Hmat i j)) u w else 0) =
            ∑ j ∈ univ.filter (fun j => i < j), (Wp i j + Wm i j) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i < j
          · have hblt : Nat.blt i.1 j.1 = true := Nat.ble_eq_true_of_le (Nat.succ_le_of_lt hij)
            simp only [hij, hblt, ↓reduceIte]
            exact evalHomogNP_pos_add_neg (Hmat i j) u w
          · have hblt : Nat.blt i.1 j.1 = false := by
              cases hb2 : Nat.blt i.1 j.1 with
              | false => rfl
              | true => exact absurd (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hb2)) hij
            simp only [hij, hblt, Bool.false_eq_true, ↓reduceIte]
        have hbe_eq : (∑ j : Fin k, if Nat.blt j.1 i.1 = true then
            evalHomogNP (polyAbsPart (Hmat j i)) u w else 0) =
            ∑ j ∈ univ.filter (fun j => j < i), (Wp j i + Wm j i) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j < i
          · have hblt : Nat.blt j.1 i.1 = true := Nat.ble_eq_true_of_le (Nat.succ_le_of_lt hji)
            simp only [hji, hblt, ↓reduceIte]
            exact evalHomogNP_pos_add_neg (Hmat j i) u w
          · have hblt : Nat.blt j.1 i.1 = false := by
              cases hb2 : Nat.blt j.1 i.1 with
              | false => rfl
              | true => exact absurd (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hb2)) hji
            simp only [hji, hblt, Bool.false_eq_true, ↓reduceIte]
        rw [hMsc_eq, Matrix.smul_apply, smul_eq_mul, ← hHval i i (le_refl i)]
        dsimp only [Hmat] at hab_eq hbe_eq ⊢
        linarith)
      v
  have hfactor :
      (∑ i : Fin k, ∑ j : Fin k, Msc i j * qForm ((Q i)ᴴ * H * Q j) v) =
      scale * (∑ i : Fin k, ∑ j : Fin k,
        evalPolyNP (M i j) (n : ℝ) * qForm ((Q i)ᴴ * H * Q j) v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp only [Msc, Matrix.of_apply]; ring
  rw [hfactor] at hnonneg_sc
  exact nonneg_of_mul_nonneg_right hnonneg_sc hscale_pos

/-- Master pure-kernel single-integer certificate (`n = n0`): one `rfl` certifies `M(n0)`! -/
lemma qForm_poly_congruence_point_nonneg {d k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix (Fin d) (Fin d) 𝕜} (hH : H.PosSemidef)
    (Q : Fin k → Matrix (Fin d) (Fin d) 𝕜)
    (C : Fin k → Fin k → NP) (M : Fin k → Fin k → List NP) (n0 : Nat)
    (hcheck : checkPointDD k C M n0 = true)
    (v : Fin d → 𝕜) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k,
      evalPolyNP (M i j) (n0 : ℝ) * qForm ((Q i)ᴴ * H * Q j) v := by
  unfold checkPointDD at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨hC, hSym⟩, hDD⟩ := hcheck
  obtain ⟨hClow, hCdiag⟩ := checkLowerTriNZ_spec hC
  have hMsym := checkSymPoly_spec hSym (n0 : ℝ)
  rw [allFin_iff] at hDD
  let Wpt : Fin k → Fin k → NP := fun i j => matCongPoint k C M n0 i j
  let Cmat : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun r s => npVal (C r s))
  let Mmat : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun r s => evalPolyNP (M r s) (n0 : ℝ))
  have hWval : ∀ i j, (Cmat * Mmat * Cmatᵀ) i j = npVal (Wpt i j) := by
    intro i j
    dsimp only [Wpt, matCongPoint, Cmat, Mmat]
    have hinner : ∀ (m : Nat) (cia : NP) (g : Fin m → NP) (row : Fin m → List NP) (accA : NP),
        npVal (foldFin m (fun b accB =>
          if npEq (g b) (0, 0) then accB
          else npAdd (npMul (npMul cia (g b)) (evalPolyNat (row b) n0)) accB) accA) =
        (∑ b : Fin m, npVal cia * npVal (g b) * evalPolyNP (row b) (n0 : ℝ)) + npVal accA := by
      intro m; induction m with
      | zero => intro _ _ _ accA; simp [foldFin]
      | succ m ih =>
        intro cia g row accA
        simp only [foldFin, Fin.sum_univ_castSucc]
        by_cases h0 : npEq (g (Fin.last m)) (0, 0) = true
        · simp only [h0, ↓reduceIte]
          rw [ih cia (fun b => g b.castSucc) (fun b => row b.castSucc)]
          have hz : npVal (g (Fin.last m)) = 0 := by have := npVal_eq h0; simpa [npVal] using this
          rw [hz]; ring
        · have hf : npEq (g (Fin.last m)) (0, 0) = false := Bool.eq_false_iff.mpr h0
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          rw [ih cia (fun b => g b.castSucc) (fun b => row b.castSucc),
            npVal_add, npVal_mul, npVal_mul, npVal_evalPolyNat]; ring
    have houter : ∀ (m : Nat) (f : Fin m → NP) (g : Fin m → Fin k → List NP) (acc : NP),
        npVal (foldFin m (fun a accA =>
          if npEq (f a) (0, 0) then accA
          else foldFin k (fun b accB =>
            if npEq (C j b) (0, 0) then accB
            else npAdd (npMul (npMul (f a) (C j b)) (evalPolyNat (g a b) n0)) accB) accA) acc) =
        (∑ a : Fin m, ∑ b : Fin k, npVal (f a) * npVal (C j b) * evalPolyNP (g a b) (n0 : ℝ)) +
          npVal acc := by
      intro m; induction m with
      | zero => intro _ _ acc; simp [foldFin]
      | succ m ih =>
        intro f g acc
        simp only [foldFin, Fin.sum_univ_castSucc]
        by_cases h0 : npEq (f (Fin.last m)) (0, 0) = true
        · simp only [h0, ↓reduceIte]
          rw [ih (fun a => f a.castSucc) (fun a => g a.castSucc)]
          have hz : npVal (f (Fin.last m)) = 0 := by have := npVal_eq h0; simpa [npVal] using this
          simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
        · have hf : npEq (f (Fin.last m)) (0, 0) = false := Bool.eq_false_iff.mpr h0
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          rw [ih (fun a => f a.castSucc) (fun a => g a.castSucc),
            hinner k (f (Fin.last m)) (fun b => C j b) (g (Fin.last m)) acc]; ring
    rw [houter k (fun a => C i a) M (0, 0)]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
    have hz : npVal (0, 0) = 0 := by unfold npVal; simp
    rw [hz, add_zero, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  let Wp : Fin k → Fin k → ℝ := fun i j => ((Wpt i j).1 : ℝ)
  let Wm : Fin k → Fin k → ℝ := fun i j => ((Wpt i j).2 : ℝ)
  exact qForm_congruence_dd_nonneg hH Q Mmat Cmat hMsym hClow hCdiag Wp Wm
    (fun i j _ => Nat.cast_nonneg _)
    (fun i j _ => Nat.cast_nonneg _)
    (fun i j _ => by rw [hWval i j]; rfl)
    (fun i => by
      have hi := npVal_le (hDD i)
      rw [npVal_add] at hi
      have hfold_np : ∀ (m : Nat) (p : Fin m → Bool) (f : Fin m → NP) (acc : NP),
          npVal (foldFin m (fun j a => if p j then npAdd (f j) a else a) acc) =
          (∑ j : Fin m, if p j = true then npVal (f j) else 0) + npVal acc := by
        intro m; induction m with
        | zero => intro _ _ acc; simp [foldFin]
        | succ m ih =>
          intro p f acc
          simp only [foldFin, Fin.sum_univ_castSucc]
          by_cases hlast : p (Fin.last m) = true
          · simp only [hlast, ↓reduceIte]; rw [ih, npVal_add]; ring
          · have hf : p (Fin.last m) = false := Bool.eq_false_iff.mpr hlast
            simp only [hf, Bool.false_eq_true, ↓reduceIte]; rw [ih]; ring
      have habove : npVal (foldFin k (fun j acc =>
          if Nat.blt i.1 j.1 then npAdd (npAbs (Wpt i j)) acc else acc) (0, 0)) =
          ∑ j ∈ univ.filter (fun j => i < j), (Wp i j + Wm i j) := by
        rw [hfold_np]; have hz : npVal (0, 0) = 0 := by unfold npVal; simp
        rw [hz, add_zero, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i < j
        · have hblt : Nat.blt i.1 j.1 = true := Nat.ble_eq_true_of_le (Nat.succ_le_of_lt hij)
          simp only [hij, hblt, ↓reduceIte, npAbs, npVal, Nat.add_eq, Nat.cast_add,
            Nat.cast_zero, sub_zero, Wp, Wm]
        · have hblt : Nat.blt i.1 j.1 = false := by
            cases hb2 : Nat.blt i.1 j.1 with
            | false => rfl
            | true => exact absurd (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hb2)) hij
          simp only [hij, hblt, Bool.false_eq_true, ↓reduceIte]
      have hbelow : npVal (foldFin k (fun j acc =>
          if Nat.blt j.1 i.1 then npAdd (npAbs (Wpt j i)) acc else acc) (0, 0)) =
          ∑ j ∈ univ.filter (fun j => j < i), (Wp j i + Wm j i) := by
        rw [hfold_np]; have hz : npVal (0, 0) = 0 := by unfold npVal; simp
        rw [hz, add_zero, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j < i
        · have hblt : Nat.blt j.1 i.1 = true := Nat.ble_eq_true_of_le (Nat.succ_le_of_lt hji)
          simp only [hji, hblt, ↓reduceIte, npAbs, npVal, Nat.add_eq, Nat.cast_add,
            Nat.cast_zero, sub_zero, Wp, Wm]
        · have hblt : Nat.blt j.1 i.1 = false := by
            cases hb2 : Nat.blt j.1 i.1 with
            | false => rfl
            | true => exact absurd (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hb2)) hji
          simp only [hji, hblt, Bool.false_eq_true, ↓reduceIte]
      rw [hWval i i]
      dsimp only [Wpt] at habove hbelow
      linarith)
    v

/-! ## 5. Unconstrained `freeSum` / `qF` Algebra, `mixSum` Peeling, & Noncommutative IE -/

/-- Unconstrained index sum `∑_{f : Fin k → Fin n} ∏_{a ∈ w} X (f a)`. -/
noncomputable def freeSum {d n k : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (w : List (Fin k)) (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜 :=
  ∑ f : Fin k → Fin n, (w.map fun a => X (f a)).prod

/-- Real scalar quadratic form of `freeSum w X`. -/
noncomputable def qF {d n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (w : List (Fin k)) (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) : ℝ :=
  qForm (freeSum w X) v

lemma list_prod_conjTranspose {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (l : List (Matrix (Fin d) (Fin d) 𝕜)) :
    l.prodᴴ = (l.reverse.map Matrix.conjTranspose).prod := by
  induction l with
  | nil => simp
  | cons A As ih =>
    simp [List.prod_cons, Matrix.conjTranspose_mul, ih, List.reverse_cons]

lemma freeSum_conjTranspose {d n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (w : List (Fin k)) :
    (freeSum w X)ᴴ = freeSum w.reverse X := by
  unfold freeSum
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [list_prod_conjTranspose, ← List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  exact (hX (f a)).eq

lemma qF_reverse {d n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (w : List (Fin k)) (v : Fin d → 𝕜) :
    qF w.reverse X v = qF w X v := by
  unfold qF
  rw [← freeSum_conjTranspose hX w, qForm_conjTranspose]

lemma freeSum_comp_equiv {d n k : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (e : Fin k ≃ Fin k) (w : List (Fin k)) (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) :
    freeSum (w.map e) X = freeSum w X := by
  unfold freeSum
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin n))) _ _ fun f => ?_
  simp only [List.map_map, Function.comp_def, Equiv.arrowCongr_apply, Equiv.symm_symm,
    Equiv.refl_apply]

lemma qF_comp_equiv {d n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (e : Fin k ≃ Fin k) (w : List (Fin k)) (X : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (v : Fin d → 𝕜) :
    qF (w.map e) X v = qF w X v := by
  unfold qF; rw [freeSum_comp_equiv]

lemma freeSum_castSucc {d n k : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (w : List (Fin k)) (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) :
    freeSum (w.map Fin.castSucc) X = (n : 𝕜) • freeSum w X := by
  unfold freeSum
  let e : (Fin (k + 1) → Fin n) ≃ (Fin k → Fin n) × Fin n :=
    { toFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun f => by
        funext i
        exact Fin.lastCases (by simp [Fin.snoc]) (fun j => by simp [Fin.snoc]) i
      right_inv := fun ⟨g, a⟩ => by
        ext i
        · simp [Fin.snoc]
        · simp [Fin.snoc] }
  rw [Fintype.sum_equiv e _ (fun p => (w.map fun a => X (p.1 a)).prod) (fun f => by
    simp only [e, Equiv.coe_fn_mk, List.map_map, Function.comp_def])]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum,
    ← Nat.cast_smul_eq_nsmul 𝕜]

lemma qF_castSucc {d n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (w : List (Fin k)) (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    qF (w.map Fin.castSucc) X v = (n : ℝ) * qF w X v := by
  unfold qF
  rw [freeSum_castSucc]
  have hcast : ((n : ℝ) : 𝕜) = (n : 𝕜) := by simp
  rw [← hcast, qForm_smul_real]

/-- Mixed sum: first `k` variables are injective (`Fin k ↪ Fin n`), next `r` are free. -/
noncomputable def mixSum {d n : ℕ} {𝕜 : Type*} [Ring 𝕜] (k r : ℕ)
    (w : List (Fin k ⊕ Fin r)) (A : Fin n → Matrix (Fin d) (Fin d) 𝕜) :
    Matrix (Fin d) (Fin d) 𝕜 :=
  ∑ τ : Fin k ↪ Fin n, ∑ g : Fin r → Fin n,
    (w.map fun x => Sum.elim (fun i => A (τ i)) (fun j => A (g j)) x).prod

def freeLast {k r : ℕ} : Fin (k + 1) ⊕ Fin r → Fin k ⊕ Fin (r + 1)
  | Sum.inl i => Fin.lastCases (Sum.inr (Fin.last r)) (fun j => Sum.inl j) i
  | Sum.inr j => Sum.inr j.castSucc

def mergeLast {k r : ℕ} (c : Fin k) : Fin (k + 1) ⊕ Fin r → Fin k ⊕ Fin r
  | Sum.inl i => Fin.lastCases (Sum.inl c) (fun j => Sum.inl j) i
  | Sum.inr j => Sum.inr j

lemma distinctWordSum_eq_mixSum (m : ℕ) {d n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜) :
    distinctWordSum m A = mixSum m 0 (List.ofFn (fun i : Fin m => Sum.inl i)) A := by
  unfold distinctWordSum mixSum
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_unique]
  simp only [List.map_ofFn, Function.comp_def, Sum.elim_inl]

lemma mixSum_zero {d n r : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (w : List (Fin 0 ⊕ Fin r)) (A : Fin n → Matrix (Fin d) (Fin d) 𝕜) :
    mixSum 0 r w A = freeSum (w.map (Sum.elim Fin.elim0 id)) A := by
  unfold mixSum freeSum
  rw [Fintype.sum_unique]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  cases x with
  | inl i => exact Fin.elim0 i
  | inr j => rfl

/-- Universal 1-step peeling identity converting `distinctWordSum m` into `freeSum`s! -/
lemma mixSum_succ {d n k r : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (w : List (Fin (k + 1) ⊕ Fin r)) (A : Fin n → Matrix (Fin d) (Fin d) 𝕜) :
    mixSum (k + 1) r w A =
      mixSum k (r + 1) (w.map freeLast) A -
      ∑ c : Fin k, mixSum k r (w.map (mergeLast c)) A := by
  unfold mixSum
  -- Bijection `(Fin (k+1) ↪ Fin n) ≃ Σ (τ : Fin k ↪ Fin n), {a : Fin n // a ∉ univ.image τ}`
  let snocEmb : ∀ (τ : Fin k ↪ Fin n) (a : Fin n), a ∉ univ.image τ → (Fin (k + 1) ↪ Fin n) :=
    fun τ a ha =>
      ⟨Fin.snoc (α := fun _ => Fin n) (fun i => τ i) a, by
        intro x y hxy
        refine Fin.lastCases (fun hxy => ?_) (fun x' hxy => ?_) x hxy
        · refine Fin.lastCases (fun _ => rfl) (fun y' hy => ?_) y hxy
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hy
          exact absurd (Finset.mem_image.mpr ⟨y', Finset.mem_univ _, hy.symm⟩) ha
        · refine Fin.lastCases (fun hy => ?_) (fun y' hy => ?_) y hxy
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hy
            exact absurd (Finset.mem_image.mpr ⟨x', Finset.mem_univ _, hy⟩) ha
          · simp only [Fin.snoc_castSucc] at hy
            exact congrArg Fin.castSucc (τ.injective hy)⟩
  let e : (Fin (k + 1) ↪ Fin n) ≃
      Σ (τ : Fin k ↪ Fin n), {a : Fin n // a ∉ univ.image τ} :=
    { toFun := fun σ =>
        ⟨Fin.castSuccEmb.trans σ, ⟨σ (Fin.last k), by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro j hj
          exact Fin.castSucc_ne_last j (σ.injective hj)⟩⟩
      invFun := fun ⟨τ, ⟨a, ha⟩⟩ => snocEmb τ a ha
      left_inv := fun σ => by
        apply Function.Embedding.ext; intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Fin.snoc_last (α := fun _ => Fin n) (σ (Fin.last k)) (fun j => σ j.castSucc)
        · exact Fin.snoc_castSucc (α := fun _ => Fin n) (σ (Fin.last k)) (fun j => σ j.castSucc) j
      right_inv := fun ⟨τ, ⟨a, ha⟩⟩ => by
        have h1 : Fin.castSuccEmb.trans (snocEmb τ a ha) = τ := by
          apply Function.Embedding.ext; intro j
          exact Fin.snoc_castSucc (α := fun _ => Fin n) a (fun i => τ i) j
        refine Sigma.ext h1 ?_
        refine (Subtype.heq_iff_coe_eq (fun x => by dsimp only; rw [h1])).mpr ?_
        exact Fin.snoc_last (α := fun _ => Fin n) a (fun i => τ i) }
  -- Simplify LHS via bijection `e`
  have hlhs :
      (∑ σ : Fin (k + 1) ↪ Fin n, ∑ g : Fin r → Fin n,
        (w.map fun x => Sum.elim (fun i => A (σ i)) (fun j => A (g j)) x).prod) =
      ∑ τ : Fin k ↪ Fin n, ∑ a ∈ univ \ univ.image τ, ∑ g : Fin r → Fin n,
        (w.map fun x => Sum.elim (fun i => A (Fin.snoc (α := fun _ => Fin n) (fun j => τ j) a i))
          (fun j => A (g j)) x).prod := by
    rw [Fintype.sum_equiv e _ (fun p => ∑ g : Fin r → Fin n,
      (w.map fun x => Sum.elim (fun i => A (Fin.snoc (α := fun _ => Fin n) (fun j => p.1 j) p.2.1 i))
        (fun j => A (g j)) x).prod)]
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← Finset.sum_coe_sort (univ \ univ.image τ)]
      refine Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun a => by simp) _ _ fun _ => rfl
    · intro σ
      refine Finset.sum_congr rfl fun g _ => ?_
      congr 1
      refine List.map_congr_left fun x _ => ?_
      cases x with
      | inl i =>
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Sum.elim_inl, Fin.snoc_last]; rfl
        · simp only [Sum.elim_inl, Fin.snoc_castSucc]; rfl
      | inr j => rfl
  rw [hlhs]
  -- Split `∑ a ∈ univ \ univ.image τ` into `∑ a : Fin n` minus `∑ c : Fin k`
  have hsplit : ∀ τ : Fin k ↪ Fin n,
      (∑ a ∈ univ \ univ.image τ, ∑ g : Fin r → Fin n,
        (w.map fun x => Sum.elim (fun i => A (Fin.snoc (α := fun _ => Fin n) (fun j => τ j) a i))
          (fun j => A (g j)) x).prod) =
      (∑ g' : Fin (r + 1) → Fin n,
        ((w.map freeLast).map fun x => Sum.elim (fun i => A (τ i)) (fun j => A (g' j)) x).prod) -
      ∑ c : Fin k, ∑ g : Fin r → Fin n,
        ((w.map (mergeLast c)).map fun x => Sum.elim (fun i => A (τ i)) (fun j => A (g j)) x).prod := by
    intro τ
    have hdiff := Finset.sum_sdiff (s₁ := univ.image τ) (s₂ := univ) (Finset.subset_univ _)
      (f := fun a => ∑ g : Fin r → Fin n,
        (w.map fun x => Sum.elim (fun i => A (Fin.snoc (α := fun _ => Fin n) (fun j => τ j) a i))
          (fun j => A (g j)) x).prod)
    have hsub :
        (∑ a ∈ univ \ univ.image τ, ∑ g : Fin r → Fin n,
          (w.map fun x => Sum.elim (fun i => A (Fin.snoc (α := fun _ => Fin n) (fun j => τ j) a i))
            (fun j => A (g j)) x).prod) =
        (∑ a : Fin n, ∑ g : Fin r → Fin n,
          (w.map fun x => Sum.elim (fun i => A (Fin.snoc (α := fun _ => Fin n) (fun j => τ j) a i))
            (fun j => A (g j)) x).prod) -
        (∑ a ∈ univ.image τ, ∑ g : Fin r → Fin n,
          (w.map fun x => Sum.elim (fun i => A (Fin.snoc (α := fun _ => Fin n) (fun j => τ j) a i))
            (fun j => A (g j)) x).prod) := by
      exact eq_sub_of_add_eq hdiff
    rw [hsub]
    congr 1
    · -- `(a, g) ≃ Fin (r + 1) → Fin n` via `Fin.snoc g a`
      let eg : (Fin n × (Fin r → Fin n)) ≃ (Fin (r + 1) → Fin n) :=
        { toFun := fun p => Fin.snoc p.2 p.1
          invFun := fun g' => (g' (Fin.last r), fun j => g' j.castSucc)
          left_inv := fun ⟨a, g⟩ => by
            ext
            · simp [Fin.snoc]
            · simp [Fin.snoc]
          right_inv := fun g' => by
            funext j
            exact Fin.lastCases (by simp [Fin.snoc]) (fun j' => by simp [Fin.snoc]) j }
      rw [← Fintype.sum_prod_type (f := fun p : Fin n × (Fin r → Fin n) =>
        (w.map fun x => Sum.elim (fun i => A (Fin.snoc (α := fun _ => Fin n) (fun j => τ j) p.1 i))
          (fun j => A (p.2 j)) x).prod)]
      refine Fintype.sum_equiv eg _ _ fun ⟨a, g⟩ => ?_
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      cases x with
      | inl i =>
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Function.comp_apply, Sum.elim_inl, freeLast, Fin.lastCases_last, Sum.elim_inr,
            Fin.snoc_last, eg, Equiv.coe_fn_mk]
        · simp only [Function.comp_apply, Sum.elim_inl, freeLast, Fin.lastCases_castSucc,
            Fin.snoc_castSucc]
      | inr j =>
        simp only [Function.comp_apply, Sum.elim_inr, freeLast, eg, Equiv.coe_fn_mk,
          Fin.snoc_castSucc]
    · rw [Finset.sum_image (fun x _ y _ h => τ.injective h)]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g _ => ?_
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      cases x with
      | inl i =>
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Function.comp_apply, Sum.elim_inl, mergeLast, Fin.lastCases_last, Fin.snoc_last]
        · simp only [Function.comp_apply, Sum.elim_inl, mergeLast, Fin.lastCases_castSucc,
            Fin.snoc_castSucc]
      | inr j => rfl
  rw [Finset.sum_congr rfl fun τ _ => hsplit τ, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

/-- Noncommutative Inclusion-Exclusion for `distinctWordSum m A` (for all `1 ≤ m ≤ n`). -/
lemma distinctWordSum_eq_ie {d n m : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (A : Fin n → Matrix (Fin d) (Fin d) 𝕜) :
    distinctWordSum m A =
      ∑ k ∈ Finset.Icc 1 m,
        (((-1 : ℤ) ^ (m - k) * (Nat.choose (n - k) (m - k) : ℤ)) •
          ∑ U ∈ Finset.powersetCard k (univ : Finset (Fin n)), (∑ i ∈ U, A i) ^ m) := by
  -- Step 1: Expand `(∑ i ∈ U, A i) ^ m` as sum over tuples `f : Fin m → Fin n` with `image f ⊆ U`
  have hpow : ∀ (m' : ℕ) (U : Finset (Fin n)),
      (∑ i ∈ U, A i) ^ m' =
        ∑ f : Fin m' → Fin n,
          if (univ.image f) ⊆ U then (List.ofFn fun k => A (f k)).prod else 0 := by
    intro m' U
    induction m' with
    | zero =>
      rw [pow_zero, Fintype.sum_unique]
      simp [Finset.image_empty]
    | succ m' ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      let e : (Fin (m' + 1) → Fin n) ≃ (Fin m' → Fin n) × Fin n :=
        { toFun := fun f => (fun i => f i.castSucc, f (Fin.last m'))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun f => by
            funext i; exact Fin.lastCases (by simp [Fin.snoc]) (fun j => by simp [Fin.snoc]) i
          right_inv := fun ⟨g, a⟩ => by ext <;> simp [Fin.snoc] }
      rw [Fintype.sum_equiv e _ (fun p =>
          if (univ.image p.1 ⊆ U ∧ p.2 ∈ U) then
            (List.ofFn fun k => A (p.1 k)).prod * A p.2 else 0)]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hg : univ.image g ⊆ U
        · simp only [hg, true_and, ↓reduceIte, Finset.mul_sum]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext a; simp
        · simp only [hg, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      · intro f
        have himg : univ.image f ⊆ U ↔
            (univ.image (fun i : Fin m' => f i.castSucc) ⊆ U ∧ f (Fin.last m') ∈ U) := by
          simp only [Finset.subset_iff, Finset.mem_image, Finset.mem_univ, true_and,
            forall_exists_index, forall_apply_eq_imp_iff]
          constructor
          · intro h; exact ⟨fun i => h i.castSucc, h (Fin.last m')⟩
          · intro ⟨h1, h2⟩ i; exact Fin.lastCases h2 h1 i
        have hprod : (List.ofFn fun k : Fin (m' + 1) => A (f k)).prod =
            (List.ofFn fun k : Fin m' => A (f k.castSucc)).prod * A (f (Fin.last m')) := by
          rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
        by_cases hf : univ.image f ⊆ U
        · simp only [hf, himg.mp hf, and_self, ↓reduceIte, hprod, e, Equiv.coe_fn_mk]
        · have hf' : ¬(univ.image (fun i : Fin m' => f i.castSucc) ⊆ U ∧ f (Fin.last m') ∈ U) :=
            fun h => hf (himg.mpr h)
          simp only [hf, hf', ↓reduceIte, e, Equiv.coe_fn_mk]
  -- Step 2: Count `{U ∈ powersetCard k univ | I ⊆ U}`
  have hcount : ∀ (I : Finset (Fin n)) (k : ℕ),
      ((Finset.powersetCard k (univ : Finset (Fin n))).filter (fun U => I ⊆ U)).card =
        if I.card ≤ k then Nat.choose (n - I.card) (k - I.card) else 0 := by
    intro I k
    by_cases hIk : I.card ≤ k
    · simp only [hIk, ↓reduceIte]
      have hcard_compl : (univ \ I : Finset (Fin n)).card = n - I.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [← hcard_compl, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun U _ => U \ I) ?_ ?_ ?_
      · intro U hU
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl I), ?_⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU.2, hU.1.2]
      · intro U1 hU1 U2 hU2 heq
        simp only [Finset.mem_filter] at hU1 hU2
        rw [← Finset.sdiff_union_of_subset hU1.2, ← Finset.sdiff_union_of_subset hU2.2, heq]
      · intro V hV
        simp only [Finset.mem_powersetCard] at hV
        refine ⟨V ∪ I, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard]
          have hdisj : Disjoint V I :=
            Finset.disjoint_of_subset_left hV.1 disjoint_sdiff_self_left
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
          rw [Finset.card_union_of_disjoint hdisj, hV.2, Nat.sub_add_cancel hIk]
        · have hdisj : Disjoint V I :=
            Finset.disjoint_of_subset_left hV.1 disjoint_sdiff_self_left
          exact Finset.union_sdiff_cancel_right hdisj
    · simp only [hIk, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro U hU hIU
      exact hIk ((Finset.mem_powersetCard.mp hU).2 ▸ Finset.card_le_card hIU)
  -- Step 3: Binomial alternating sum identity
  have hbinom : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      (∑ k ∈ Finset.Icc 1 m,
        (-1 : ℤ) ^ (m - k) * (Nat.choose (n - k) (m - k) : ℤ) *
          (if r ≤ k then (Nat.choose (n - r) (k - r) : ℤ) else 0)) =
      if r = m then 1 else 0 := by
    intro r hr1 hrm
    have hsplit_Icc :
        (∑ k ∈ Finset.Icc 1 m,
          (-1 : ℤ) ^ (m - k) * (Nat.choose (n - k) (m - k) : ℤ) *
            (if r ≤ k then (Nat.choose (n - r) (k - r) : ℤ) else 0)) =
        ∑ k ∈ Finset.Icc r m,
          (-1 : ℤ) ^ (m - k) * ((Nat.choose (n - k) (m - k) * Nat.choose (n - r) (k - r) : ℕ) : ℤ) := by
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc hr1 (le_refl m))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hrk : r ≤ k := (Finset.mem_Icc.mp hk).1
        simp only [hrk, ↓reduceIte, Nat.cast_mul]; ring
      · intro k hk hnot
        have hlt : ¬(r ≤ k) := fun hrk => hnot (Finset.mem_Icc.mpr ⟨hrk, (Finset.mem_Icc.mp hk).2⟩)
        simp only [hlt, ↓reduceIte, mul_zero]
    rw [hsplit_Icc]
    -- Reindex `k = r + j`, `j ∈ range (m - r + 1)`
    have hreindex :
        (∑ k ∈ Finset.Icc r m,
          (-1 : ℤ) ^ (m - k) * ((Nat.choose (n - k) (m - k) * Nat.choose (n - r) (k - r) : ℕ) : ℤ)) =
        (Nat.choose (n - r) (m - r) : ℤ) *
          ∑ j ∈ Finset.range (m - r + 1), (-1 : ℤ) ^ ((m - r) - j) * (Nat.choose (m - r) j : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - r) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq
        simp only [Finset.mem_Icc] at hk1 hk2; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨r + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hsub : m - k = (m - r) - (k - r) := by omega
        have hch : Nat.choose (n - k) (m - k) * Nat.choose (n - r) (k - r) =
            Nat.choose (n - r) (m - r) * Nat.choose (m - r) (k - r) := by
          have h1 := Nat.choose_mul (n := n - r) (k := m - r) (s := k - r) (by omega)
          have h2 : n - r - (k - r) = n - k := by omega
          have h3 : m - r - (k - r) = m - k := by omega
          rw [h2, h3] at h1
          linarith [Nat.mul_comm (Nat.choose (n - r) (k - r)) (Nat.choose (n - k) (m - k))]
        rw [hch, hsub, Nat.cast_mul]; ring
    rw [hreindex]
    have halt : (∑ j ∈ Finset.range (m - r + 1),
        (-1 : ℤ) ^ ((m - r) - j) * (Nat.choose (m - r) j : ℤ)) =
        (1 + (-1 : ℤ)) ^ (m - r) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ => by simp [one_pow]
    rw [halt]
    by_cases hrm_eq : r = m
    · subst hrm_eq; simp
    · have hpos : m - r ≠ 0 := by omega
      simp [hrm_eq, zero_pow hpos]
  -- Step 4: Assemble RHS and collapse to `distinctWordSum m A`
  have hrhs :
      (∑ k ∈ Finset.Icc 1 m,
        (((-1 : ℤ) ^ (m - k) * (Nat.choose (n - k) (m - k) : ℤ)) •
          ∑ U ∈ Finset.powersetCard k (univ : Finset (Fin n)), (∑ i ∈ U, A i) ^ m)) =
      ∑ f : Fin m → Fin n,
        (if (univ.image f).card = m then (1 : ℤ) else 0) • (List.ofFn fun k => A (f k)).prod := by
    simp_rw [hpow]
    have hswap1 : ∀ k : ℕ,
        (∑ U ∈ Finset.powersetCard k (univ : Finset (Fin n)),
          ∑ f : Fin m → Fin n,
            if univ.image f ⊆ U then (List.ofFn fun j => A (f j)).prod else 0) =
        ∑ f : Fin m → Fin n,
          ((if (univ.image f).card ≤ k then
              Nat.choose (n - (univ.image f).card) (k - (univ.image f).card) else 0 : ℕ) : ℤ) •
            (List.ofFn fun j => A (f j)).prod := by
      intro k
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, hcount (univ.image f) k, natCast_zsmul]
    simp_rw [hswap1, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp_rw [smul_smul, ← Finset.sum_smul]
    have hr1 : 1 ≤ (univ.image f).card := by
      have hne : (univ : Finset (Fin m)).Nonempty := by
        rw [Finset.univ_nonempty_iff]
        exact ⟨⟨0, hm1⟩⟩
      exact Finset.one_le_card.mpr (hne.image f)
    have hrm : (univ.image f).card ≤ m := by
      calc (univ.image f).card ≤ (univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by simp
    have hcoeff := hbinom (univ.image f).card hr1 hrm
    have hcoeff_eq :
        (∑ k ∈ Finset.Icc 1 m,
          (-1 : ℤ) ^ (m - k) * (Nat.choose (n - k) (m - k) : ℤ) *
            ((if (univ.image f).card ≤ k then
                Nat.choose (n - (univ.image f).card) (k - (univ.image f).card) else 0 : ℕ) : ℤ)) =
        if (univ.image f).card = m then (1 : ℤ) else 0 := by
      convert hcoeff using 2 with k
      split_ifs <;> simp
    rw [hcoeff_eq]
  rw [hrhs]
  -- Step 5: Match injective tuples `f : Fin m → Fin n` with `Fin m ↪ Fin n`
  unfold distinctWordSum
  have hinj_iff : ∀ f : Fin m → Fin n, (univ.image f).card = m ↔ Function.Injective f := by
    intro f
    constructor
    · intro h
      have h' : (univ.image f).card = (univ : Finset (Fin m)).card := by simpa using h
      have hinjOn := Finset.injOn_of_card_image_eq h'
      intro a b hab
      exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
    · intro h
      simpa using Finset.card_image_of_injective univ h
  symm
  trans (∑ f ∈ (univ : Finset (Fin m → Fin n)).filter (fun f => (univ.image f).card = m),
      (List.ofFn fun k => A (f k)).prod)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> simp
  · refine Finset.sum_bij (fun f hf => ⟨f, (hinj_iff f).mp (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f1 _ f2 _ heq; exact congrArg DFunLike.coe heq
    · intro σ _
      exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinj_iff σ).mpr σ.injective⟩, rfl⟩
    · intro _ _; rfl

end RechtReAMGM
