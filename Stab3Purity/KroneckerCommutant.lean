module

public import Stab3Purity.CliffordGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity

/-! # Pure-Kernel Kronecker Dot-Product Engine, Cauchy–Schwarz PSD Certificate, & Signed-Permutation Commutant Algebra -/

/-! ## Part 1: Kronecker Substitution (`Nat.mul` Exact Dot-Product Theorem) -/

/-- Exact Kronecker polynomial packing of `f : Fin N → ℕ` in base `B`: `∑ i, f i * B ^ i`. -/
def kronPack {N : ℕ} (B : ℕ) (f : Fin N → ℕ) : ℕ :=
  ∑ i : Fin N, f i * B ^ i.1

/-- Reverse Kronecker polynomial packing of `g : Fin N → ℕ` in base `B`: `∑ j, g j * B ^ (N - 1 - j)`. -/
def kronPackRev {N : ℕ} (B : ℕ) (g : Fin N → ℕ) : ℕ :=
  ∑ j : Fin N, g j * B ^ (N - 1 - j.1)

/-- Helper: if every coefficient `c k < B` for `k < m`, then `∑ k ∈ range m, c k * B ^ k < B ^ m`. -/
lemma sum_radix_lt_pow (B : ℕ) (hB : 0 < B) : ∀ (m : ℕ) (c : ℕ → ℕ),
    (∀ k < m, c k < B) → ∑ k ∈ Finset.range m, c k * B ^ k < B ^ m := by
  intro m
  induction m with
  | zero => intro c _; simp
  | succ m ih =>
    intro c hc
    rw [Finset.sum_range_succ]
    have hlt := ih c (fun k hk => hc k (Nat.lt_succ_of_lt hk))
    have hcm : c m ≤ B - 1 := Nat.le_sub_one_of_lt (hc m (Nat.lt_succ_self m))
    have hmul : c m * B ^ m ≤ (B - 1) * B ^ m := Nat.mul_le_mul_right _ hcm
    have hpow : B ^ (m + 1) = B ^ m + (B - 1) * B ^ m := by
      have hB1 : 1 + (B - 1) = B := by omega
      calc B ^ (m + 1) = B * B ^ m := pow_succ' B m
        _ = (1 + (B - 1)) * B ^ m := by rw [hB1]
        _ = B ^ m + (B - 1) * B ^ m := by rw [add_mul, one_mul]
    omega

/-- Exact Kronecker Dot-Product Theorem:
If `0 < N`, `∀ i, f i < M`, `∀ j, g j < M`, and `N * M * M < B`, then
`((kronPack B f * kronPackRev B g) / B ^ (N - 1)) % B = ∑ i : Fin N, f i * g i`! -/
theorem kronecker_dot_eq {N : ℕ} (hN : 0 < N) (B M : ℕ)
    (f g : Fin N → ℕ)
    (hf : ∀ i, f i < M) (hg : ∀ j, g j < M)
    (hB : N * M * M < B) :
    ((kronPack B f * kronPackRev B g) / B ^ (N - 1)) % B = ∑ i : Fin N, f i * g i := by
  have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  -- Define convolution coefficient `conv k = ∑ (i, j) with i.1 + (N - 1 - j.1) = k, f i * g j`!
  let conv : ℕ → ℕ := fun k =>
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1.1 + (N - 1 - p.2.1) = k),
      f p.1 * g p.2
  have hprod : kronPack B f * kronPackRev B g = ∑ k ∈ Finset.range (2 * N - 1), conv k * B ^ k := by
    unfold kronPack kronPackRev
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin N × Fin N)),
        p.1.1 + (N - 1 - p.2.1) ∈ Finset.range (2 * N - 1) := by
      intro p _
      rw [Finset.mem_range]
      have h1 := p.1.2; have h2 := p.2.2; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [conv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hk := (Finset.mem_filter.mp hp).2
    rw [← hk, pow_add]
    ring
  -- Bound every `conv k < B`: for fixed `k`, each `i : Fin N` determines AT MOST ONE `j : Fin N`!
  have hconv_lt : ∀ k, conv k < B := by
    intro k
    let S_k : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i.1 + (N - 1) ≥ k ∧ i.1 + (N - 1) - k < N
    have hle_sum : conv k ≤ ∑ i ∈ S_k, M * M := by
      unfold conv
      have hsub : (Finset.univ.filter fun p : Fin N × Fin N => p.1.1 + (N - 1 - p.2.1) = k) ⊆
          S_k.image (fun i => (i, if h : i.1 + (N - 1) - k < N then ⟨i.1 + (N - 1) - k, h⟩ else ⟨0, hN⟩)) := by
        intro p hp
        have hkeq := (Finset.mem_filter.mp hp).2
        have h1 := p.1.2; have h2 := p.2.2
        have hge : p.1.1 + (N - 1) ≥ k := by omega
        have hlt : p.1.1 + (N - 1) - k < N := by omega
        refine Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, hlt⟩, ?_⟩
        simp only [hlt, ↓reduceDIte]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      refine le_trans (Finset.sum_le_sum_of_subset hsub) ?_
      rw [Finset.sum_image (fun a _ b _ h => congr_arg Prod.fst h)]
      refine Finset.sum_le_sum fun i _ => ?_
      exact Nat.mul_le_mul (le_of_lt (hf _)) (le_of_lt (hg _))
    have htot : conv k ≤ N * (M * M) := by
      refine le_trans hle_sum ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (le_trans (Finset.card_le_univ S_k) (by simp))
    have hmul_assoc : N * (M * M) = N * M * M := by ring
    omega
  -- Exact middle coefficient: `conv (N - 1) = ∑ i : Fin N, f i * g i`!
  have hmid : conv (N - 1) = ∑ i : Fin N, f i * g i := by
    unfold conv
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p1 hp1 p2 hp2 heq
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      have hp12 := p1.2.2; have hp22 := p2.2.2
      exact Prod.ext heq (Fin.ext (by have := congr_arg Fin.val heq; omega))
    · intro i _
      refine ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      dsimp only; have := i.2; omega
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      have hp1 := p.1.2; have hp2 := p.2.2
      have heq : p.2 = p.1 := Fin.ext (by omega)
      rw [heq]
  -- Split `∑ k < 2N - 1` into `lo (< N-1)`, `mid (= N-1)`, and `hi (>= N)`!
  have hsplit : ∑ k ∈ Finset.range (2 * N - 1), conv k * B ^ k =
      (∑ k ∈ Finset.range (N - 1), conv k * B ^ k) +
      conv (N - 1) * B ^ (N - 1) +
      (∑ k ∈ Finset.Ico N (2 * N - 1), conv k * B ^ (k - N)) * B ^ N := by
    have hle1 : N - 1 ≤ N := by omega
    have hle2 : N ≤ 2 * N - 1 := by omega
    have h1 : Finset.range (2 * N - 1) = Finset.range N ∪ Finset.Ico N (2 * N - 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range N) (Finset.Ico N (2 * N - 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    rw [h1, Finset.sum_union hdisj]
    have hN_eq : N = (N - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hN_eq, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : N ≤ k := (Finset.mem_Ico.mp hk).1
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkN]
  rw [hprod, hsplit]
  set lo := ∑ k ∈ Finset.range (N - 1), conv k * B ^ k
  set mid := conv (N - 1)
  set hi := ∑ k ∈ Finset.Ico N (2 * N - 1), conv k * B ^ (k - N)
  have hlo_lt : lo < B ^ (N - 1) := sum_radix_lt_pow B hB_pos (N - 1) conv (fun k _ => hconv_lt k)
  have hmid_lt : mid < B := hconv_lt (N - 1)
  have hpow_pos : 0 < B ^ (N - 1) := Nat.pow_pos hB_pos
  have hpowN : B ^ N = B * B ^ (N - 1) := by
    have hN_eq : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hN_eq, pow_succ']
  have hrew : lo + mid * B ^ (N - 1) + hi * B ^ N = lo + (mid + hi * B) * B ^ (N - 1) := by
    rw [hpowN]; ring
  rw [hrew, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlo_lt, zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid_lt, hmid]

/-- Signed Kronecker Dot-Product Corollary: shifts signed integers `a, b ∈ (-M, M)` by `+M`! -/
theorem kronecker_signed_dot_eq {N : ℕ} (hN : 0 < N) (B M : ℕ)
    (a b : Fin N → ℤ)
    (ha : ∀ i, -(M : ℤ) < a i ∧ a i < (M : ℤ))
    (hb : ∀ j, -(M : ℤ) < b j ∧ b j < (M : ℤ))
    (hB : N * (2 * M) * (2 * M) < B) :
    let f : Fin N → ℕ := fun i => (a i + (M : ℤ)).toNat
    let g : Fin N → ℕ := fun j => (b j + (M : ℤ)).toNat
    ((((kronPack B f * kronPackRev B g) / B ^ (N - 1)) % B : ℕ) : ℤ) =
      (∑ i : Fin N, a i * b i) + (M : ℤ) * (∑ i : Fin N, a i) +
      (M : ℤ) * (∑ i : Fin N, b i) + (N : ℤ) * (M : ℤ) * (M : ℤ) := by
  intro f g
  have hf : ∀ i, f i < 2 * M := fun i => by have := ha i; dsimp [f]; omega
  have hg : ∀ j, g j < 2 * M := fun j => by have := hb j; dsimp [g]; omega
  rw [kronecker_dot_eq hN B (2 * M) f g hf hg hB]
  push_cast
  have hterm : ∀ i : Fin N, (f i : ℤ) * (g i : ℤ) = a i * b i + (M : ℤ) * a i + (M : ℤ) * b i + (M : ℤ) * (M : ℤ) := by
    intro i
    have hfi : (f i : ℤ) = a i + (M : ℤ) := by have := ha i; dsimp [f]; omega
    have hgi : (g i : ℤ) = b i + (M : ℤ) := by have := hb i; dsimp [g]; omega
    rw [hfi, hgi]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## Part 2: Universal Cauchy–Schwarz PSD Certificate (`Q = R² + ε P + Δ`, `Tr(Δ²) ≤ ε²`) -/

/-- Universal 20-line PSD theorem:
If `P, R, Δ` are symmetric real `N × N` matrices with `P² = P`, `P Δ = Δ`,
`Q = R² + ε P + Δ`, `0 ≤ ε`, and `‖Δ‖_F² ≤ ε²`, then `vᵀ Q v ≥ 0` for EVERY `v : Fin N → ℝ`! -/
theorem quadForm_nonneg_of_sqrt_frob {N : ℕ}
    (P Q R Δ : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hP_sym : P.IsSymm) (hR_sym : R.IsSymm) (hΔ_sym : Δ.IsSymm)
    (hP2 : P * P = P)
    (hPΔ : P * Δ = Δ)
    (hQ : Q = R * R + ε • P + Δ)
    (hfrob : ∑ i : Fin N, ∑ j : Fin N, (Δ i j) ^ 2 ≤ ε ^ 2)
    (v : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i * Q i j * v j := by
  -- 1. `vᵀ (R * R) v = ∑ k, (R v)_k² ≥ 0`
  have hR2 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i * (R * R) i j * v j := by
    have heq : ∑ i : Fin N, ∑ j : Fin N, v i * (R * R) i j * v j =
        ∑ k : Fin N, (∑ i : Fin N, R k i * v i) ^ 2 := by
      have h1 : ∀ i j : Fin N, v i * (R * R) i j * v j =
          ∑ k : Fin N, (R k i * v i) * (R k j * v j) := by
        intro i j
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsym : R i k = R k i := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hR_sym k) i
        rw [hsym]; ring
      simp_rw [h1]
      have hswap : ∀ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (R k i * v i) * (R k j * v j) =
          ∑ k : Fin N, ∑ j : Fin N, (R k i * v i) * (R k j * v j) := fun _ => Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sq, Finset.sum_mul_sum]
    rw [heq]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  -- 2. `vᵀ P v = ∑ k, (P v)_k²`
  let w : Fin N → ℝ := fun k => ∑ i : Fin N, P k i * v i
  have hPv : ∑ i : Fin N, ∑ j : Fin N, v i * P i j * v j = ∑ k : Fin N, (w k) ^ 2 := by
    conv_lhs => rw [← hP2]
    have h1 : ∀ i j : Fin N, v i * (P * P) i j * v j =
        ∑ k : Fin N, (P k i * v i) * (P k j * v j) := by
      intro i j
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsym : P i k = P k i := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hP_sym k) i
      rw [hsym]; ring
    simp_rw [h1]
    have hswap : ∀ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, P k i * v i * (P k j * v j) =
        ∑ k : Fin N, ∑ j : Fin N, P k i * v i * (P k j * v j) := fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [w, sq, Finset.sum_mul_sum]
  -- 3. `vᵀ Δ v = wᵀ Δ w` (since `Δ = P Δ P`)
  have hΔP : P * Δ * P = Δ := by
    have hright : Δ * P = Δ := by
      have ht := congr_arg Matrix.transpose hPΔ
      rw [Matrix.transpose_mul, hP_sym.eq, hΔ_sym.eq] at ht
      exact ht
    rw [hPΔ, hright]
  have hΔv : ∑ i : Fin N, ∑ j : Fin N, v i * Δ i j * v j = ∑ a : Fin N, ∑ b : Fin N, w a * Δ a b * w b := by
    conv_lhs => rw [← hΔP]
    symm
    have hrhs : ∑ a : Fin N, ∑ b : Fin N, w a * Δ a b * w b =
        ∑ i : Fin N, ∑ j : Fin N, v i * (∑ a : Fin N, ∑ b : Fin N, P i a * Δ a b * P b j) * v j := by
      have hexp : ∀ a b : Fin N, w a * Δ a b * w b =
          ∑ i : Fin N, ∑ j : Fin N, (v i * (P i a * Δ a b * P b j) * v j) := by
        intro a b
        simp only [w]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsym : P a i = P i a := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hP_sym i) a
        rw [hsym]; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      simp_rw [show ∀ b : Fin N, (∑ a : Fin N, ∑ i : Fin N, ∑ j : Fin N, v i * (P i a * Δ a b * P b j) * v j) =
          ∑ i : Fin N, ∑ a : Fin N, ∑ j : Fin N, v i * (P i a * Δ a b * P b j) * v j from fun _ => Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [show ∀ b : Fin N, (∑ a : Fin N, ∑ j : Fin N, v i * (P i a * Δ a b * P b j) * v j) =
          ∑ j : Fin N, ∑ a : Fin N, v i * (P i a * Δ a b * P b j) * v j from fun _ => Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hrhs]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  -- 4. Cauchy–Schwarz on `Fin N × Fin N`: `(wᵀ Δ w)² ≤ ‖Δ‖_F² * (‖w‖²)² ≤ (ε * ‖w‖²)²`!
  have hcs : (∑ a : Fin N, ∑ b : Fin N, w a * Δ a b * w b) ^ 2 ≤ (ε * ∑ k : Fin N, (w k) ^ 2) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
      (fun p => Δ p.1 p.2) (fun p => w p.1 * w p.2)
    have hL : ∑ p : Fin N × Fin N, Δ p.1 p.2 * (w p.1 * w p.2) =
        ∑ a : Fin N, ∑ b : Fin N, w a * Δ a b * w b := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hR1 : ∑ p : Fin N × Fin N, (Δ p.1 p.2) ^ 2 = ∑ a : Fin N, ∑ b : Fin N, (Δ a b) ^ 2 :=
      Fintype.sum_prod_type _
    have hR2 : ∑ p : Fin N × Fin N, (w p.1 * w p.2) ^ 2 = (∑ k : Fin N, (w k) ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hL, hR1, hR2] at h1
    have hwnn : 0 ≤ (∑ k : Fin N, (w k) ^ 2) ^ 2 := sq_nonneg _
    calc (∑ a : Fin N, ∑ b : Fin N, w a * Δ a b * w b) ^ 2
        ≤ (∑ a : Fin N, ∑ b : Fin N, (Δ a b) ^ 2) * (∑ k : Fin N, (w k) ^ 2) ^ 2 := h1
      _ ≤ ε ^ 2 * (∑ k : Fin N, (w k) ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hfrob hwnn
      _ = (ε * ∑ k : Fin N, (w k) ^ 2) ^ 2 := by ring
  have hbound : 0 ≤ ε * (∑ k : Fin N, (w k) ^ 2) + ∑ a : Fin N, ∑ b : Fin N, w a * Δ a b * w b := by
    have hpos : 0 ≤ ε * ∑ k : Fin N, (w k) ^ 2 := mul_nonneg hε (Finset.sum_nonneg fun k _ => sq_nonneg _)
    nlinarith
  -- 5. Combine `vᵀ Q v = vᵀ R² v + ε vᵀ P v + vᵀ Δ v ≥ 0`!
  have hQ_exp : ∑ i : Fin N, ∑ j : Fin N, v i * Q i j * v j =
      (∑ i : Fin N, ∑ j : Fin N, v i * (R * R) i j * v j) +
      ε * (∑ i : Fin N, ∑ j : Fin N, v i * P i j * v j) +
      (∑ i : Fin N, ∑ j : Fin N, v i * Δ i j * v j) := by
    rw [hQ]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ i j : Fin N, v i * ((R * R) i j + ε * P i j + Δ i j) * v j =
        v i * (R * R) i j * v j + ε * (v i * P i j * v j) + v i * Δ i j * v j := fun i j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hQ_exp, hPv, hΔv]
  linarith

/-! ## Part 3: Signed-Permutation Group Action & Equivariant Matrix Algebra -/

/-- A signed-permutation action of a group `G` on `Fin N`. -/
structure SignedPermAction (G : Type*) [Group G] (N : ℕ) where
  perm : G → Equiv.Perm (Fin N)
  sgn : G → Fin N → Bool
  perm_mul : ∀ g h i, perm (g * h) i = perm g (perm h i)
  sgn_mul : ∀ g h i, sgn (g * h) i = xor (sgn h i) (sgn g (perm h i))

def IsEquivMat {G : Type*} [Group G] {N : ℕ} (act : SignedPermAction G N)
    (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ (g : G) (i j : Fin N),
    A (act.perm g i) (act.perm g j) = sgnReal (act.sgn g i) * sgnReal (act.sgn g j) * A i j

lemma IsEquivMat.mul {G : Type*} [Group G] {N : ℕ} {act : SignedPermAction G N}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsEquivMat act A) (hB : IsEquivMat act B) :
    IsEquivMat act (A * B) := by
  intro g i j
  simp only [Matrix.mul_apply]
  rw [← Fintype.sum_equiv (act.perm g) (fun k => A (act.perm g i) (act.perm g k) * B (act.perm g k) (act.perm g j))
    (fun k => A (act.perm g i) k * B k (act.perm g j)) (fun _ => rfl)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hA g i k, hB g k j]
  have hsq : sgnReal (act.sgn g k) * sgnReal (act.sgn g k) = 1 := by
    simpa [sq] using sgnReal_sq (act.sgn g k)
  calc sgnReal (act.sgn g i) * sgnReal (act.sgn g k) * A i k *
        (sgnReal (act.sgn g k) * sgnReal (act.sgn g j) * B k j)
      = (sgnReal (act.sgn g k) * sgnReal (act.sgn g k)) *
        (sgnReal (act.sgn g i) * sgnReal (act.sgn g j) * (A i k * B k j)) := by ring
    _ = sgnReal (act.sgn g i) * sgnReal (act.sgn g j) * (A i k * B k j) := by rw [hsq, one_mul]

lemma IsEquivMat.add {G : Type*} [Group G] {N : ℕ} {act : SignedPermAction G N}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsEquivMat act A) (hB : IsEquivMat act B) :
    IsEquivMat act (A + B) := by
  intro g i j; simp only [Matrix.add_apply, hA g i j, hB g i j]; ring

lemma IsEquivMat.smul {G : Type*} [Group G] {N : ℕ} {act : SignedPermAction G N}
    {A : Matrix (Fin N) (Fin N) ℝ} (c : ℝ) (hA : IsEquivMat act A) :
    IsEquivMat act (c • A) := by
  intro g i j; simp only [Matrix.smul_apply, smul_eq_mul, hA g i j]; ring

/-- If two symmetric `G`-equivariant matrices agree on a covering set of representative pairs `(u_s, v_s)`,
then they are IDENTICAL on all `N × N` entries! -/
lemma eq_of_isEquiv_on_cover {G : Type*} [Group G] {N M : ℕ} {act : SignedPermAction G N}
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA_sym : A.IsSymm) (hB_sym : B.IsSymm)
    (hA_eq : IsEquivMat act A) (hB_eq : IsEquivMat act B)
    (u v : Fin M → Fin N)
    (hcover : ∀ i j : Fin N, ∃ (s : Fin M) (g : G),
      (act.perm g (u s) = i ∧ act.perm g (v s) = j) ∨ (act.perm g (u s) = j ∧ act.perm g (v s) = i))
    (hagree : ∀ s : Fin M, A (u s) (v s) = B (u s) (v s)) :
    A = B := by
  ext i j
  obtain ⟨s, g, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩ := hcover i j
  · rw [← hi, ← hj, hA_eq g (u s) (v s), hB_eq g (u s) (v s), hagree s]
  · have hAs : A i j = A j i := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hA_sym j) i
    have hBs : B i j = B j i := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hB_sym j) i
    rw [hAs, hBs, ← hj, ← hi, hA_eq g (u s) (v s), hB_eq g (u s) (v s), hagree s]

end Stab3Purity
