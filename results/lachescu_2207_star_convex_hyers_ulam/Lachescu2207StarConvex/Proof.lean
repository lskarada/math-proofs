module

public import Lachescu2207StarConvex.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lachescu2207StarConvex

private lemma quadratic_exact_star_convex {N : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin N))) (m : ℝ) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (c : ℝ) (hc : 0 ≤ c) :
    IsDeltaOmegaMStarConvex C m 0 (fun t => c * t ^ 2) (fun x => c * ‖x‖ ^ 2) := by
  intro x _ y _ lam hlam0 hlam1
  have hadd : ‖(1 - lam) • x + (lam * m) • y‖ ^ 2 =
      (1 - lam) ^ 2 * ‖x‖ ^ 2 + 2 * (1 - lam) * (lam * m) * @inner ℝ _ _ x y +
        (lam * m) ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    ring
  have hsub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * @inner ℝ _ _ x y + ‖y‖ ^ 2 :=
    norm_sub_sq_real x y
  have hslack :
      0 ≤ c * (1 - m) * lam * ((1 - lam) * ‖x‖ ^ 2 + m * lam * ‖y‖ ^ 2) := by
    positivity
  dsimp only
  rw [hadd, hsub]
  have hid :
      (1 - lam) * (c * ‖x‖ ^ 2) + m * lam * (c * ‖y‖ ^ 2) -
        m * lam * (1 - lam) * (c * (‖x‖ ^ 2 - 2 * @inner ℝ _ _ x y + ‖y‖ ^ 2)) + 0 -
        c * ((1 - lam) ^ 2 * ‖x‖ ^ 2 + 2 * (1 - lam) * (lam * m) * @inner ℝ _ _ x y +
          (lam * m) ^ 2 * ‖y‖ ^ 2) =
      c * (1 - m) * lam * ((1 - lam) * ‖x‖ ^ 2 + m * lam * ‖y‖ ^ 2) := by
    ring
  linarith [hid, hslack]

private lemma quadratic_shift_delta_star_convex {N : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin N))) (m : ℝ) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (c : ℝ) (hc : 0 ≤ c) (δ : ℝ) (hδ : 0 < δ) (K : ℝ) (hKm : (1 - m) * K = 1) :
    IsDeltaOmegaMStarConvex C m δ (fun t => c * t ^ 2) (fun x => c * ‖x‖ ^ 2 + K * δ) := by
  intro x hx y hy lam hlam0 hlam1
  have hq := quadratic_exact_star_convex C m hm0 hm1 c hc x hx y hy lam hlam0 hlam1
  have h1 : (1 - lam) * (K * δ) + m * lam * (K * δ) + δ - K * δ =
      (1 - lam) * δ + lam * (1 - (1 - m) * K) * δ := by
    ring
  rw [hKm] at h1
  have hpos : 0 < (1 - lam) * δ := mul_pos (sub_pos.mpr hlam1) hδ
  dsimp only at hq ⊢
  linarith

private lemma star_convex_at_zero_nonpos {N : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin N))) (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ C)
    (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) (ω : ℝ → ℝ) (hω0 : 0 ≤ ω 0)
    (Ψ : EuclideanSpace ℝ (Fin N) → ℝ) (hΨ : IsDeltaOmegaMStarConvex C m 0 ω Ψ) :
    Ψ 0 ≤ 0 := by
  have hstep := hΨ 0 h0 0 h0 (1 / 2) (by norm_num) (by norm_num)
  have hvec : (1 - (1 / 2 : ℝ)) • (0 : EuclideanSpace ℝ (Fin N)) +
      ((1 / 2 : ℝ) * m) • (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
    simp
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin N)) - 0‖ = 0 := by
    simp
  rw [hvec, hnorm] at hstep
  have hterm : 0 ≤ m * (1 / 2) * (1 - 1 / 2) * ω 0 := by positivity
  have hmul : ((1 - m) / 2) * Ψ 0 ≤ 0 := by linarith
  have hhalf : 0 < (1 - m) / 2 := by linarith
  nlinarith

theorem lachescu_2207_counterexample_m_obstruction_impl (N : ℕ) (hN : 1 ≤ N)
    (C : Set (EuclideanSpace ℝ (Fin N))) (hC : Convex ℝ C)
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ C)
    (c : ℝ) (hc : 0 ≤ c) (δ : ℝ) (hδ : 0 < δ) (k : ℝ) (hk : 0 < k) :
    ∃ (m : ℝ) (Φ : EuclideanSpace ℝ (Fin N) → ℝ),
      0 < m ∧ m ≤ 1 ∧
      IsDeltaOmegaMStarConvex C m δ (fun t => c * t ^ 2) Φ ∧
      (∃ Ψ₀, IsDeltaOmegaMStarConvex C m 0 (fun t => c * t ^ 2) Ψ₀) ∧
      ∀ Ψ, IsDeltaOmegaMStarConvex C m 0 (fun t => c * t ^ 2) Ψ →
        k * δ < |Φ 0 - Ψ 0| := by
  have _ := hN
  have _ := hC
  have _ := hk
  obtain ⟨K0, hK0⟩ := exists_nat_gt k
  let Knat : ℕ := max 2 K0
  let K : ℝ := (Knat : ℝ)
  have hK2 : (2 : ℝ) ≤ K := by
    dsimp only [K, Knat]
    exact_mod_cast le_max_left 2 K0
  have hkK : k < K := lt_of_lt_of_le hK0 (by dsimp only [K, Knat]; exact_mod_cast le_max_right 2 K0)
  have hKpos : 0 < K := by linarith
  let m : ℝ := (K - 1) / K
  have hm0 : 0 < m := div_pos (by linarith) hKpos
  have hm_lt : m < 1 := (div_lt_one hKpos).mpr (by linarith)
  have hm1 : m ≤ 1 := le_of_lt hm_lt
  have hKm : (1 - m) * K = 1 := by
    have hK0' : K ≠ 0 := ne_of_gt hKpos
    dsimp only [m]
    field_simp
    ring
  refine ⟨m, fun x => c * ‖x‖ ^ 2 + K * δ, hm0, hm1,
    quadratic_shift_delta_star_convex C m hm0 hm1 c hc δ hδ K hKm,
    ⟨fun x => c * ‖x‖ ^ 2, quadratic_exact_star_convex C m hm0 hm1 c hc⟩, ?_⟩
  intro Ψ hΨ
  have hΨ0 : Ψ 0 ≤ 0 :=
    star_convex_at_zero_nonpos C h0 m hm0 hm_lt (fun t => c * t ^ 2) (by norm_num) Ψ hΨ
  have hΦ0 : c * ‖(0 : EuclideanSpace ℝ (Fin N))‖ ^ 2 + K * δ = K * δ := by simp
  have hlt : k * δ < K * δ := mul_lt_mul_of_pos_right hkK hδ
  have hdiff : k * δ < (c * ‖(0 : EuclideanSpace ℝ (Fin N))‖ ^ 2 + K * δ) - Ψ 0 := by
    linarith
  exact lt_of_lt_of_le hdiff (le_abs_self _)

theorem lachescu_2207_counterexample_linear_modulus_impl (N : ℕ) (hN : 1 ≤ N) :
    IsDeltaOmegaMStarConvex (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
      1 (1 / 2) id (fun _ => 0) ∧
    ¬ ∃ Ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      IsDeltaOmegaMStarConvex
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) 1 0 id Ψ := by
  constructor
  · intro x hx y hy lam hlam0 hlam1
    have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hy' : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hxy : ‖x - y‖ ≤ 2 := by
      have htri := norm_sub_le x y
      linarith
    have hlam : lam * (1 - lam) ≤ 1 / 4 := by nlinarith [sq_nonneg (lam - 1 / 2)]
    have hlam_nn : 0 ≤ lam * (1 - lam) := by positivity
    have hprod : lam * (1 - lam) * ‖x - y‖ ≤ 1 / 2 := by
      nlinarith [hxy, hlam, hlam_nn, norm_nonneg (x - y)]
    dsimp only [id]
    linarith
  · rintro ⟨Ψ, hΨ⟩
    let i0 : Fin N := ⟨0, by omega⟩
    let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i0 (1 : ℝ)
    have he : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).1 i0
    let ψ : ℝ → ℝ := fun t => Ψ (t • e)
    have hmem : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        t • e ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
      intro t ht0 ht1
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht0, he, mul_one]
      exact ht1
    have hmid : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
        ψ ((s + t) / 2) ≤ (ψ s + ψ t) / 2 - |s - t| / 4 := by
      intro s t hs0 hs1 ht0 ht1
      have hstep := hΨ (s • e) (hmem s hs0 hs1) (t • e) (hmem t ht0 ht1)
        (1 / 2) (by norm_num) (by norm_num)
      have hcomb : (1 - (1 / 2 : ℝ)) • (s • e) + ((1 / 2 : ℝ) * 1) • (t • e) =
          ((s + t) / 2) • e := by
        rw [smul_smul, smul_smul, ← add_smul]
        congr 1
        ring
      have hdist : ‖s • e - t • e‖ = |s - t| := by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, he, mul_one]
      rw [hcomb, hdist] at hstep
      dsimp only [ψ, id] at hstep ⊢
      linarith
    let M : ℝ := ψ 1 - ψ (3 / 4) - (ψ (1 / 4) - ψ 0)
    obtain ⟨n0, hn0⟩ := exists_nat_gt (2 * M)
    let n : ℕ := max 1 n0
    have hn1 : 1 ≤ n := le_max_left 1 n0
    have hnM : 2 * M < (n : ℝ) :=
      lt_of_lt_of_le hn0 (by exact_mod_cast le_max_right 1 n0)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    let h : ℝ := 1 / (4 * (n : ℝ))
    have hh_pos : 0 < h := by positivity
    let x : ℕ → ℝ := fun k => (k : ℝ) * h
    let d : ℕ → ℝ := fun k => ψ (x (k + 1)) - ψ (x k)
    have hx_bounds : ∀ k : ℕ, k ≤ 4 * n → 0 ≤ x k ∧ x k ≤ 1 := by
      intro k hk
      refine ⟨by dsimp only [x]; positivity, ?_⟩
      dsimp only [x, h]
      rw [mul_one_div, div_le_one (by positivity)]
      exact_mod_cast hk
    have hd_step : ∀ k : ℕ, k + 2 ≤ 4 * n → d k + h ≤ d (k + 1) := by
      intro k hk
      have hxk := hx_bounds k (by omega)
      have hxk2 := hx_bounds (k + 2) hk
      have hm := hmid (x k) (x (k + 2)) hxk.1 hxk.2 hxk2.1 hxk2.2
      have havg : (x k + x (k + 2)) / 2 = x (k + 1) := by
        dsimp only [x]
        push_cast
        ring
      have hdiff : |x k - x (k + 2)| = 2 * h := by
        have heq : x k - x (k + 2) = -(2 * h) := by
          dsimp only [x]
          push_cast
          ring
        rw [heq, abs_neg, abs_of_pos (by linarith)]
      rw [havg, hdiff] at hm
      dsimp only [d]
      linarith
    have hd_iter : ∀ j k : ℕ, k + j + 1 ≤ 4 * n → d k + (j : ℝ) * h ≤ d (k + j) := by
      intro j
      induction j with
      | zero =>
        intro k _
        simp
      | succ j ih =>
        intro k hk
        have h1 := ih k (by omega)
        have h2 := hd_step (k + j) (by omega)
        have hidx : k + (j + 1) = (k + j) + 1 := by omega
        rw [hidx]
        push_cast
        linarith
    have hd_mono : ∀ a b : ℕ, a ≤ b → b + 1 ≤ 4 * n → d a ≤ d b := by
      intro a b hab hb
      have h1 := hd_iter (b - a) a (by omega)
      rw [Nat.add_sub_of_le hab] at h1
      have hnn : 0 ≤ ((b - a : ℕ) : ℝ) * h := by positivity
      linarith
    have hlower : ∀ r : ℕ, r ≤ n → ψ (x r) - ψ (x 0) ≤ (r : ℝ) * d n := by
      intro r
      induction r with
      | zero =>
        intro _
        simp
      | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        have h2 := hd_mono r n (by omega) (by omega)
        dsimp only [d] at h2
        push_cast
        linarith
    have hupper : ∀ r : ℕ, r ≤ n →
        (r : ℝ) * d (3 * n) ≤ ψ (x (3 * n + r)) - ψ (x (3 * n)) := by
      intro r
      induction r with
      | zero =>
        intro _
        simp
      | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        have h2 := hd_mono (3 * n) (3 * n + r) (by omega) (by omega)
        dsimp only [d] at h2
        have hidx : 3 * n + (r + 1) = (3 * n + r) + 1 := by omega
        rw [hidx]
        push_cast
        linarith
    have hmid_jump : d n + 1 / 2 ≤ d (3 * n) := by
      have h1 := hd_iter (2 * n) n (by omega)
      have hidx : n + 2 * n = 3 * n := by omega
      rw [hidx] at h1
      have hval : ((2 * n : ℕ) : ℝ) * h = 1 / 2 := by
        dsimp only [h]
        push_cast
        field_simp
        ring
      linarith
    have hx0 : x 0 = 0 := by simp [x]
    have hxn : x n = 1 / 4 := by
      dsimp only [x, h]
      field_simp
    have hx3n : x (3 * n) = 3 / 4 := by
      dsimp only [x, h]
      push_cast
      field_simp
    have hx4n : x (3 * n + n) = 1 := by
      dsimp only [x, h]
      push_cast
      field_simp
      ring
    have hL : ψ (1 / 4) - ψ 0 ≤ (n : ℝ) * d n := by
      simpa [hx0, hxn] using hlower n le_rfl
    have hU : (n : ℝ) * d (3 * n) ≤ ψ 1 - ψ (3 / 4) := by
      simpa [hx3n, hx4n] using hupper n le_rfl
    have hJ : (n : ℝ) * (d n + 1 / 2) ≤ (n : ℝ) * d (3 * n) :=
      mul_le_mul_of_nonneg_left hmid_jump (le_of_lt hn_pos)
    dsimp only [M] at hnM
    linarith

theorem lachescu_2207_problem1_disproof_impl (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ k : ℝ, 0 < k ∧
      ∀ (C : Set (EuclideanSpace ℝ (Fin N))),
        Convex ℝ C → (0 : EuclideanSpace ℝ (Fin N)) ∈ C →
      ∀ (m : ℝ), 0 < m → m ≤ 1 →
      ∀ (ω : ℝ → ℝ), (∀ t, 0 ≤ t → 0 ≤ ω t) → ω 0 = 0 →
      ∀ (δ : ℝ), 0 < δ →
      ∀ (Φ : EuclideanSpace ℝ (Fin N) → ℝ), IsDeltaOmegaMStarConvex C m δ ω Φ →
        ∃ Ψ : EuclideanSpace ℝ (Fin N) → ℝ,
          IsDeltaOmegaMStarConvex C m 0 ω Ψ ∧ ∀ x ∈ C, |Φ x - Ψ x| ≤ k * δ := by
  rintro ⟨k, hk, hstab⟩
  obtain ⟨m, Φ, hm0, hm1, hΦ, _, hgap⟩ :=
    lachescu_2207_counterexample_m_obstruction_impl N hN Set.univ convex_univ
      (Set.mem_univ 0) 1 (by norm_num) 1 (by norm_num) k hk
  obtain ⟨Ψ, hΨ, hbound⟩ :=
    hstab Set.univ convex_univ (Set.mem_univ 0) m hm0 hm1
      (fun t => 1 * t ^ 2) (fun t _ => by positivity) (by norm_num)
      1 (by norm_num) Φ hΦ
  have h1 := hbound 0 (Set.mem_univ 0)
  have h2 := hgap Ψ hΨ
  linarith

end Lachescu2207StarConvex
