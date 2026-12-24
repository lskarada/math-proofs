import MathStudio.Solutions.PS1D_Part1

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

/-- Theorem 1 (Exact Irrational Upper Bound for `d = 4, n = 3`): `F(4, 3) ≤ (47 - √13) / 36`.
Completely closed by Lemmas 1–4! -/
theorem mean_selection_d4_n3_upper {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Fin 4 → ℝ) :
    ∃ I : Fin 3 → Fin N,
      sqLoss x (tupleMean x I) ≤
        ((47 - Real.sqrt 13) / 36) * sqLoss x (meanVec x) := by
  have hsq13 : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h13_hi : Real.sqrt 13 < 361 / 100 := by
    have : (Real.sqrt 13) ^ 2 < (361 / 100 : ℝ) ^ 2 := by rw [hsq13]; norm_num
    nlinarith [Real.sqrt_nonneg 13]
  have hρ4_ge : (1 / 5 : ℝ) ≤ (11 - Real.sqrt 13) / 36 := by linarith
  have hrew : (47 - Real.sqrt 13) / 36 = 1 + (11 - Real.sqrt 13) / 36 := by ring
  rw [hrew]
  refine upper_of_sorted_simplex hN (by linarith) x (fun p y hp hp_sum hsort hcenter => ?_)
  have hV_nn : 0 ≤ ∑ i : Fin 5, p i * normSq (y i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (normSq_nonneg _))
  by_cases h1 : 4 / 9 ≤ p 0 ∨ 2 / 9 ≤ p 1
  · obtain ⟨J, hJ⟩ := lemma1_upward_star (le_refl 4) p y hp hp_sum hsort hcenter h1
    exact ⟨J, le_trans hJ (mul_le_mul_of_nonneg_right hρ4_ge hV_nn)⟩
  push Not at h1; obtain ⟨hp0_lt, hp1_lt29⟩ := h1
  by_cases hS : 4 / 9 ≤ p 0 + p 1
  · by_cases hp1_16 : 1 / 6 ≤ p 1
    · obtain ⟨J, hJ⟩ := lemma2_A2 (le_refl 4) p y hp hp_sum hcenter hp0_lt hp1_16 hp1_lt29 hS
      exact ⟨J, le_trans hJ (mul_le_mul_of_nonneg_right hρ4_ge hV_nn)⟩
    · push Not at hp1_16
      have hp0_gt13 : 1 / 3 < p 0 := by
        have hsum5 : p 0 + p 1 + p 2 + p 3 + p 4 = 1 := by simpa [Fin.sum_univ_five] using hp_sum
        have h12 : p 2 ≤ p 1 := hsort 1 2 (by decide)
        have h13 : p 3 ≤ p 1 := hsort 1 3 (by decide)
        have h14 : p 4 ≤ p 1 := hsort 1 4 (by decide)
        linarith
      have hp0_lo : 5 / 18 ≤ p 0 := by linarith
      exact lemma3_uncapped_pin0 (le_refl 4) p y hp hp_sum hsort hcenter hp0_lo hp0_lt hp1_16
        (Rd_bound_d4 hp0_gt13 hp0_lt)
  · push Not at hS
    -- Since `p 0 + p 1 < 4/9` and `p 2 ≥ p 3 ≥ p 4`, we have `3 * p 2 ≥ p 2 + p 3 + p 4 > 5/9`, so `p 2 ≥ 1/6`!
    have hp2_ge : 1 / 6 ≤ p 2 := by
      have hsum5 : p 0 + p 1 + p 2 + p 3 + p 4 = 1 := by
        simpa [Fin.sum_univ_five] using hp_sum
      have h23 : p 3 ≤ p 2 := hsort 2 3 (by decide)
      have h24 : p 4 ≤ p 2 := hsort 2 4 (by decide)
      linarith
    obtain ⟨J, hJ⟩ := lemma4_A3 (le_refl 4) p y hp hp_sum hsort hcenter hS hp2_ge
    exact ⟨J, le_trans hJ (mul_le_mul_of_nonneg_right hρ4_ge hV_nn)⟩

/-! ### Wave 2: Lemma 5 (`Pin-(0,1)`), Lemma 6 & 6b (Capped Pin-0), Theorem 3 (`d = 5`), Lemmas 7a & 7b (`d = 6`) -/

/-- Universal quadratic nonnegativity helper on `[0, B]` (`B > 0`):
necessary and sufficient via endpoint checks plus interior-vertex discriminant check. -/
lemma quad_nonneg_on_zero_bound {B c2 c1 c0 x : ℝ}
    (hB : 0 < B) (hx0 : 0 ≤ x) (hx1 : x ≤ B)
    (h0 : 0 ≤ c0) (hB_val : 0 ≤ c2 * B ^ 2 + c1 * B + c0)
    (hvert : 0 < c2 → c1 < 0 → 0 < 2 * c2 * B + c1 → 0 ≤ 4 * c2 * c0 - c1 ^ 2) :
    0 ≤ c2 * x ^ 2 + c1 * x + c0 := by
  by_cases hc2 : c2 ≤ 0
  · have hid : B * (c2 * x ^ 2 + c1 * x + c0) =
        (B - x) * c0 + x * (c2 * B ^ 2 + c1 * B + c0) + (-c2) * B * x * (B - x) := by ring
    have hnn : 0 ≤ (B - x) * c0 + x * (c2 * B ^ 2 + c1 * B + c0) + (-c2) * B * x * (B - x) := by
      have h1 : 0 ≤ B - x := by linarith
      have h2 : 0 ≤ -c2 := by linarith
      positivity
    nlinarith
  · push Not at hc2
    by_cases hc1 : 0 ≤ c1
    · positivity
    · push Not at hc1
      by_cases hv : 2 * c2 * B + c1 ≤ 0
      · have hid : c2 * x ^ 2 + c1 * x + c0 =
            (c2 * B ^ 2 + c1 * B + c0) + (B - x) * (-(2 * c2 * B + c1)) + c2 * (B - x) ^ 2 := by ring
        have h1 : 0 ≤ B - x := by linarith
        have h2 : 0 ≤ -(2 * c2 * B + c1) := by linarith
        rw [hid]; positivity
      · push Not at hv
        have hd := hvert hc2 hc1 hv
        have hid : 4 * c2 * (c2 * x ^ 2 + c1 * x + c0) =
            (2 * c2 * x + c1) ^ 2 + (4 * c2 * c0 - c1 ^ 2) := by ring
        nlinarith [sq_nonneg (2 * c2 * x + c1)]

lemma quad_nonneg_on_zero_sixth {c2 c1 c0 x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 6)
    (h0 : 0 ≤ c0) (h16 : 0 ≤ c2 / 36 + c1 / 6 + c0)
    (hvert : 0 < c2 → c1 < 0 → 0 < c2 / 3 + c1 → 0 ≤ 4 * c2 * c0 - c1 ^ 2) :
    0 ≤ c2 * x ^ 2 + c1 * x + c0 := by
  refine quad_nonneg_on_zero_bound (B := 1 / 6) (by norm_num) hx0 hx1 h0 ?_ ?_
  · linarith
  · intro hc2 hc1 hv; exact hvert hc2 hc1 (by linarith)

/-- Standalone 1D coordinate identity for Lemma 5 (`Pin-(0,1) + Pair`), keeping heartbeats tiny. -/
lemma lemma5_pin01_coord {d : ℕ} (hd : 5 ≤ d)
    (p z : Fin (d + 1) → ℝ)
    (hcenter : ∑ i, p i * z i = 0)
    (i0 i1 : Fin (d + 1)) (h01 : i0 ≠ i1)
    (T : Finset (Fin (d + 1))) (hT : T = (Finset.univ.erase i0).erase i1)
    (hsum_T : ∑ j ∈ T, p j = 1 - (p i0 + p i1))
    (hS_pos : 0 < p i0 + p i1) (h4m9S : 0 < 4 - 9 * (p i0 + p i1))
    (q α w u0 u1 : Fin (d + 1) → ℝ) (Q2 Astar Atot Alpha : ℝ)
    (hQ2_def : Q2 = ∑ j ∈ T, q j)
    (hAstar_def : Astar = 2 * (Q2 + 1) / (4 - 9 * (p i0 + p i1)))
    (hAtot_def : Atot = (2 * (5 - 9 * (p i0 + p i1)) * Q2 + 2) / (4 - 9 * (p i0 + p i1)))
    (hAlpha_def : Alpha = ∑ j ∈ T, α j) (hAlpha_pos : 0 < Alpha)
    (hAlpha_eq : Alpha = (1 - (p i0 + p i1)) * (Q2 + 1) / (4 - 9 * (p i0 + p i1)) -
      (2 - 6 * (p i0 + p i1)) / 3 * Q2 - (1 - (p i0 + p i1)) / 3)
    (hq_id : ∀ j ∈ T, (1 - 6 * p j) * q j = p j)
    (hsum_pq : ∑ j ∈ T, p j * q j = (Q2 - (1 - (p i0 + p i1))) / 6)
    (hα_eq : ∀ j ∈ T, α j = (Astar * p j - 2 * (1 - 2 * (p i0 + p i1) - 2 * p j) * q j) / 2)
    (hw_def : ∀ j ∈ T, w j = (p i0 * p i1 / (p i0 + p i1)) * Atot * (α j / Alpha))
    (hu0_def : ∀ j ∈ T, u0 j = ((p i0 / (p i0 + p i1)) * α j - w j) / 2)
    (hu1_def : ∀ j ∈ T, u1 j = ((p i1 / (p i0 + p i1)) * α j - w j) / 2)
    (hsum_pair_T : ∑ j ∈ T, ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) =
      (1 - (p i0 + p i1)) * Q2 - ∑ j ∈ T, p j * q j) :
    (∑ j ∈ T, (u0 j * ((z i0 + z i0 + z j) / 3) ^ 2 +
      u1 j * ((z i1 + z i1 + z j) / 3) ^ 2 +
      w j * ((z i0 + z i1 + z j) / 3) ^ 2)) +
    (∑ j ∈ T, ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) *
      ((p i0 / (p i0 + p i1)) * ((z i0 + z j + z k) / 3) ^ 2 +
        (p i1 / (p i0 + p i1)) * ((z i1 + z j + z k) / 3) ^ 2)) =
    ((Astar / 4 + Q2 + 1 / 2) / 9) * ∑ i : Fin (d + 1), p i * (z i) ^ 2 := by
  let p0 := p i0; let p1 := p i1; let S := p0 + p1
  have hS' : p0 + p1 ≠ 0 := ne_of_gt hS_pos
  have h4m9S' : 4 - S * 9 ≠ 0 := by dsimp only [S, p0, p1]; linarith
  let l0 := p0 / S; let l1 := p1 / S
  have hl_sum : l0 + l1 = 1 := by dsimp only [l0, l1, S]; field_simp [hS']
  let z0 := z i0; let z1 := z i1
  let zS := l0 * z0 + l1 * z1
  let Vc : ℝ := ∑ i : Fin (d + 1), p i * (z i) ^ 2
  let Vm : ℝ := Vc - (p0 * p1 / S) * (z0 - z1) ^ 2
  have h1_mem : i1 ∈ (Finset.univ.erase i0 : Finset (Fin (d + 1))) :=
    Finset.mem_erase.mpr ⟨Ne.symm h01, Finset.mem_univ _⟩
  have htail_y : ∑ j ∈ T, p j * z j = -(S * zS) := by
    have hs1 : p i0 * z i0 + ∑ j ∈ Finset.univ.erase i0, p j * z j = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun i => p i * z i) (Finset.mem_univ i0)]; exact hcenter
    have hs2 : p i1 * z i1 + ∑ j ∈ T, p j * z j = ∑ j ∈ Finset.univ.erase i0, p j * z j := by
      rw [hT]; exact Finset.add_sum_erase (Finset.univ.erase i0) (fun i => p i * z i) h1_mem
    have hSz : S * zS = p0 * z0 + p1 * z1 := by
      dsimp only [zS, l0, l1, S]; field_simp [hS']
    have h0' : p i0 * z i0 = p0 * z0 := rfl
    have h1' : p i1 * z i1 = p1 * z1 := rfl
    linarith only [hs1, hs2, hSz, h0', h1']
  have htail_sq : ∑ j ∈ T, p j * (z j) ^ 2 = Vm - S * zS ^ 2 := by
    have hs1 : p i0 * (z i0) ^ 2 + ∑ j ∈ Finset.univ.erase i0, p j * (z j) ^ 2 = Vc :=
      Finset.add_sum_erase Finset.univ (fun i => p i * (z i) ^ 2) (Finset.mem_univ i0)
    have hs2 : p i1 * (z i1) ^ 2 + ∑ j ∈ T, p j * (z j) ^ 2 = ∑ j ∈ Finset.univ.erase i0, p j * (z j) ^ 2 := by
      rw [hT]; exact Finset.add_sum_erase (Finset.univ.erase i0) (fun i => p i * (z i) ^ 2) h1_mem
    have horth : p0 * z0 ^ 2 + p1 * z1 ^ 2 = S * zS ^ 2 + (p0 * p1 / S) * (z0 - z1) ^ 2 := by
      dsimp only [zS, l0, l1, S]; field_simp [hS']; ring
    have hVm_def : Vm = Vc - (p0 * p1 / S) * (z0 - z1) ^ 2 := rfl
    have h0' : p i0 * (z i0) ^ 2 = p0 * z0 ^ 2 := rfl
    have h1' : p i1 * (z i1) ^ 2 = p1 * z1 ^ 2 := rfl
    linarith only [hs1, hs2, horth, hVm_def, h0', h1']
  have hsplit1 : ∀ j ∈ T,
      u0 j * ((z0 + z0 + z j) / 3) ^ 2 + u1 j * ((z1 + z1 + z j) / 3) ^ 2 +
        w j * ((z0 + z1 + z j) / 3) ^ 2 =
      (α j / 2) * ((2 * zS + z j) / 3) ^ 2 +
        ((2 * l0 * l1 * α j - w j) / 9) * (z0 - z1) ^ 2 := by
    intro j hj; rw [hu0_def j hj, hu1_def j hj]
    have h1 : l1 = 1 - l0 := by linarith only [hl_sum]
    change ((l0 * α j - w j) / 2) * ((z0 + z0 + z j) / 3) ^ 2 +
      ((l1 * α j - w j) / 2) * ((z1 + z1 + z j) / 3) ^ 2 +
      w j * ((z0 + z1 + z j) / 3) ^ 2 =
      (α j / 2) * ((2 * (l0 * z0 + l1 * z1) + z j) / 3) ^ 2 +
        ((2 * l0 * l1 * α j - w j) / 9) * (z0 - z1) ^ 2
    rw [h1]; ring
  have hsplit2 : ∀ j k : Fin (d + 1),
      l0 * ((z0 + z j + z k) / 3) ^ 2 + l1 * ((z1 + z j + z k) / 3) ^ 2 =
      ((zS + z j + z k) / 3) ^ 2 + (l0 * l1 / 9) * (z0 - z1) ^ 2 := by
    intro j k
    have h1 : l1 = 1 - l0 := by linarith only [hl_sum]
    change l0 * ((z0 + z j + z k) / 3) ^ 2 + l1 * ((z1 + z j + z k) / 3) ^ 2 =
      ((l0 * z0 + l1 * z1 + z j + z k) / 3) ^ 2 + (l0 * l1 / 9) * (z0 - z1) ^ 2
    rw [h1]; ring
  rw [Finset.sum_congr rfl hsplit1, Finset.sum_add_distrib]
  have hpair_split : ∑ j ∈ T, ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) *
        (l0 * ((z0 + z j + z k) / 3) ^ 2 + l1 * ((z1 + z j + z k) / 3) ^ 2) =
      (∑ j ∈ T, ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) * ((zS + z j + z k) / 3) ^ 2) +
      ((1 - S) * Q2 - ∑ j ∈ T, p j * q j) * (l0 * l1 / 9) * (z0 - z1) ^ 2 := by
    have hrew : ∀ j ∈ T, ∀ k ∈ T,
        (if j ≠ k then q j * p k else (0 : ℝ)) *
          (l0 * ((z0 + z j + z k) / 3) ^ 2 + l1 * ((z1 + z j + z k) / 3) ^ 2) =
        (if j ≠ k then q j * p k else (0 : ℝ)) * ((zS + z j + z k) / 3) ^ 2 +
        (if j ≠ k then q j * p k else (0 : ℝ)) * ((l0 * l1 / 9) * (z0 - z1) ^ 2) := by
      intro j _ k _; rw [hsplit2]; ring
    rw [Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun k hk => hrew j hj k hk))]
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsum_pair_T]; ring
  change (∑ j ∈ T, (α j / 2) * ((2 * zS + z j) / 3) ^ 2) +
    (∑ j ∈ T, ((2 * l0 * l1 * α j - w j) / 9) * (z0 - z1) ^ 2) +
    (∑ j ∈ T, ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) *
      (l0 * ((z0 + z j + z k) / 3) ^ 2 + l1 * ((z1 + z j + z k) / 3) ^ 2)) =
    ((Astar / 4 + Q2 + 1 / 2) / 9) * Vc
  rw [hpair_split]
  have hpartA : (∑ j ∈ T, (α j / 2) * ((2 * zS + z j) / 3) ^ 2) +
      (∑ j ∈ T, ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) * ((zS + z j + z k) / 3) ^ 2) =
      ((Astar / 4 + Q2 + 1 / 2) / 9) * Vm := by
    have hinner : ∀ j ∈ T,
        ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) * ((zS + z j + z k) / 3) ^ 2 =
        (1 / 9 : ℝ) * (q j * Vm + q j * (1 - S - 4 * p j) * (z j) ^ 2 +
          q j * (1 - 4 * S - p j) * zS ^ 2 + 2 * q j * (1 - 2 * S - 2 * p j) * zS * z j) := by
      intro j hj
      have hfull : ∑ k ∈ T, p k * ((zS + z j + z k) / 3) ^ 2 =
          (1 / 9 : ℝ) * ((zS + z j) ^ 2 * (1 - S) - 2 * (zS + z j) * (S * zS) + (Vm - S * zS ^ 2)) := by
        have h1 : ∑ k ∈ T, p k * ((zS + z j + z k) / 3) ^ 2 =
            (1 / 9 : ℝ) * ((zS + z j) ^ 2 * (∑ k ∈ T, p k) +
              2 * (zS + z j) * (∑ k ∈ T, p k * z k) + ∑ k ∈ T, p k * (z k) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        rw [h1, hsum_T, htail_y, htail_sq]; ring
      have hsp := Finset.add_sum_erase T (fun k => p k * ((zS + z j + z k) / 3) ^ 2) hj
      have hpull : ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) * ((zS + z j + z k) / 3) ^ 2 =
          q j * ∑ k ∈ T.erase j, p k * ((zS + z j + z k) / 3) ^ 2 := by
        have hsp2 := Finset.add_sum_erase T (fun k => (if j ≠ k then q j * p k else (0 : ℝ)) * ((zS + z j + z k) / 3) ^ 2) hj
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add] at hsp2
        rw [← hsp2, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hne : j ≠ k := Ne.symm (Finset.mem_erase.mp hk).1
        simp [hne]; ring
      rw [hpull, show ∑ k ∈ T.erase j, p k * ((zS + z j + z k) / 3) ^ 2 =
        (∑ k ∈ T, p k * ((zS + z j + z k) / 3) ^ 2) - p j * ((zS + z j + z j) / 3) ^ 2 by linarith only [hsp],
        hfull]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_add_distrib]
    have hcomb : ∀ j ∈ T,
        (α j / 2) * ((2 * zS + z j) / 3) ^ 2 +
          (1 / 9 : ℝ) * (q j * Vm + q j * (1 - S - 4 * p j) * (z j) ^ 2 +
            q j * (1 - 4 * S - p j) * zS ^ 2 + 2 * q j * (1 - 2 * S - 2 * p j) * zS * z j) =
        (1 / 9 : ℝ) * (q j * Vm + (Astar / 4 + 1 / 2) * p j * (z j) ^ 2 +
          (Astar * p j - (1 - 3 * p j) * q j) * zS ^ 2 + Astar * zS * (p j * z j)) := by
      intro j hj; rw [hα_eq j hj]
      have hq1 := hq_id j hj
      calc ((Astar * p j - 2 * (1 - 2 * S - 2 * p j) * q j) / 2 / 2) * ((2 * zS + z j) / 3) ^ 2 +
            (1 / 9 : ℝ) * (q j * Vm + q j * (1 - S - 4 * p j) * (z j) ^ 2 +
              q j * (1 - 4 * S - p j) * zS ^ 2 + 2 * q j * (1 - 2 * S - 2 * p j) * zS * z j)
          = (1 / 9 : ℝ) * (q j * Vm + (Astar / 4 * p j + (1 / 2) * ((1 - 6 * p j) * q j)) * (z j) ^ 2 +
              (Astar * p j - (1 - 3 * p j) * q j) * zS ^ 2 + Astar * zS * (p j * z j)) := by ring
        _ = _ := by rw [hq1]; ring
    rw [Finset.sum_congr rfl hcomb, ← Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib]
    have s1 : ∑ j ∈ T, q j * Vm = Q2 * Vm := by rw [← Finset.sum_mul, hQ2_def]
    have s2 : ∑ j ∈ T, (Astar / 4 + 1 / 2) * p j * (z j) ^ 2 = (Astar / 4 + 1 / 2) * (Vm - S * zS ^ 2) := by
      rw [← htail_sq, Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    have s3 : ∑ j ∈ T, (Astar * p j - (1 - 3 * p j) * q j) * zS ^ 2 =
        (Astar * (1 - S) - (Q2 - 3 * ∑ j ∈ T, p j * q j)) * zS ^ 2 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_T]
      have h13 : ∑ j ∈ T, (1 - 3 * p j) * q j = Q2 - 3 * ∑ j ∈ T, p j * q j := by
        have : ∀ j ∈ T, (1 - 3 * p j) * q j = q j - 3 * (p j * q j) := fun j _ => by ring
        rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, hQ2_def]
      rw [h13]
    have s4 : ∑ j ∈ T, Astar * zS * (p j * z j) = Astar * zS * (-(S * zS)) := by
      rw [← Finset.mul_sum, htail_y]
    rw [s1, s2, s3, s4, hsum_pq, hAstar_def]
    dsimp only [S, p0, p1]
    have h4m9_ne : 4 - 9 * (p i0 + p i1) ≠ 0 := ne_of_gt h4m9S
    field_simp [h4m9_ne]; ring
  have hpartB : (∑ j ∈ T, ((2 * l0 * l1 * α j - w j) / 9) * (z0 - z1) ^ 2) +
      ((1 - S) * Q2 - ∑ j ∈ T, p j * q j) * (l0 * l1 / 9) * (z0 - z1) ^ 2 =
      ((Astar / 4 + Q2 + 1 / 2) / 9) * ((p0 * p1 / S) * (z0 - z1) ^ 2) := by
    have hsum_w : ∑ j ∈ T, w j = (p0 * p1 / S) * Atot := by
      have : ∀ j ∈ T, w j = ((p0 * p1 / S) * Atot / Alpha) * α j := fun j hj => by
        rw [hw_def j hj]; ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ← hAlpha_def]
      field_simp [ne_of_gt hAlpha_pos]
    have hsum_B1 : ∑ j ∈ T, ((2 * l0 * l1 * α j - w j) / 9) * (z0 - z1) ^ 2 =
        ((2 * l0 * l1 * Alpha - (p0 * p1 / S) * Atot) / 9) * (z0 - z1) ^ 2 := by
      have hdiv9 : ∀ j ∈ T, (2 * l0 * l1 * α j - w j) / 9 = (1 / 9 : ℝ) * (2 * l0 * l1 * α j - w j) :=
        fun j _ => by ring
      rw [← Finset.sum_mul, Finset.sum_congr rfl hdiv9, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← hAlpha_def, hsum_w]; ring
    rw [hsum_B1, hsum_pq, hAlpha_eq, hAstar_def, hAtot_def]
    dsimp only [l0, l1, S, p0, p1]
    have h4m9_ne : 4 - 9 * (p i0 + p i1) ≠ 0 := ne_of_gt h4m9S
    have hS_ne : p i0 + p i1 ≠ 0 := ne_of_gt hS_pos
    have hkey : ((2 * (p i0 / (p i0 + p i1)) * (p i1 / (p i0 + p i1)) *
        ((1 - (p i0 + p i1)) * (Q2 + 1) / (4 - 9 * (p i0 + p i1)) -
          (2 - 6 * (p i0 + p i1)) / 3 * Q2 - (1 - (p i0 + p i1)) / 3) -
        p i0 * p i1 / (p i0 + p i1) *
          ((2 * (5 - 9 * (p i0 + p i1)) * Q2 + 2) / (4 - 9 * (p i0 + p i1)))) / 9 +
        ((1 - (p i0 + p i1)) * Q2 - (Q2 - (1 - (p i0 + p i1))) / 6) *
          (p i0 / (p i0 + p i1) * (p i1 / (p i0 + p i1)) / 9) -
        ((2 * (Q2 + 1) / (4 - 9 * (p i0 + p i1)) / 4 + Q2 + 1 / 2) / 9) *
          (p i0 * p i1 / (p i0 + p i1))) * ((p i0 + p i1) ^ 2 * (4 - 9 * (p i0 + p i1))) = 0 := by
      have hc1 : (p i0 / (p i0 + p i1)) * (p i0 + p i1) = p i0 := div_mul_cancel₀ _ hS_ne
      have hc2 : (p i1 / (p i0 + p i1)) * (p i0 + p i1) = p i1 := div_mul_cancel₀ _ hS_ne
      have hc3 : (p i0 * p i1 / (p i0 + p i1)) * (p i0 + p i1) = p i0 * p i1 := div_mul_cancel₀ _ hS_ne
      have hc4 : ((1 - (p i0 + p i1)) * (Q2 + 1) / (4 - 9 * (p i0 + p i1))) * (4 - 9 * (p i0 + p i1)) =
          (1 - (p i0 + p i1)) * (Q2 + 1) := div_mul_cancel₀ _ h4m9_ne
      have hc5 : ((2 * (5 - 9 * (p i0 + p i1)) * Q2 + 2) / (4 - 9 * (p i0 + p i1))) * (4 - 9 * (p i0 + p i1)) =
          2 * (5 - 9 * (p i0 + p i1)) * Q2 + 2 := div_mul_cancel₀ _ h4m9_ne
      have hc6 : (2 * (Q2 + 1) / (4 - 9 * (p i0 + p i1))) * (4 - 9 * (p i0 + p i1)) = 2 * (Q2 + 1) :=
        div_mul_cancel₀ _ h4m9_ne
      have hden_prod : (p i0 + p i1) ^ 2 * (4 - 9 * (p i0 + p i1)) =
          (p i0 + p i1) * (p i0 + p i1) * (4 - 9 * (p i0 + p i1)) := by ring
      calc _ = 2 / 9 * ((p i0 / (p i0 + p i1)) * (p i0 + p i1)) * ((p i1 / (p i0 + p i1)) * (p i0 + p i1)) *
              (((1 - (p i0 + p i1)) * (Q2 + 1) / (4 - 9 * (p i0 + p i1))) * (4 - 9 * (p i0 + p i1)) -
                ((2 - 6 * (p i0 + p i1)) / 3 * Q2 + (1 - (p i0 + p i1)) / 3) * (4 - 9 * (p i0 + p i1))) -
            1 / 9 * (p i0 + p i1) * ((p i0 * p i1 / (p i0 + p i1)) * (p i0 + p i1)) *
              (((2 * (5 - 9 * (p i0 + p i1)) * Q2 + 2) / (4 - 9 * (p i0 + p i1))) * (4 - 9 * (p i0 + p i1))) +
            1 / 9 * ((1 - (p i0 + p i1)) * Q2 - (Q2 - (1 - (p i0 + p i1))) / 6) *
              ((p i0 / (p i0 + p i1)) * (p i0 + p i1)) * ((p i1 / (p i0 + p i1)) * (p i0 + p i1)) * (4 - 9 * (p i0 + p i1)) -
            1 / 9 * (p i0 + p i1) * ((p i0 * p i1 / (p i0 + p i1)) * (p i0 + p i1)) *
              (1 / 4 * ((2 * (Q2 + 1) / (4 - 9 * (p i0 + p i1))) * (4 - 9 * (p i0 + p i1))) +
                (Q2 + 1 / 2) * (4 - 9 * (p i0 + p i1))) := by ring
        _ = 0 := by rw [hc1, hc2, hc3, hc4, hc5, hc6]; ring
    have hcoeff0 : (2 * (p i0 / (p i0 + p i1)) * (p i1 / (p i0 + p i1)) *
        ((1 - (p i0 + p i1)) * (Q2 + 1) / (4 - 9 * (p i0 + p i1)) -
          (2 - 6 * (p i0 + p i1)) / 3 * Q2 - (1 - (p i0 + p i1)) / 3) -
        p i0 * p i1 / (p i0 + p i1) *
          ((2 * (5 - 9 * (p i0 + p i1)) * Q2 + 2) / (4 - 9 * (p i0 + p i1)))) / 9 +
        ((1 - (p i0 + p i1)) * Q2 - (Q2 - (1 - (p i0 + p i1))) / 6) *
          (p i0 / (p i0 + p i1) * (p i1 / (p i0 + p i1)) / 9) =
        ((2 * (Q2 + 1) / (4 - 9 * (p i0 + p i1)) / 4 + Q2 + 1 / 2) / 9) *
          (p i0 * p i1 / (p i0 + p i1)) := by
      have hne : (p i0 + p i1) ^ 2 * (4 - 9 * (p i0 + p i1)) ≠ 0 := by positivity
      have := (mul_eq_zero.mp hkey).resolve_right hne
      linarith only [this]
    have hstep := congrArg (· * (z0 - z1) ^ 2) hcoeff0
    linarith only [hstep]
  have hVm_add : Vm + (p0 * p1 / S) * (z0 - z1) ^ 2 = Vc := by dsimp only [Vm]; ring
  linarith only [hpartA, hpartB, hVm_add]

/-- Pure-real monotonicity helper for Lemma 5 (keeps `lemma5_pin01` well under 100k heartbeats). -/
lemma lemma5_coeff_le {m_tail S Q2 Astar Z ρ : ℝ} (hm4 : 4 ≤ m_tail)
    (hS_lo : 1 / 3 ≤ S) (hS_hi : S < 4 / 9)
    (hden_d : 0 < m_tail - 6 + 6 * S)
    (hAstar : Astar = 2 * (Q2 + 1) / (4 - 9 * S))
    (hZ : Z = (1 - S) / 4 * Astar + Q2 / 2)
    (hQ2_ge : m_tail * (1 - S) / (m_tail - 6 * (1 - S)) ≤ Q2)
    (hρ : (m_tail * (1 - S) * (9 - 18 * S) + (5 - 9 * S) * (m_tail - 6 + 6 * S)) /
        (9 * (1 - S) * (m_tail - 6 + 6 * S + 5 * m_tail * (1 - 2 * S))) ≤ ρ) :
    (Astar / 4 + Q2 + 1 / 2) / 9 ≤ Z * ρ := by
  rw [hZ]
  have h1mS : 0 < 1 - S := by linarith
  have h4m9S : 0 < 4 - 9 * S := by linarith
  have h4m9S' : 4 - S * 9 ≠ 0 := by linarith
  have h1m2S : 0 < 1 - 2 * S := by linarith
  have hden_big : 0 < 9 * (1 - S) * (m_tail - 6 + 6 * S + 5 * m_tail * (1 - 2 * S)) := by
    have : 0 < 5 * m_tail * (1 - 2 * S) := by positivity
    positivity
  have hρ_ge15 : 1 / 5 ≤ ρ := by
    have h1 : (1 / 5 : ℝ) ≤ (m_tail * (1 - S) * (9 - 18 * S) + (5 - 9 * S) * (m_tail - 6 + 6 * S)) /
        (9 * (1 - S) * (m_tail - 6 + 6 * S + 5 * m_tail * (1 - 2 * S))) := by
      rw [div_le_div_iff₀ (by norm_num) hden_big]
      nlinarith only [hm4, hS_lo, hS_hi, hden_d]
    linarith only [h1, hρ]
  let Qmin : ℝ := m_tail * (1 - S) / (m_tail - 6 + 6 * S)
  have hQ2_ge' : Qmin ≤ Q2 := by
    dsimp only [Qmin]
    have : m_tail - 6 * (1 - S) = m_tail - 6 + 6 * S := by ring
    rwa [this] at hQ2_ge
  have hQmin_eq : 9 * ρ * ((1 - S) + 5 * (1 - 2 * S) * Qmin) - (5 - 9 * S + 9 * (1 - 2 * S) * Qmin) =
      (9 * ρ * (1 - S) * (m_tail - 6 + 6 * S + 5 * m_tail * (1 - 2 * S)) -
        (m_tail * (1 - S) * (9 - 18 * S) + (5 - 9 * S) * (m_tail - 6 + 6 * S))) / (m_tail - 6 + 6 * S) := by
    rw [eq_div_iff (ne_of_gt hden_d)]
    dsimp only [Qmin]
    have hmul_cancel : m_tail * (1 - S) / (m_tail - 6 + 6 * S) * (m_tail - 6 + 6 * S) = m_tail * (1 - S) :=
      div_mul_cancel₀ _ (ne_of_gt hden_d)
    calc (9 * ρ * (1 - S + 5 * (1 - 2 * S) * (m_tail * (1 - S) / (m_tail - 6 + 6 * S))) -
            (5 - 9 * S + 9 * (1 - 2 * S) * (m_tail * (1 - S) / (m_tail - 6 + 6 * S)))) * (m_tail - 6 + 6 * S)
        = (9 * ρ * (1 - S) - (5 - 9 * S)) * (m_tail - 6 + 6 * S) +
            (45 * ρ - 9) * (1 - 2 * S) * (m_tail * (1 - S) / (m_tail - 6 + 6 * S) * (m_tail - 6 + 6 * S)) := by ring
      _ = (9 * ρ * (1 - S) - (5 - 9 * S)) * (m_tail - 6 + 6 * S) +
            (45 * ρ - 9) * (1 - 2 * S) * (m_tail * (1 - S)) := by rw [hmul_cancel]
      _ = 9 * ρ * (1 - S) * (m_tail - 6 + 6 * S + 5 * m_tail * (1 - 2 * S)) -
            (m_tail * (1 - S) * (9 - 18 * S) + (5 - 9 * S) * (m_tail - 6 + 6 * S)) := by ring
  have hQmin_nn : 0 ≤ 9 * ρ * ((1 - S) + 5 * (1 - 2 * S) * Qmin) - (5 - 9 * S + 9 * (1 - 2 * S) * Qmin) := by
    rw [hQmin_eq]
    refine div_nonneg ?_ (le_of_lt hden_d)
    rw [div_le_iff₀ hden_big] at hρ; linarith only [hρ]
  have hQ2_nn_ineq : 0 ≤ 9 * ρ * ((1 - S) + 5 * (1 - 2 * S) * Q2) - (5 - 9 * S + 9 * (1 - 2 * S) * Q2) := by
    have hmon : 0 ≤ (45 * ρ - 9) * (1 - 2 * S) := by nlinarith only [hρ_ge15, h1m2S]
    nlinarith only [hQmin_nn, hQ2_ge', hmon]
  have hid : 18 * (4 - 9 * S) * (((1 - S) / 4 * Astar + Q2 / 2) * ρ - (Astar / 4 + Q2 + 1 / 2) / 9) =
      9 * ρ * ((1 - S) + 5 * (1 - 2 * S) * Q2) - (5 - 9 * S + 9 * (1 - 2 * S) * Q2) := by
    rw [hAstar]; field_simp [ne_of_gt h4m9S, h4m9S']; ring
  nlinarith only [h4m9S, hQ2_nn_ineq, hid]

/-- Standalone final assembly for Lemma 5 (`W, trip, hZ, havg`), keeping `q, α, w, u0, u1` opaque. -/
lemma lemma5_pin01_finalize {d : ℕ}
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (i0 i1 : Fin (d + 1)) (T : Finset (Fin (d + 1)))
    (S l0 l1 Q2 Astar Alpha ρ : ℝ)
    (hl0 : 0 < l0) (hl1 : 0 < l1) (hl_sum : l0 + l1 = 1)
    (h1mS : 0 < 1 - S) (hA_pos : 0 < Astar) (hQ2_nn : 0 ≤ Q2)
    (q α w u0 u1 : Fin (d + 1) → ℝ)
    (hq_nn : ∀ j, 0 ≤ q j) (hw_nn : ∀ j, 0 ≤ w j)
    (hu0_nn : ∀ j, 0 ≤ u0 j) (hu1_nn : ∀ j, 0 ≤ u1 j)
    (hAlpha_def : Alpha = ∑ j ∈ T, α j)
    (hu_sum : ∀ j ∈ T, u0 j + u1 j + w j = α j / 2)
    (hsum_pair_T : ∑ j ∈ T, ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) =
      (1 - S) * Q2 - ∑ j ∈ T, p j * q j)
    (hAlpha_half : Alpha / 2 + ((1 - S) * Q2 - ∑ j ∈ T, p j * q j) = (1 - S) / 4 * Astar + Q2 / 2)
    (hcoeff : (Astar / 4 + Q2 + 1 / 2) / 9 ≤ ((1 - S) / 4 * Astar + Q2 / 2) * ρ)
    (hcoord : ∀ c : Fin d,
      (∑ j ∈ T, (u0 j * ((y i0 c + y i0 c + y j c) / 3) ^ 2 +
        u1 j * ((y i1 c + y i1 c + y j c) / 3) ^ 2 +
        w j * ((y i0 c + y i1 c + y j c) / 3) ^ 2)) +
      (∑ j ∈ T, ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) *
        (l0 * ((y i0 c + y j c + y k c) / 3) ^ 2 + l1 * ((y i1 c + y j c + y k c) / 3) ^ 2)) =
      ((Astar / 4 + Q2 + 1 / 2) / 9) * ∑ i : Fin (d + 1), p i * (y i c) ^ 2) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ ρ * ∑ i, p i * normSq (y i) := by
  let W : (Fin 3 × Fin (d + 1)) ⊕ (Bool × Fin (d + 1) × Fin (d + 1)) → ℝ := fun o =>
    match o with
    | Sum.inl (t, j) => if j ∈ T then ![u0 j, u1 j, w j] t else 0
    | Sum.inr (b, j, k) => if j ∈ T ∧ k ∈ T ∧ j ≠ k then (if b then l1 else l0) * q j * p k else 0
  let trip : (Fin 3 × Fin (d + 1)) ⊕ (Bool × Fin (d + 1) × Fin (d + 1)) →
      Fin (d + 1) × Fin (d + 1) × Fin (d + 1) := fun o =>
    match o with
    | Sum.inl (t, j) => ![(i0, i0, j), (i1, i1, j), (i0, i1, j)] t
    | Sum.inr (b, j, k) => if b then (i1, j, k) else (i0, j, k)
  have hW_nn : ∀ o, 0 ≤ W o := by
    intro o; rcases o with ⟨t, j⟩ | ⟨b, j, k⟩
    · dsimp only [W]; split_ifs
      · fin_cases t
        · exact hu0_nn j
        · exact hu1_nn j
        · exact hw_nn j
      · exact le_refl 0
    · dsimp only [W]
      by_cases h1 : j ∈ T ∧ k ∈ T ∧ j ≠ k
      · rw [if_pos h1]
        have hb : 0 ≤ (if b then l1 else l0) := by cases b <;> simp <;> linarith
        exact mul_nonneg (mul_nonneg hb (hq_nn j)) (hp k)
      · rw [if_neg h1]
  have hfilt : Finset.univ.filter (fun j : Fin (d + 1) => j ∈ T) = T := by ext j; simp [Finset.mem_filter]
  have hZ : ∑ o, W o = (1 - S) / 4 * Astar + Q2 / 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    dsimp only [W]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Bool.false_eq_true]
    have hsum_u : (∑ j : Fin (d + 1), if j ∈ T then u0 j else 0) +
        (∑ j : Fin (d + 1), if j ∈ T then u1 j else 0) +
        (∑ j : Fin (d + 1), if j ∈ T then w j else 0) = Alpha / 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hpt : ∀ j : Fin (d + 1),
          (if j ∈ T then u0 j else 0) + (if j ∈ T then u1 j else 0) + (if j ∈ T then w j else 0) =
          if j ∈ T then α j / 2 else 0 := by
        intro j; split_ifs with hj
        · exact hu_sum j hj
        · ring
      have hsum_half : ∑ j ∈ T, α j / 2 = Alpha / 2 := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← hAlpha_def]
      simp_rw [hpt]; rw [← Finset.sum_filter, hfilt, hsum_half]
    have hpair_both : (∑ x : Fin (d + 1) × Fin (d + 1),
          if x.1 ∈ T ∧ x.2 ∈ T ∧ x.1 ≠ x.2 then l1 * q x.1 * p x.2 else 0) +
        (∑ x : Fin (d + 1) × Fin (d + 1),
          if x.1 ∈ T ∧ x.2 ∈ T ∧ x.1 ≠ x.2 then l0 * q x.1 * p x.2 else 0) =
        (1 - S) * Q2 - ∑ j ∈ T, p j * q j := by
      rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
      have hcomb : ∀ j k : Fin (d + 1),
          (if j ∈ T ∧ k ∈ T ∧ j ≠ k then l1 * q j * p k else (0 : ℝ)) +
          (if j ∈ T ∧ k ∈ T ∧ j ≠ k then l0 * q j * p k else 0) =
          if j ∈ T then (if k ∈ T then (if j ≠ k then q j * p k else 0) else 0) else 0 := by
        intro j k; by_cases hj : j ∈ T
        · by_cases hk : k ∈ T
          · by_cases hne : j ≠ k
            · have hall : j ∈ T ∧ k ∈ T ∧ j ≠ k := ⟨hj, hk, hne⟩
              rw [if_pos hall, if_pos hall, if_pos hj, if_pos hk, if_pos hne]
              calc l1 * q j * p k + l0 * q j * p k = (l0 + l1) * (q j * p k) := by ring
                _ = q j * p k := by rw [hl_sum, one_mul]
            · simp [hj, hk, hne]
          · simp [hj, hk]
        · simp [hj]
      have hinner_f : ∀ j : Fin (d + 1),
          ∑ k : Fin (d + 1),
            ((if j ∈ T ∧ k ∈ T ∧ j ≠ k then l1 * q j * p k else (0 : ℝ)) +
             (if j ∈ T ∧ k ∈ T ∧ j ≠ k then l0 * q j * p k else 0)) =
          if j ∈ T then ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) else 0 := by
        intro j; rw [Finset.sum_congr rfl (fun k _ => hcomb j k)]
        by_cases hj : j ∈ T
        · simp only [hj, ↓reduceIte, ← Finset.sum_filter, hfilt]
        · simp [hj]
      rw [Finset.sum_congr rfl (fun j _ => hinner_f j), ← Finset.sum_filter, hfilt, hsum_pair_T]
    rw [hsum_u, hpair_both, hAlpha_half]
  have hZ_pos : 0 < ∑ o, W o := by rw [hZ]; nlinarith
  have havg : ∑ o, W o * normSq3 y (trip o).1 (trip o).2.1 (trip o).2.2 ≤
      (∑ o, W o) * (ρ * ∑ i, p i * normSq (y i)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    dsimp only [W, trip, normSq3, normSq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Bool.false_eq_true]
    have htot := Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) => hcoord c)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
    have hL1 : (∑ j : Fin (d + 1), (if j ∈ T then u0 j else 0) * ∑ c : Fin d, ((y i0 c + y i0 c + y j c) / 3) ^ 2) +
        (∑ j : Fin (d + 1), (if j ∈ T then u1 j else 0) * ∑ c : Fin d, ((y i1 c + y i1 c + y j c) / 3) ^ 2) +
        (∑ j : Fin (d + 1), (if j ∈ T then w j else 0) * ∑ c : Fin d, ((y i0 c + y i1 c + y j c) / 3) ^ 2) =
        ∑ c : Fin d, ∑ j ∈ T, (u0 j * ((y i0 c + y i0 c + y j c) / 3) ^ 2 +
          u1 j * ((y i1 c + y i1 c + y j c) / 3) ^ 2 + w j * ((y i0 c + y i1 c + y j c) / 3) ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have h1 : ∀ j : Fin (d + 1),
          (if j ∈ T then u0 j else 0) * (∑ c : Fin d, ((y i0 c + y i0 c + y j c) / 3) ^ 2) +
          (if j ∈ T then u1 j else 0) * (∑ c : Fin d, ((y i1 c + y i1 c + y j c) / 3) ^ 2) +
          (if j ∈ T then w j else 0) * (∑ c : Fin d, ((y i0 c + y i1 c + y j c) / 3) ^ 2) =
          if j ∈ T then ∑ c : Fin d, (u0 j * ((y i0 c + y i0 c + y j c) / 3) ^ 2 +
            u1 j * ((y i1 c + y i1 c + y j c) / 3) ^ 2 + w j * ((y i0 c + y i1 c + y j c) / 3) ^ 2) else 0 := by
        intro j; split_ifs with hj
        · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        · ring
      simp_rw [h1]; rw [← Finset.sum_filter, hfilt, Finset.sum_comm]
    have hL2 : (∑ x : Fin (d + 1) × Fin (d + 1),
          (if x.1 ∈ T ∧ x.2 ∈ T ∧ x.1 ≠ x.2 then l1 * q x.1 * p x.2 else 0) *
            ∑ c : Fin d, ((y i1 c + y x.1 c + y x.2 c) / 3) ^ 2) +
        (∑ x : Fin (d + 1) × Fin (d + 1),
          (if x.1 ∈ T ∧ x.2 ∈ T ∧ x.1 ≠ x.2 then l0 * q x.1 * p x.2 else 0) *
            ∑ c : Fin d, ((y i0 c + y x.1 c + y x.2 c) / 3) ^ 2) =
        ∑ c : Fin d, ∑ j ∈ T, ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) *
          (l0 * ((y i0 c + y j c + y k c) / 3) ^ 2 + l1 * ((y i1 c + y j c + y k c) / 3) ^ 2) := by
      rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
      have h1 : ∀ j k : Fin (d + 1),
          (if j ∈ T ∧ k ∈ T ∧ j ≠ k then l1 * q j * p k else (0 : ℝ)) *
            (∑ c : Fin d, ((y i1 c + y j c + y k c) / 3) ^ 2) +
          (if j ∈ T ∧ k ∈ T ∧ j ≠ k then l0 * q j * p k else 0) *
            (∑ c : Fin d, ((y i0 c + y j c + y k c) / 3) ^ 2) =
          if j ∈ T then (if k ∈ T then ∑ c : Fin d, (if j ≠ k then q j * p k else (0 : ℝ)) *
            (l0 * ((y i0 c + y j c + y k c) / 3) ^ 2 + l1 * ((y i1 c + y j c + y k c) / 3) ^ 2) else 0) else 0 := by
        intro j k; by_cases hj : j ∈ T
        · by_cases hk : k ∈ T
          · by_cases hne : j ≠ k
            · have hall : j ∈ T ∧ k ∈ T ∧ j ≠ k := ⟨hj, hk, hne⟩
              rw [if_pos hall, if_pos hall, if_pos hj, if_pos hk]
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun c _ => by rw [if_pos hne]; ring)
            · simp [hj, hk, hne]
          · simp [hj, hk]
        · simp [hj]
      simp_rw [h1]
      have h1' : ∀ j : Fin (d + 1),
          ∑ k : Fin (d + 1), (if j ∈ T then (if k ∈ T then ∑ c : Fin d, (if j ≠ k then q j * p k else (0 : ℝ)) *
            (l0 * ((y i0 c + y j c + y k c) / 3) ^ 2 + l1 * ((y i1 c + y j c + y k c) / 3) ^ 2) else 0) else 0) =
          if j ∈ T then ∑ k : Fin (d + 1), (if k ∈ T then ∑ c : Fin d, (if j ≠ k then q j * p k else (0 : ℝ)) *
            (l0 * ((y i0 c + y j c + y k c) / 3) ^ 2 + l1 * ((y i1 c + y j c + y k c) / 3) ^ 2) else 0) else 0 := by
        intro j; by_cases hj : j ∈ T <;> simp [hj]
      rw [Finset.sum_congr rfl (fun j _ => h1' j), ← Finset.sum_filter, hfilt]
      have h2 : ∀ j ∈ T, ∑ k : Fin (d + 1), (if k ∈ T then ∑ c : Fin d, (if j ≠ k then q j * p k else (0 : ℝ)) *
            (l0 * ((y i0 c + y j c + y k c) / 3) ^ 2 + l1 * ((y i1 c + y j c + y k c) / 3) ^ 2) else 0) =
          ∑ c : Fin d, ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) *
            (l0 * ((y i0 c + y j c + y k c) / 3) ^ 2 + l1 * ((y i1 c + y j c + y k c) / 3) ^ 2) := by
        intro j _; rw [← Finset.sum_filter, hfilt, Finset.sum_comm]
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    have hV_eq : ∑ c : Fin d, ∑ i : Fin (d + 1), p i * (y i c) ^ 2 =
        ∑ i : Fin (d + 1), p i * ∑ c : Fin d, (y i c) ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
    have hV_nn : 0 ≤ ∑ i : Fin (d + 1), p i * ∑ c : Fin d, (y i c) ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _)))
    have hcoeff' : (Astar / 4 + Q2 + 1 / 2) / 9 ≤ (∑ o, W o) * ρ := by rw [hZ]; exact hcoeff
    have hmul := mul_le_mul_of_nonneg_right hcoeff' hV_nn
    rw [hV_eq] at htot
    rw [hL1, hL2, htot, ← mul_assoc]
    exact hmul
  exact exists_fin3_of_weighted_triples y W trip hW_nn hZ_pos havg

/-- Lemma 5 (Exact Closed-Form Pin-(0,1) + Pair, all `d ≥ 5`):
if `p 0 + p 1 < 4/9`, `1/6 ≤ p 1`, and `p 2 < 1/6`, achieve `R_{d-1}(p 0 + p 1) ≤ ρ`. -/
lemma lemma5_pin01 {d : ℕ} (hd : 5 ≤ d)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hS_lt : p ⟨0, by omega⟩ + p ⟨1, by omega⟩ < 4 / 9)
    (hp1_ge : 1 / 6 ≤ p ⟨1, by omega⟩)
    (hp2_lt : p ⟨2, by omega⟩ < 1 / 6)
    {ρ : ℝ}
    (hρ : (((d - 1 : ℕ) : ℝ) * (1 - (p ⟨0, by omega⟩ + p ⟨1, by omega⟩)) *
            (9 - 18 * (p ⟨0, by omega⟩ + p ⟨1, by omega⟩)) +
          (5 - 9 * (p ⟨0, by omega⟩ + p ⟨1, by omega⟩)) *
            (((d - 1 : ℕ) : ℝ) - 6 + 6 * (p ⟨0, by omega⟩ + p ⟨1, by omega⟩))) /
          (9 * (1 - (p ⟨0, by omega⟩ + p ⟨1, by omega⟩)) *
            (((d - 1 : ℕ) : ℝ) - 6 + 6 * (p ⟨0, by omega⟩ + p ⟨1, by omega⟩) +
              5 * ((d - 1 : ℕ) : ℝ) * (1 - 2 * (p ⟨0, by omega⟩ + p ⟨1, by omega⟩)))) ≤ ρ) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ ρ * ∑ i, p i * normSq (y i) := by
  let i0 : Fin (d + 1) := ⟨0, by omega⟩
  let i1 : Fin (d + 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let p0 := p i0; let p1 := p i1
  let S := p0 + p1
  have hp01 : p1 ≤ p0 := hsort i0 i1 (Fin.mk_le_mk.mpr (by omega))
  have hp0_ge : 1 / 6 ≤ p0 := le_trans hp1_ge hp01
  have hS_lo : 1 / 3 ≤ S := by dsimp only [S]; linarith
  have hS_hi : S < 4 / 9 := hS_lt
  have hS_pos : 0 < S := by linarith
  have h1mS : 0 < 1 - S := by linarith
  have h4m9S : 0 < 4 - 9 * S := by linarith
  have h4m9S' : 4 - S * 9 ≠ 0 := by linarith
  have h1m2S : 0 < 1 - 2 * S := by linarith
  let l0 := p0 / S; let l1 := p1 / S
  have hl0_pos : 0 < l0 := div_pos (by linarith) hS_pos
  have hl1_pos : 0 < l1 := div_pos (by linarith) hS_pos
  have hl_sum : l0 + l1 = 1 := by
    have hS' : p0 + p1 ≠ 0 := ne_of_gt hS_pos
    dsimp only [l0, l1, S]; field_simp [hS']
  -- Tail finset `T = {j | j ≠ i0 ∧ j ≠ i1}` of cardinality `d - 1 ≥ 4`
  let T : Finset (Fin (d + 1)) := (Finset.univ.erase i0).erase i1
  have hmemT : ∀ j : Fin (d + 1), j ∈ T ↔ j ≠ i0 ∧ j ≠ i1 := by
    intro j; simp [T, Finset.mem_erase, and_comm]
  have hpj_lt : ∀ j ∈ T, p j < 1 / 6 := by
    intro j hj
    obtain ⟨hj0, hj1⟩ := (hmemT j).mp hj
    have hj_ge2 : (⟨2, by omega⟩ : Fin (d + 1)) ≤ j := by
      have hne0 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
      have hne1 : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
      exact Fin.mk_le_mk.mpr (by omega)
    exact lt_of_le_of_lt (hsort ⟨2, by omega⟩ j hj_ge2) hp2_lt
  have hcardT : T.card = d - 1 := by
    have h1 : i1 ∈ (Finset.univ.erase i0 : Finset (Fin (d + 1))) :=
      Finset.mem_erase.mpr ⟨Ne.symm h01, Finset.mem_univ _⟩
    dsimp only [T]
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hsum_T : ∑ j ∈ T, p j = 1 - S := by
    have h1 : i1 ∈ (Finset.univ.erase i0 : Finset (Fin (d + 1))) :=
      Finset.mem_erase.mpr ⟨Ne.symm h01, Finset.mem_univ _⟩
    have hsp1 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i0)
    have hsp2 := Finset.add_sum_erase (Finset.univ.erase i0) p h1
    dsimp only [T, S, p0, p1]; linarith
  -- Define `q j = p j / (1 - 6 p j)` on `T`, `Q2 = ∑_{j ∈ T} q j`
  let q : Fin (d + 1) → ℝ := fun j => if j ∈ T then p j / (1 - 6 * p j) else 0
  have hq_nn : ∀ j, 0 ≤ q j := by
    intro j; dsimp only [q]; split_ifs with hj
    · exact div_nonneg (hp j) (by linarith [hpj_lt j hj])
    · exact le_refl 0
  have hq_id : ∀ j ∈ T, (1 - 6 * p j) * q j = p j := by
    intro j hj; dsimp only [q]; rw [if_pos hj]
    exact mul_div_cancel₀ _ (by linarith [hpj_lt j hj])
  let Q2 : ℝ := ∑ j ∈ T, q j
  have hQ2_nn : 0 ≤ Q2 := Finset.sum_nonneg (fun j _ => hq_nn j)
  have hsum_pq : ∑ j ∈ T, p j * q j = (Q2 - (1 - S)) / 6 := by
    have hrew : ∑ j ∈ T, (1 - 6 * p j) * q j = 1 - S := by
      rw [Finset.sum_congr rfl (fun j hj => hq_id j hj), hsum_T]
    have hdist : ∑ j ∈ T, (1 - 6 * p j) * q j = Q2 - 6 * ∑ j ∈ T, p j * q j := by
      have : ∀ j ∈ T, (1 - 6 * p j) * q j = q j - 6 * (p j * q j) := fun j _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  let Astar : ℝ := 2 * (Q2 + 1) / (4 - 9 * S)
  let Atot : ℝ := (2 * (5 - 9 * S) * Q2 + 2) / (4 - 9 * S)
  let α : Fin (d + 1) → ℝ := fun j =>
    if j ∈ T then p j * ((Q2 + 1) / (4 - 9 * S) - (1 - 2 * S - 2 * p j) / (1 - 6 * p j)) else 0
  let Alpha : ℝ := ∑ j ∈ T, α j
  have hα_pos : ∀ j ∈ T, 0 ≤ α j := by
    intro j hj; dsimp only [α]; rw [if_pos hj]
    refine mul_nonneg (hp j) ?_
    have h1m6 : 0 < 1 - 6 * p j := by linarith [hpj_lt j hj]
    have hle13 : (1 - 2 * S - 2 * p j) / (1 - 6 * p j) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ h1m6 (by norm_num)]; linarith
    have hge1 : (1 : ℝ) ≤ (Q2 + 1) / (4 - 9 * S) := by
      rw [le_div_iff₀ h4m9S]; linarith
    linarith
  have hα_eq : ∀ j ∈ T, α j = (Astar * p j - 2 * (1 - 2 * S - 2 * p j) * q j) / 2 := by
    intro j hj; dsimp only [α, Astar, q]; rw [if_pos hj, if_pos hj]
    have h1m6 : 1 - 6 * p j ≠ 0 := by linarith [hpj_lt j hj]
    have h1m6' : 1 - p j * 6 ≠ 0 := by linarith [hpj_lt j hj]
    field_simp [h1m6, h1m6', ne_of_gt h4m9S, h4m9S']
  have hAlpha_eq : Alpha = (1 - S) * (Q2 + 1) / (4 - 9 * S) - (2 - 6 * S) / 3 * Q2 - (1 - S) / 3 := by
    dsimp only [Alpha]
    have hrew : ∀ j ∈ T, α j = ((Q2 + 1) / (4 - 9 * S) - 1 / 3) * p j - ((2 - 6 * S) / 3) * q j := by
      intro j hj; dsimp only [α, q]; rw [if_pos hj, if_pos hj]
      have h1m6 : 1 - 6 * p j ≠ 0 := by linarith [hpj_lt j hj]
      have h1m6' : 1 - p j * 6 ≠ 0 := by linarith [hpj_lt j hj]
      field_simp [h1m6, h1m6', ne_of_gt h4m9S, h4m9S']; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_T]
    dsimp only [Q2]; ring
  have hAlpha_pos : 0 < Alpha := by
    rw [hAlpha_eq]
    have hterm1 : (1 - S) / 3 < (1 - S) * (Q2 + 1) / (4 - 9 * S) := by
      rw [div_lt_div_iff₀ (by norm_num) h4m9S]; nlinarith
    have hterm2 : 0 ≤ -((2 - 6 * S) / 3 * Q2) := by nlinarith
    linarith
  -- Key Lemma 5 positivity identity: `Alpha - (S - p_a) * Atot = (p_a - 1/6) * Atot + S / 3 ≥ S / 3 > 0`
  have hAlpha_sub : ∀ pa : ℝ, 1 / 6 ≤ pa → 0 < Alpha - (S - pa) * Atot := by
    intro pa hpa
    have hAtot_pos : 0 < Atot := by dsimp only [Atot]; apply div_pos _ h4m9S; nlinarith
    have hid : Alpha - (S - pa) * Atot = (pa - 1 / 6) * Atot + S / 3 := by
      rw [hAlpha_eq]; dsimp only [Atot]
      field_simp [ne_of_gt h4m9S, h4m9S']; ring
    rw [hid]; nlinarith
  let w : Fin (d + 1) → ℝ := fun j => (p0 * p1 / S) * Atot * (α j / Alpha)
  let u0 : Fin (d + 1) → ℝ := fun j => (l0 * α j - w j) / 2
  let u1 : Fin (d + 1) → ℝ := fun j => (l1 * α j - w j) / 2
  have hα_nn : ∀ j, 0 ≤ α j := by
    intro j
    by_cases hj : j ∈ T
    · exact hα_pos j hj
    · simp [α, hj]
  have hw_nn : ∀ j, 0 ≤ w j := by
    intro j; dsimp only [w]
    have hαj := hα_nn j
    have hAtot_pos : 0 < Atot := by dsimp only [Atot]; apply div_pos _ h4m9S; nlinarith
    positivity
  have hu0_nn : ∀ j, 0 ≤ u0 j := by
    intro j; dsimp only [u0, w, l0]
    have hαj := hα_nn j
    have hrew : (p0 / S * α j - p0 * p1 / S * Atot * (α j / Alpha)) / 2 =
        (p0 * α j / (2 * S * Alpha)) * (Alpha - (S - p0) * Atot) := by
      have hSp0 : S - p0 = p1 := by dsimp only [S]; ring
      rw [hSp0]; field_simp [ne_of_gt hS_pos, ne_of_gt hAlpha_pos]
    rw [hrew]; exact mul_nonneg (by positivity) (le_of_lt (hAlpha_sub p0 hp0_ge))
  have hu1_nn : ∀ j, 0 ≤ u1 j := by
    intro j; dsimp only [u1, w, l1]
    have hαj := hα_nn j
    have hrew : (p1 / S * α j - p0 * p1 / S * Atot * (α j / Alpha)) / 2 =
        (p1 * α j / (2 * S * Alpha)) * (Alpha - (S - p1) * Atot) := by
      have hSp1 : S - p1 = p0 := by dsimp only [S]; ring
      rw [hSp1]; field_simp [ne_of_gt hS_pos, ne_of_gt hAlpha_pos]
    rw [hrew]; exact mul_nonneg (by positivity) (le_of_lt (hAlpha_sub p1 hp1_ge))
  -- Total weight & final assembly via opaque `lemma5_pin01_finalize`
  have hsum_pair_T : ∑ j ∈ T, ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) = (1 - S) * Q2 - ∑ j ∈ T, p j * q j := by
    have hinner : ∀ j ∈ T, ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) = q j * (1 - S) - p j * q j := by
      intro j hj
      have hsp := Finset.add_sum_erase T (fun k => if j ≠ k then q j * p k else (0 : ℝ)) hj
      have h0 : (if j ≠ j then q j * p j else (0 : ℝ)) = 0 := by simp
      have h1 : ∑ k ∈ T.erase j, (if j ≠ k then q j * p k else (0 : ℝ)) = q j * ∑ k ∈ T.erase j, p k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k hk => ?_)
        have hne : j ≠ k := Ne.symm (Finset.mem_erase.mp hk).1
        simp [hne]
      have hrem : ∑ k ∈ T.erase j, p k = 1 - S - p j := by
        have := Finset.add_sum_erase T p hj; linarith
      rw [h0, zero_add, h1, hrem] at hsp; linarith
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.sum_mul]
    dsimp only [Q2]; ring
  have hAlpha_half : Alpha / 2 + ((1 - S) * Q2 - ∑ j ∈ T, p j * q j) = (1 - S) / 4 * Astar + Q2 / 2 := by
    rw [hAlpha_eq, hsum_pq]; dsimp only [Astar]; field_simp [ne_of_gt h4m9S, h4m9S']; ring
  have hden_T : 0 < ((d - 1 : ℕ) : ℝ) - 6 * (1 - S) := by
    have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hcardT]; omega)
    have hlt := Finset.sum_lt_sum_of_nonempty hTne (fun j hj => hpj_lt j hj)
    rw [hsum_T, Finset.sum_const, hcardT, nsmul_eq_mul] at hlt
    linarith only [hlt]
  have hQ2_ge : ((d - 1 : ℕ) : ℝ) * (1 - S) / (((d - 1 : ℕ) : ℝ) - 6 * (1 - S)) ≤ Q2 := by
    have hden_pos : 0 < ((T.card : ℝ) - 6 * (1 - S)) := by rw [hcardT]; exact hden_T
    have hcs := sum_div_one_sub_six_ge T p (by rw [hcardT]; omega) (fun j _ => hp j) hpj_lt hsum_T hden_pos
    have hQ_rew : Q2 = ∑ j ∈ T, p j / (1 - 6 * p j) :=
      Finset.sum_congr rfl (fun j hj => by dsimp only [q]; rw [if_pos hj])
    rw [hQ_rew, ← hcardT]; exact hcs
  have hcoeff_le : (Astar / 4 + Q2 + 1 / 2) / 9 ≤ ((1 - S) / 4 * Astar + Q2 / 2) * ρ := by
    have hdm1 : (4 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ d - 1)
    have hρ' : (((d - 1 : ℕ) : ℝ) * (1 - S) * (9 - 18 * S) +
          (5 - 9 * S) * (((d - 1 : ℕ) : ℝ) - 6 + 6 * S)) /
        (9 * (1 - S) * (((d - 1 : ℕ) : ℝ) - 6 + 6 * S + 5 * ((d - 1 : ℕ) : ℝ) * (1 - 2 * S))) ≤ ρ := hρ
    exact lemma5_coeff_le (m_tail := ((d - 1 : ℕ) : ℝ)) (S := S) (Q2 := Q2)
      (Astar := Astar) (Z := (1 - S) / 4 * Astar + Q2 / 2) (ρ := ρ)
      hdm1 hS_lo hS_hi (by linarith only [hden_T]) rfl rfl hQ2_ge hρ'
  have hcoord : ∀ c : Fin d,
      (∑ j ∈ T, (u0 j * ((y i0 c + y i0 c + y j c) / 3) ^ 2 +
        u1 j * ((y i1 c + y i1 c + y j c) / 3) ^ 2 +
        w j * ((y i0 c + y i1 c + y j c) / 3) ^ 2)) +
      (∑ j ∈ T, ∑ k ∈ T, (if j ≠ k then q j * p k else (0 : ℝ)) *
        (l0 * ((y i0 c + y j c + y k c) / 3) ^ 2 + l1 * ((y i1 c + y j c + y k c) / 3) ^ 2)) =
      ((Astar / 4 + Q2 + 1 / 2) / 9) * ∑ i : Fin (d + 1), p i * (y i c) ^ 2 := fun c =>
    lemma5_pin01_coord hd p (fun i => y i c) (hcenter c) i0 i1 h01 T rfl hsum_T hS_pos h4m9S
      q α w u0 u1 Q2 Astar Atot Alpha rfl rfl rfl rfl hAlpha_pos hAlpha_eq hq_id hsum_pq hα_eq
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hsum_pair_T
  exact lemma5_pin01_finalize p y hp i0 i1 T S l0 l1 Q2 Astar Alpha ρ
    hl0_pos hl1_pos hl_sum h1mS (by dsimp only [Astar]; positivity) hQ2_nn
    q α w u0 u1 hq_nn hw_nn hu0_nn hu1_nn rfl
    (fun j _ => by
      dsimp only [u0, u1]
      have h1 : l0 * α j + l1 * α j = α j := by rw [← add_mul, hl_sum, one_mul]
      calc (l0 * α j - w j) / 2 + (l1 * α j - w j) / 2 + w j = (l0 * α j + l1 * α j) / 2 := by ring
        _ = α j / 2 := by rw [h1])
    hsum_pair_T hAlpha_half hcoeff_le hcoord

lemma l6_cert_d5_g1_B1 {p0 x : ℝ} (hlo : (1 / 6 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (15 : ℝ) * x + (6 - 14 * p0 - (15 : ℝ) * (1 - p0)) / 5 ≤ ((1 - 3 * x) * x) / (1 - 6 * x) := by
  have hden_d : 0 < (1 - 6 * x) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (435) * x ^ 2 + (6*p0 - 124) * x + (9 - p0) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (1 / 6 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 9 - p0 = ((53 / 6 : ℝ) * v + (157 / 18 : ℝ) * u) / (1 / 9 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (435) / 36 + (6*p0 - 124) / 6 + (9 - p0) = 5/12 := by ring
      rw [hrew]
      norm_num
    · intro _ _ _
      have hrew : 4 * (435) * (9 - p0) - (6*p0 - 124) ^ 2 = -36*p0 ^ 2 - 252*p0 + 284 := by ring
      rw [hrew]
      let u := p0 - (1 / 6 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -36*p0 ^ 2 - 252*p0 + 284 = (241 * v ^ 2 + (1358 / 3 : ℝ) * v * u + (1901 / 9 : ℝ) * u ^ 2) / (1 / 81 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hpos_den : (0 : ℝ) < 5 := by linarith only [hlo, hhi]
  have hid : (5) * (((1 - 3 * x) * x) - ((15 : ℝ) * x + (6 - 14 * p0 - (15 : ℝ) * (1 - p0)) / 5) * (1 - 6 * x)) =
      (435) * x ^ 2 + (6*p0 - 124) * x + (9 - p0) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d5_g1_B2 {p0 x : ℝ} (hlo : (1 / 6 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (15 : ℝ) * x + (6 - 14 * p0 - (15 : ℝ) * (1 - p0)) / 5 ≤ ((1 - 3 * x) * (3 * x)) / (1 - 2 * p0 - 2 * x) := by
  have hden_d : 0 < (1 - 2 * p0 - 2 * x) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (105) * x ^ 2 + (152*p0 - 78) * x + (2*p0 ^ 2 - 19*p0 + 9) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (1 / 6 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 2*p0 ^ 2 - 19*p0 + 9 = ((53 / 9 : ℝ) * v ^ 2 + (263 / 27 : ℝ) * v * u + (314 / 81 : ℝ) * u ^ 2) / (1 / 81 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (105) / 36 + (152*p0 - 78) / 6 + (2*p0 ^ 2 - 19*p0 + 9) = 2*p0 ^ 2 + 19*p0/3 - 13/12 := by ring
      rw [hrew]
      let u := p0 - (1 / 6 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 2*p0 ^ 2 + 19*p0/3 - 13/12 = ((1 / 36 : ℝ) * v ^ 2 + (5 / 6 : ℝ) * v * u + (269 / 324 : ℝ) * u ^ 2) / (1 / 81 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro _ _ hv0
      have hle : 0 ≤ -((105) / 3 + (152*p0 - 78)) := by
        have hrew : -((105) / 3 + (152*p0 - 78)) = 43 - 152*p0 := by ring
        rw [hrew]
        let u := p0 - (1 / 6 : ℝ); let v := (5 / 18 : ℝ) - p0
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
        have hbern : 43 - 152*p0 = ((53 / 3 : ℝ) * v + (7 / 9 : ℝ) * u) / (1 / 9 : ℝ) := by dsimp only [u, v]; ring
        rw [hbern]; positivity
      linarith only [hv0, hle]
  have hpos_den : (0 : ℝ) < 5 := by linarith only [hlo, hhi]
  have hid : (5) * (((1 - 3 * x) * (3 * x)) - ((15 : ℝ) * x + (6 - 14 * p0 - (15 : ℝ) * (1 - p0)) / 5) * (1 - 2 * p0 - 2 * x)) =
      (105) * x ^ 2 + (152*p0 - 78) * x + (2*p0 ^ 2 - 19*p0 + 9) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d5_g2_B1 {p0 x : ℝ} (hlo : (1 / 6 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (15 : ℝ) * x + (2 * (4 - 9 * p0) - 2 * p0 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1) - (15 : ℝ) * (1 - p0)) / 5 ≤ ((4 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1) * (1 - 3 * x) + (4 - 9 * p0) * (18 * (43 / 200 : ℝ) - 4)) * x) / (1 - 6 * x) := by
  have hden_d : 0 < (1 - 6 * x) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (11610*p0 + 39390) * x ^ 2 + (2322*p0 ^ 2 - 6207*p0 - 10090) * x + (-387*p0 ^ 2 + 487*p0 + 700) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (1 / 6 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -387*p0 ^ 2 + 487*p0 + 700 = ((9245 / 12 : ℝ) * v ^ 2 + (28451 / 18 : ℝ) * v * u + (9665 / 12 : ℝ) * u ^ 2) / (1 / 81 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (11610*p0 + 39390) / 36 + (2322*p0 ^ 2 - 6207*p0 - 10090) / 6 + (-387*p0 ^ 2 + 487*p0 + 700) = 225/2 - 225*p0 := by ring
      rw [hrew]
      let u := p0 - (1 / 6 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 225/2 - 225*p0 = (75 * v + 50 * u) / (1 / 9 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro _ _ _
      have hrew : 4 * (11610*p0 + 39390) * (-387*p0 ^ 2 + 487*p0 + 700) - (2322*p0 ^ 2 - 6207*p0 - 10090) ^ 2 = -5391684*p0 ^ 4 + 10853028*p0 ^ 3 - 30028329*p0 ^ 2 - 16017540*p0 + 8483900 := by ring
      rw [hrew]
      let u := p0 - (1 / 6 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -5391684*p0 ^ 4 + 10853028*p0 ^ 3 - 30028329*p0 ^ 2 - 16017540*p0 + 8483900 = (5026275 * v ^ 4 + 17302610 * v ^ 3 * u + (192918239 / 9 : ℝ) * v ^ 2 * u ^ 2 + (33233840 / 3 : ℝ) * v * u ^ 3 + 1918100 * u ^ 4) / (1 / 6561 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hpos_den : (0 : ℝ) < 500 := by linarith only [hlo, hhi]
  have hid : (500) * (((4 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1) * (1 - 3 * x) + (4 - 9 * p0) * (18 * (43 / 200 : ℝ) - 4)) * x) - ((15 : ℝ) * x + (2 * (4 - 9 * p0) - 2 * p0 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1) - (15 : ℝ) * (1 - p0)) / 5) * (1 - 6 * x)) =
      (11610*p0 + 39390) * x ^ 2 + (2322*p0 ^ 2 - 6207*p0 - 10090) * x + (-387*p0 ^ 2 + 487*p0 + 700) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d5_g2_B2 {p0 x : ℝ} (hlo : (1 / 6 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (15 : ℝ) * x + (2 * (4 - 9 * p0) - 2 * p0 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1) - (15 : ℝ) * (1 - p0)) / 5 ≤ ((4 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1) * (1 - 3 * x) + (4 - 9 * p0) * (18 * (43 / 200 : ℝ) - 4)) * (3 * x)) / (1 - 2 * p0 - 2 * x) := by
  have hden_d : 0 < (1 - 2 * p0 - 2 * x) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (34830*p0 - 1830) * x ^ 2 + (774*p0 ^ 2 + 4171*p0 - 4070) * x + (774*p0 ^ 3 - 1361*p0 ^ 2 - 913*p0 + 700) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (1 / 6 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 774*p0 ^ 3 - 1361*p0 ^ 2 - 913*p0 + 700 = ((9245 / 18 : ℝ) * v ^ 3 + (37696 / 27 : ℝ) * v ^ 2 * u + (200789 / 162 : ℝ) * v * u ^ 2 + (9665 / 27 : ℝ) * u ^ 3) / (1 / 729 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (34830*p0 - 1830) / 36 + (774*p0 ^ 2 + 4171*p0 - 4070) / 6 + (774*p0 ^ 3 - 1361*p0 ^ 2 - 913*p0 + 700) = 774*p0 ^ 3 - 1232*p0 ^ 2 + 2249*p0/3 - 175/6 := by ring
      rw [hrew]
      let u := p0 - (1 / 6 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 774*p0 ^ 3 - 1232*p0 ^ 2 + 2249*p0/3 - 175/6 = ((2345 / 36 : ℝ) * v ^ 3 + (961 / 4 : ℝ) * v ^ 2 * u + (88987 / 324 : ℝ) * v * u ^ 2 + (10865 / 108 : ℝ) * u ^ 3) / (1 / 729 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro _ _ hv0
      have hle : 0 ≤ -((34830*p0 - 1830) / 3 + (774*p0 ^ 2 + 4171*p0 - 4070)) := by
        have hrew : -((34830*p0 - 1830) / 3 + (774*p0 ^ 2 + 4171*p0 - 4070)) = -774*p0 ^ 2 - 15781*p0 + 4680 := by ring
        rw [hrew]
        let u := p0 - (1 / 6 : ℝ); let v := (5 / 18 : ℝ) - p0
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
        have hbern : -774*p0 ^ 2 - 15781*p0 + 4680 = ((6085 / 3 : ℝ) * v ^ 2 + (20471 / 9 : ℝ) * v * u + (710 / 3 : ℝ) * u ^ 2) / (1 / 81 : ℝ) := by dsimp only [u, v]; ring
        rw [hbern]; positivity
      linarith only [hv0, hle]
  have hpos_den : (0 : ℝ) < 500 := by linarith only [hlo, hhi]
  have hid : (500) * (((4 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1) * (1 - 3 * x) + (4 - 9 * p0) * (18 * (43 / 200 : ℝ) - 4)) * (3 * x)) - ((15 : ℝ) * x + (2 * (4 - 9 * p0) - 2 * p0 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1) - (15 : ℝ) * (1 - p0)) / 5) * (1 - 2 * p0 - 2 * x)) =
      (34830*p0 - 1830) * x ^ 2 + (774*p0 ^ 2 + 4171*p0 - 4070) * x + (774*p0 ^ 3 - 1361*p0 ^ 2 - 913*p0 + 700) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d6_g1_B1 {p0 x : ℝ} (hlo : (43 / 250 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (10 * p0 + 158 / 100) * x + ((4 - 9 * p0) / (2 * (1 - 2 * p0)) - p0 / 2 - (10 * p0 + 158 / 100) * (1 - p0)) / 6 ≤ ((1 - 3 * x) * x) / (1 - 6 * x) := by
  have hden_d : 0 < (1 - 6 * x) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (-36000*p0 ^ 2 + 14112*p0 + 1944) * x ^ 2 + (-6000*p0 ^ 3 + 14352*p0 ^ 2 - 5730*p0 - 48) * x + (1000*p0 ^ 3 - 1392*p0 ^ 2 + 513*p0 - 21) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (43 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 1000*p0 ^ 3 - 1392*p0 ^ 2 + 513*p0 - 21 = ((194647 / 6250 : ℝ) * v ^ 3 + (3325971 / 31250 : ℝ) * v ^ 2 * u + (740003 / 6750 : ℝ) * v * u ^ 2 + (51797 / 1458 : ℝ) * u ^ 3) / (1685159 / 1423828125 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (-36000*p0 ^ 2 + 14112*p0 + 1944) / 36 + (-6000*p0 ^ 3 + 14352*p0 ^ 2 - 5730*p0 - 48) / 6 + (1000*p0 ^ 3 - 1392*p0 ^ 2 + 513*p0 - 21) = 25 - 50*p0 := by ring
      rw [hrew]
      let u := p0 - (43 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 25 - 50*p0 = ((82 / 5 : ℝ) * v + (100 / 9 : ℝ) * u) / (119 / 1125 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro _ _ _
      have hrew : 4 * (-36000*p0 ^ 2 + 14112*p0 + 1944) * (1000*p0 ^ 3 - 1392*p0 ^ 2 + 513*p0 - 21) - (-6000*p0 ^ 3 + 14352*p0 ^ 2 - 5730*p0 - 48) ^ 2 = -36000000*p0 ^ 6 + 28224000*p0 ^ 5 - 17843904*p0 ^ 4 + 19226304*p0 ^ 3 - 10297476*p0 ^ 2 + 2253600*p0 - 165600 := by ring
      rw [hrew]
      let u := p0 - (43 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -36000000*p0 ^ 6 + 28224000*p0 ^ 5 - 17843904*p0 ^ 4 + 19226304*p0 ^ 3 - 10297476*p0 ^ 2 + 2253600*p0 - 165600 = ((28419177519 / 9765625 : ℝ) * v ^ 6 + (1603784668734 / 48828125 : ℝ) * v ^ 5 * u + (201494588545129 / 2197265625 : ℝ) * v ^ 4 * u ^ 2 + (17454318332356 / 158203125 : ℝ) * v ^ 3 * u ^ 3 + (733318355881 / 11390625 : ℝ) * v ^ 2 * u ^ 4 + (2902800454 / 164025 : ℝ) * v * u ^ 5 + (108015575 / 59049 : ℝ) * u ^ 6) / (2839760855281 / 2027286529541015625 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hpos_den : (0 : ℝ) < 300 - 600*p0 := by linarith only [hlo, hhi]
  have h1m2 : 1 - 2 * p0 ≠ 0 := by linarith only [hhi]
  have h1m2' : 1 - p0 * 2 ≠ 0 := by linarith only [hhi]
  have hid : (300 - 600*p0) * (((1 - 3 * x) * x) - ((10 * p0 + 158 / 100) * x + ((4 - 9 * p0) / (2 * (1 - 2 * p0)) - p0 / 2 - (10 * p0 + 158 / 100) * (1 - p0)) / 6) * (1 - 6 * x)) =
      (-36000*p0 ^ 2 + 14112*p0 + 1944) * x ^ 2 + (-6000*p0 ^ 3 + 14352*p0 ^ 2 - 5730*p0 - 48) * x + (1000*p0 ^ 3 - 1392*p0 ^ 2 + 513*p0 - 21) := by
    field_simp [h1m2, h1m2']; ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d6_g1_B2 {p0 x : ℝ} (hlo : (43 / 250 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (10 * p0 + 158 / 100) * x + ((4 - 9 * p0) / (2 * (1 - 2 * p0)) - p0 / 2 - (10 * p0 + 158 / 100) * (1 - p0)) / 6 ≤ ((1 - 3 * x) * x) / ((1 - 2 * p0) * (1 - 2 * p0 - 2 * x)) := by
  have hden_d : 0 < ((1 - 2 * p0) * (1 - 2 * p0 - 2 * x)) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (-12000*p0 ^ 2 + 4104*p0 + 48) * x ^ 2 + (-14000*p0 ^ 3 + 12888*p0 ^ 2 - 2130*p0 - 132) * x + (-2000*p0 ^ 4 + 3784*p0 ^ 3 - 2418*p0 ^ 2 + 555*p0 - 21) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (43 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -2000*p0 ^ 4 + 3784*p0 ^ 3 - 2418*p0 ^ 2 + 555*p0 - 21 = ((7980527 / 390625 : ℝ) * v ^ 4 + (1470592049 / 17578125 : ℝ) * v ^ 3 * u + (50295949 / 421875 : ℝ) * v ^ 2 * u ^ 2 + (1312739 / 18225 : ℝ) * v * u ^ 3 + (103594 / 6561 : ℝ) * u ^ 4) / (200533921 / 1601806640625 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (-12000*p0 ^ 2 + 4104*p0 + 48) / 36 + (-14000*p0 ^ 3 + 12888*p0 ^ 2 - 2130*p0 - 132) / 6 + (-2000*p0 ^ 4 + 3784*p0 ^ 3 - 2418*p0 ^ 2 + 555*p0 - 21) = -2000*p0 ^ 4 + 4352*p0 ^ 3/3 - 1810*p0 ^ 2/3 + 314*p0 - 125/3 := by ring
      rw [hrew]
      let u := p0 - (43 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -2000*p0 ^ 4 + 4352*p0 ^ 3/3 - 1810*p0 ^ 2/3 + 314*p0 - 125/3 = ((289537 / 2343750 : ℝ) * v ^ 4 + (1110977522 / 52734375 : ℝ) * v ^ 3 * u + (9129761 / 151875 : ℝ) * v ^ 2 * u ^ 2 + (15748462 / 273375 : ℝ) * v * u ^ 3 + (238655 / 13122 : ℝ) * u ^ 4) / (200533921 / 1601806640625 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro _ _ hv0
      by_cases hsp : p0 ≤ (22 / 100 : ℝ)
      · have hle : 0 ≤ -((-12000*p0 ^ 2 + 4104*p0 + 48) / 3 + (-14000*p0 ^ 3 + 12888*p0 ^ 2 - 2130*p0 - 132)) := by
          have hrew : -((-12000*p0 ^ 2 + 4104*p0 + 48) / 3 + (-14000*p0 ^ 3 + 12888*p0 ^ 2 - 2130*p0 - 132)) = 14000*p0 ^ 3 - 8888*p0 ^ 2 + 762*p0 + 116 := by ring
          rw [hrew]
          let u := p0 - (43 / 250 : ℝ); let v := (11 / 50 : ℝ) - p0
          have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
          have hv : 0 ≤ v := by dsimp only [v]; linarith only [hsp]
          have hbern : 14000*p0 ^ 3 - 8888*p0 ^ 2 + 762*p0 + 116 = ((172999 / 3125 : ℝ) * v ^ 3 + (1805277 / 15625 : ℝ) * v ^ 2 * u + (191133 / 3125 : ℝ) * v * u ^ 2 + (1583 / 625 : ℝ) * u ^ 3) / (216 / 1953125 : ℝ) := by dsimp only [u, v]; ring
          rw [hbern]; positivity
        linarith only [hv0, hle]
      · have hlo2 : (22 / 100 : ℝ) ≤ p0 := by linarith only [hsp]
        have hrew : 4 * (-12000*p0 ^ 2 + 4104*p0 + 48) * (-2000*p0 ^ 4 + 3784*p0 ^ 3 - 2418*p0 ^ 2 + 555*p0 - 21) - (-14000*p0 ^ 3 + 12888*p0 ^ 2 - 2130*p0 - 132) ^ 2 = -100000000*p0 ^ 6 + 146400000*p0 ^ 5 - 47942400*p0 ^ 4 - 14400480*p0 ^ 3 + 8520156*p0 ^ 2 - 800496*p0 - 21456 := by ring
        rw [hrew]
        let u := p0 - (11 / 50 : ℝ); let v := (5 / 18 : ℝ) - p0
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo2]
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
        have hbern : -100000000*p0 ^ 6 + 146400000*p0 ^ 5 - 47942400*p0 ^ 4 - 14400480*p0 ^ 3 + 8520156*p0 ^ 2 - 800496*p0 - 21456 = ((207458639 / 15625 : ℝ) * v ^ 6 + (4332786994 / 46875 : ℝ) * v ^ 5 * u + (35655515041 / 140625 : ℝ) * v ^ 4 * u ^ 2 + (806604099332 / 2278125 : ℝ) * v ^ 3 * u ^ 3 + (364288084003 / 1366875 : ℝ) * v ^ 2 * u ^ 4 + (16819012102 / 164025 : ℝ) * v * u ^ 5 + (8340423119 / 531441 : ℝ) * u ^ 6) / (4826809 / 129746337890625 : ℝ) := by dsimp only [u, v]; ring
        rw [hbern]; positivity
  have hpos_den : (0 : ℝ) < 300 := by linarith only [hlo, hhi]
  have h1m2 : 1 - 2 * p0 ≠ 0 := by linarith only [hhi]
  have h1m2' : 1 - p0 * 2 ≠ 0 := by linarith only [hhi]
  have hid : (300) * (((1 - 3 * x) * x) - ((10 * p0 + 158 / 100) * x + ((4 - 9 * p0) / (2 * (1 - 2 * p0)) - p0 / 2 - (10 * p0 + 158 / 100) * (1 - p0)) / 6) * ((1 - 2 * p0) * (1 - 2 * p0 - 2 * x))) =
      (-12000*p0 ^ 2 + 4104*p0 + 48) * x ^ 2 + (-14000*p0 ^ 3 + 12888*p0 ^ 2 - 2130*p0 - 132) * x + (-2000*p0 ^ 4 + 3784*p0 ^ 3 - 2418*p0 ^ 2 + 555*p0 - 21) := by
    field_simp [h1m2, h1m2']; ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d7_g1_B1 {p0 x : ℝ} (hlo : (81 / 500 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (5 * p0 + 69 / 100) * x + ((4 - 9 * p0) / 4 * (10 * p0 + 3 / 10) - p0 / 2 - (5 * p0 + 69 / 100) * (1 - p0)) / 7 ≤ ((1 - 3 * x) * x) / (1 - 6 * x) := by
  have hden_d : 0 < (1 - 6 * x) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (42000*p0 + 1596) * x ^ 2 + (-21000*p0 ^ 2 - 1582*p0 - 34) * x + (3500*p0 ^ 2 - 903*p0 + 78) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (81 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 3500*p0 ^ 2 - 903*p0 + 78 = ((2946 / 125 : ℝ) * v ^ 2 + (110821 / 1500 : ℝ) * v * u + (15751 / 162 : ℝ) * u ^ 2) / (271441 / 20250000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (42000*p0 + 1596) / 36 + (-21000*p0 ^ 2 - 1582*p0 - 34) / 6 + (3500*p0 ^ 2 - 903*p0 + 78) = 350/3 := by ring
      rw [hrew]
      norm_num
    · intro _ _ _
      have hrew : 4 * (42000*p0 + 1596) * (3500*p0 ^ 2 - 903*p0 + 78) - (-21000*p0 ^ 2 - 1582*p0 - 34) ^ 2 = -441000000*p0 ^ 4 + 521556000*p0 ^ 3 - 133290724*p0 ^ 2 + 7231672*p0 + 496796 := by ring
      rw [hrew]
      let u := p0 - (81 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -441000000*p0 ^ 4 + 521556000*p0 ^ 3 - 133290724*p0 ^ 2 + 7231672*p0 + 496796 = ((1311209024 / 15625 : ℝ) * v ^ 4 + (8273900536 / 140625 : ℝ) * v ^ 3 * u + (1788082483679 / 5062500 : ℝ) * v ^ 2 * u ^ 2 + (37406569759 / 30375 : ℝ) * v * u ^ 3 + (564224639 / 729 : ℝ) * u ^ 4) / (73680216481 / 410062500000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hpos_den : (0 : ℝ) < 1400 := by linarith only [hlo, hhi]
  have hid : (1400) * (((1 - 3 * x) * x) - ((5 * p0 + 69 / 100) * x + ((4 - 9 * p0) / 4 * (10 * p0 + 3 / 10) - p0 / 2 - (5 * p0 + 69 / 100) * (1 - p0)) / 7) * (1 - 6 * x)) =
      (42000*p0 + 1596) * x ^ 2 + (-21000*p0 ^ 2 - 1582*p0 - 34) * x + (3500*p0 ^ 2 - 903*p0 + 78) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d7_g1_B2 {p0 x : ℝ} (hlo : (81 / 500 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (5 * p0 + 69 / 100) * x + ((4 - 9 * p0) / 4 * (10 * p0 + 3 / 10) - p0 / 2 - (5 * p0 + 69 / 100) * (1 - p0)) / 7 ≤ ((1 - 3 * x) * (10 * p0 + 3 / 10) * x) / (2 * (1 - 2 * p0 - 2 * x)) := by
  have hden_d : 0 < (2 * (1 - 2 * p0 - 2 * x)) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (1302 - 7000*p0) * x ^ 2 + (7000*p0 ^ 2 + 3738*p0 - 912) * x + (-7000*p0 ^ 3 + 5306*p0 ^ 2 - 1059*p0 + 78) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (81 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -7000*p0 ^ 3 + 5306*p0 ^ 2 - 1059*p0 + 78 = ((248937 / 15625 : ℝ) * v ^ 3 + (22656749 / 375000 : ℝ) * v ^ 2 * u + (3991771 / 40500 : ℝ) * v * u ^ 2 + (31502 / 729 : ℝ) * u ^ 3) / (141420761 / 91125000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (1302 - 7000*p0) / 36 + (7000*p0 ^ 2 + 3738*p0 - 912) / 6 + (-7000*p0 ^ 3 + 5306*p0 ^ 2 - 1059*p0 + 78) = -7000*p0 ^ 3 + 19418*p0 ^ 2/3 - 5674*p0/9 - 227/6 := by ring
      rw [hrew]
      let u := p0 - (81 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -7000*p0 ^ 3 + 19418*p0 ^ 2/3 - 5674*p0/9 - 227/6 = ((6686 / 46875 : ℝ) * v ^ 3 + (1077615973 / 10125000 : ℝ) * v ^ 2 * u + (15405911 / 60750 : ℝ) * v * u ^ 2 + (99467 / 729 : ℝ) * u ^ 3) / (141420761 / 91125000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro hc2 hc1 hv0
      by_cases hsp1 : p0 ≤ (179 / 1000 : ℝ)
      · have hle : 0 ≤ -((1302 - 7000*p0) / 3 + (7000*p0 ^ 2 + 3738*p0 - 912)) := by
          have hrew : -((1302 - 7000*p0) / 3 + (7000*p0 ^ 2 + 3738*p0 - 912)) = -7000*p0 ^ 2 - 4214*p0/3 + 478 := by ring
          rw [hrew]
          let u := p0 - (81 / 500 : ℝ); let v := (179 / 1000 : ℝ) - p0
          have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
          have hv : 0 ≤ v := by dsimp only [v]; linarith only [hsp1]
          have hbern : -7000*p0 ^ 2 - 4214*p0/3 + 478 = ((8342 / 125 : ℝ) * v ^ 2 + (21311 / 300 : ℝ) * v * u + (6833 / 3000 : ℝ) * u ^ 2) / (289 / 1000000 : ℝ) := by dsimp only [u, v]; ring
          rw [hbern]; positivity
        linarith only [hv0, hle]
      · by_cases hsp2 : (183 / 1000 : ℝ) ≤ p0
        · by_cases hsp3 : (186 / 1000 : ℝ) ≤ p0
          · linarith only [hc2, hsp3]
          · have hhi3 : p0 ≤ (186 / 1000 : ℝ) := by linarith only [hsp3]
            have hle1 : 0 ≤ (7000*p0 ^ 2 + 3738*p0 - 912) := by
              let u := p0 - (183 / 1000 : ℝ); let v := (93 / 500 : ℝ) - p0
              have hu : 0 ≤ u := by dsimp only [u]; linarith only [hsp2]
              have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi3]
              have hbern : 7000*p0 ^ 2 + 3738*p0 - 912 = ((6477 / 1000 : ℝ) * v ^ 2 + (15927 / 500 : ℝ) * v * u + (636 / 25 : ℝ) * u ^ 2) / (9 / 1000000 : ℝ) := by dsimp only [u, v]; ring
              rw [hbern]; positivity
            linarith only [hc1, hle1]
        · have hlo2 : (179 / 1000 : ℝ) ≤ p0 := by linarith only [hsp1]
          have hhi2 : p0 ≤ (183 / 1000 : ℝ) := by linarith only [hsp2]
          have hrew : 4 * (1302 - 7000*p0) * (-7000*p0 ^ 3 + 5306*p0 ^ 2 - 1059*p0 + 78) - (7000*p0 ^ 2 + 3738*p0 - 912) ^ 2 = 147000000*p0 ^ 4 - 237356000*p0 ^ 3 + 56081004*p0 ^ 2 - 881160*p0 - 425520 := by ring
          rw [hrew]
          let u := p0 - (179 / 1000 : ℝ); let v := (183 / 1000 : ℝ) - p0
          have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo2]
          have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi2]
          have hbern : 147000000*p0 ^ 4 - 237356000*p0 ^ 3 + 56081004*p0 ^ 2 - 881160*p0 - 425520 = ((3240660587 / 1000000 : ℝ) * v ^ 4 + (2993508563 / 250000 : ℝ) * v ^ 3 * u + (7894117569 / 500000 : ℝ) * v ^ 2 * u ^ 2 + (2152138803 / 250000 : ℝ) * v * u ^ 3 + (1553731371 / 1000000 : ℝ) * u ^ 4) / (1 / 3906250000 : ℝ) := by dsimp only [u, v]; ring
          rw [hbern]; positivity
  have hpos_den : (0 : ℝ) < 700 := by linarith only [hlo, hhi]
  have hid : (700) * (((1 - 3 * x) * (10 * p0 + 3 / 10) * x) - ((5 * p0 + 69 / 100) * x + ((4 - 9 * p0) / 4 * (10 * p0 + 3 / 10) - p0 / 2 - (5 * p0 + 69 / 100) * (1 - p0)) / 7) * (2 * (1 - 2 * p0 - 2 * x))) =
      (1302 - 7000*p0) * x ^ 2 + (7000*p0 ^ 2 + 3738*p0 - 912) * x + (-7000*p0 ^ 3 + 5306*p0 ^ 2 - 1059*p0 + 78) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d7_g2_B1 {p0 x : ℝ} (hlo : (81 / 500 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (3 : ℝ) * x + ((2 - (9 * (5 / 21 : ℝ) * (1 - p0) - 1) * (10 * p0 + 3 / 10)) / (18 * (5 / 21 : ℝ) - 4) - (3 : ℝ) * (1 - p0)) / 7 ≤ (x) / (1 - 6 * x) := by
  have hden_d : 0 < (1 - 6 * x) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (2520) * x ^ 2 + (9000*p0 ^ 2 - 4170*p0 + 56) * x + (-1500*p0 ^ 2 + 695*p0 - 56) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (81 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -1500*p0 ^ 2 + 695*p0 - 56 = ((2153 / 125 : ℝ) * v ^ 2 + (52781 / 900 : ℝ) * v * u + (1151 / 54 : ℝ) * u ^ 2) / (271441 / 20250000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (2520) / 36 + (9000*p0 ^ 2 - 4170*p0 + 56) / 6 + (-1500*p0 ^ 2 + 695*p0 - 56) = 70/3 := by ring
      rw [hrew]
      norm_num
    · intro _ _ _
      have hrew : 4 * (2520) * (-1500*p0 ^ 2 + 695*p0 - 56) - (9000*p0 ^ 2 - 4170*p0 + 56) ^ 2 = -81000000*p0 ^ 4 + 75060000*p0 ^ 3 - 33516900*p0 ^ 2 + 7472640*p0 - 567616 := by ring
      rw [hrew]
      let u := p0 - (81 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -81000000*p0 ^ 4 + 75060000*p0 ^ 3 - 33516900*p0 ^ 2 + 7472640*p0 - 567616 = ((416645276 / 15625 : ℝ) * v ^ 4 + (2243069042 / 9375 : ℝ) * v ^ 3 * u + (9596906119 / 22500 : ℝ) * v ^ 2 * u ^ 2 + (186953309 / 675 : ℝ) * v * u ^ 3 + (3926879 / 81 : ℝ) * u ^ 4) / (73680216481 / 410062500000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hpos_den : (0 : ℝ) < 140 := by linarith only [hlo, hhi]
  have hid : (140) * ((x) - ((3 : ℝ) * x + ((2 - (9 * (5 / 21 : ℝ) * (1 - p0) - 1) * (10 * p0 + 3 / 10)) / (18 * (5 / 21 : ℝ) - 4) - (3 : ℝ) * (1 - p0)) / 7) * (1 - 6 * x)) =
      (2520) * x ^ 2 + (9000*p0 ^ 2 - 4170*p0 + 56) * x + (-1500*p0 ^ 2 + 695*p0 - 56) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d7_g2_B2 {p0 x : ℝ} (hlo : (81 / 500 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (3 : ℝ) * x + ((2 - (9 * (5 / 21 : ℝ) * (1 - p0) - 1) * (10 * p0 + 3 / 10)) / (18 * (5 / 21 : ℝ) - 4) - (3 : ℝ) * (1 - p0)) / 7 ≤ ((10 * p0 + 3 / 10) * x) / (2 * (1 - 2 * p0 - 2 * x)) := by
  have hden_d : 0 < (2 * (1 - 2 * p0 - 2 * x)) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (840) * x ^ 2 + (3000*p0 ^ 2 + 150*p0 - 287) * x + (3000*p0 ^ 3 - 2890*p0 ^ 2 + 807*p0 - 56) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (81 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 3000*p0 ^ 3 - 2890*p0 ^ 2 + 807*p0 - 56 = ((363857 / 31250 : ℝ) * v ^ 3 + (3547463 / 75000 : ℝ) * v ^ 2 * u + (1639177 / 40500 : ℝ) * v * u ^ 2 + (2302 / 243 : ℝ) * u ^ 3) / (141420761 / 91125000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (840) / 36 + (3000*p0 ^ 2 + 150*p0 - 287) / 6 + (3000*p0 ^ 3 - 2890*p0 ^ 2 + 807*p0 - 56) = 3000*p0 ^ 3 - 2390*p0 ^ 2 + 832*p0 - 161/2 := by ring
      rw [hrew]
      let u := p0 - (81 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 3000*p0 ^ 3 - 2390*p0 ^ 2 + 832*p0 - 161/2 = ((134857 / 31250 : ℝ) * v ^ 3 + (10567339 / 225000 : ℝ) * v ^ 2 * u + (693488 / 10125 : ℝ) * v * u ^ 2 + (7411 / 243 : ℝ) * u ^ 3) / (141420761 / 91125000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro _ _ _
      have hrew : 4 * (840) * (3000*p0 ^ 3 - 2890*p0 ^ 2 + 807*p0 - 56) - (3000*p0 ^ 2 + 150*p0 - 287) ^ 2 = -9000000*p0 ^ 4 + 9180000*p0 ^ 3 - 8010900*p0 ^ 2 + 2797620*p0 - 270529 := by ring
      rw [hrew]
      let u := p0 - (81 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -9000000*p0 ^ 4 + 9180000*p0 ^ 3 - 8010900*p0 ^ 2 + 2797620*p0 - 270529 = ((82463744 / 15625 : ℝ) * v ^ 4 + (1035630136 / 9375 : ℝ) * v ^ 3 * u + (582902151 / 2500 : ℝ) * v ^ 2 * u ^ 2 + (108828022 / 675 : ℝ) * v * u ^ 3 + (23064284 / 729 : ℝ) * u ^ 4) / (73680216481 / 410062500000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hpos_den : (0 : ℝ) < 70 := by linarith only [hlo, hhi]
  have hid : (70) * (((10 * p0 + 3 / 10) * x) - ((3 : ℝ) * x + ((2 - (9 * (5 / 21 : ℝ) * (1 - p0) - 1) * (10 * p0 + 3 / 10)) / (18 * (5 / 21 : ℝ) - 4) - (3 : ℝ) * (1 - p0)) / 7) * (2 * (1 - 2 * p0 - 2 * x))) =
      (840) * x ^ 2 + (3000*p0 ^ 2 + 150*p0 - 287) * x + (3000*p0 ^ 3 - 2890*p0 ^ 2 + 807*p0 - 56) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d8_g1_B1 {p0 x : ℝ} (hlo : (79 / 500 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (3 * p0 + 61 / 100) * x + ((4 - 9 * p0) / 4 * (8 * p0 + 1 / 4) - p0 / 2 - (3 * p0 + 61 / 100) * (1 - p0)) / 8 ≤ ((1 - 3 * x) * x) / (1 - 6 * x) := by
  have hden_d : 0 < (1 - 6 * x) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (57600*p0 + 2112) * x ^ 2 + (-36000*p0 ^ 2 + 1314*p0 + 384) * x + (6000*p0 ^ 2 - 1819*p0 + 144) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (79 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 6000*p0 ^ 2 - 1819*p0 + 144 = ((3191 / 500 : ℝ) * v ^ 2 + (98941 / 4500 : ℝ) * v * u + (5491 / 54 : ℝ) * u ^ 2) / (290521 / 20250000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (57600*p0 + 2112) / 36 + (-36000*p0 ^ 2 + 1314*p0 + 384) / 6 + (6000*p0 ^ 2 - 1819*p0 + 144) = 800/3 := by ring
      rw [hrew]
      norm_num
    · intro _ _ _
      have hrew : 4 * (57600*p0 + 2112) * (6000*p0 ^ 2 - 1819*p0 + 144) - (-36000*p0 ^ 2 + 1314*p0 + 384) ^ 2 = -1296000000*p0 ^ 4 + 1477008000*p0 ^ 3 - 342488196*p0 ^ 2 + 16801536*p0 + 1069056 := by ring
      rw [hrew]
      let u := p0 - (79 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -1296000000*p0 ^ 4 + 1477008000*p0 ^ 3 - 342488196*p0 ^ 2 + 16801536*p0 + 1069056 = ((11995928871 / 62500 : ℝ) * v ^ 4 + (57872141807 / 93750 : ℝ) * v ^ 3 * u + (571105246073 / 187500 : ℝ) * v ^ 2 * u ^ 2 + (20716523257 / 3375 : ℝ) * v * u ^ 3 + (263326871 / 81 : ℝ) * u ^ 4) / (84402451441 / 410062500000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hpos_den : (0 : ℝ) < 3200 := by linarith only [hlo, hhi]
  have hid : (3200) * (((1 - 3 * x) * x) - ((3 * p0 + 61 / 100) * x + ((4 - 9 * p0) / 4 * (8 * p0 + 1 / 4) - p0 / 2 - (3 * p0 + 61 / 100) * (1 - p0)) / 8) * (1 - 6 * x)) =
      (57600*p0 + 2112) * x ^ 2 + (-36000*p0 ^ 2 + 1314*p0 + 384) * x + (6000*p0 ^ 2 - 1819*p0 + 144) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d8_g1_B2 {p0 x : ℝ} (hlo : (79 / 500 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (3 * p0 + 61 / 100) * x + ((4 - 9 * p0) / 4 * (8 * p0 + 1 / 4) - p0 / 2 - (3 * p0 + 61 / 100) * (1 - p0)) / 8 ≤ ((1 - 3 * x) * (8 * p0 + 1 / 4) * x) / (2 * (1 - 2 * p0 - 2 * x)) := by
  have hden_d : 0 < (2 * (1 - 2 * p0 - 2 * x)) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (2704 - 19200*p0) * x ^ 2 + (7200*p0 ^ 2 + 10742*p0 - 1840) * x + (-12000*p0 ^ 3 + 9638*p0 ^ 2 - 2107*p0 + 144) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (79 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -12000*p0 ^ 3 + 9638*p0 ^ 2 - 2107*p0 + 144 = ((545661 / 125000 : ℝ) * v ^ 3 + (20109911 / 1125000 : ℝ) * v ^ 2 * u + (3212647 / 40500 : ℝ) * v * u ^ 2 + (10982 / 243 : ℝ) * u ^ 3) / (156590819 / 91125000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (2704 - 19200*p0) / 36 + (7200*p0 ^ 2 + 10742*p0 - 1840) / 6 + (-12000*p0 ^ 3 + 9638*p0 ^ 2 - 2107*p0 + 144) = -12000*p0 ^ 3 + 10838*p0 ^ 2 - 850*p0 - 788/9 := by ring
      rw [hrew]
      let u := p0 - (79 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -12000*p0 ^ 3 + 10838*p0 ^ 2 - 850*p0 - 788/9 = ((1544099 / 1125000 : ℝ) * v ^ 3 + (230487311 / 1125000 : ℝ) * v ^ 2 * u + (1942069 / 4050 : ℝ) * v * u ^ 2 + (124123 / 486 : ℝ) * u ^ 3) / (156590819 / 91125000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro hc2 _ _
      have hle : 0 ≤ -(2704 - 19200*p0) := by
        have hrew : -(2704 - 19200*p0) = 19200*p0 - 2704 := by ring
        rw [hrew]
        let u := p0 - (79 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
        have hbern : 19200*p0 - 2704 = ((1648 / 5 : ℝ) * v + (7888 / 3 : ℝ) * u) / (539 / 4500 : ℝ) := by dsimp only [u, v]; ring
        rw [hbern]; positivity
      linarith only [hc2, hle]
  have hpos_den : (0 : ℝ) < 1600 := by linarith only [hlo, hhi]
  have hid : (1600) * (((1 - 3 * x) * (8 * p0 + 1 / 4) * x) - ((3 * p0 + 61 / 100) * x + ((4 - 9 * p0) / 4 * (8 * p0 + 1 / 4) - p0 / 2 - (3 * p0 + 61 / 100) * (1 - p0)) / 8) * (2 * (1 - 2 * p0 - 2 * x))) =
      (2704 - 19200*p0) * x ^ 2 + (7200*p0 ^ 2 + 10742*p0 - 1840) * x + (-12000*p0 ^ 3 + 9638*p0 ^ 2 - 2107*p0 + 144) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d8_g2_B1 {p0 x : ℝ} (hlo : (79 / 500 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (2 : ℝ) * x + ((2 - (9 * (1 / 4 : ℝ) * (1 - p0) - 1) * (8 * p0 + 1 / 4)) / (18 * (1 / 4 : ℝ) - 4) - (2 : ℝ) * (1 - p0)) / 8 ≤ (x) / (1 - 6 * x) := by
  have hden_d : 0 < (1 - 6 * x) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (768) * x ^ 2 + (1728*p0 ^ 2 - 810*p0 + 2) * x + (-288*p0 ^ 2 + 135*p0 - 11) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (79 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -288*p0 ^ 2 + 135*p0 - 11 = ((196273 / 62500 : ℝ) * v ^ 2 + (231 / 20 : ℝ) * v * u + (77 / 18 : ℝ) * u ^ 2) / (290521 / 20250000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (768) / 36 + (1728*p0 ^ 2 - 810*p0 + 2) / 6 + (-288*p0 ^ 2 + 135*p0 - 11) = 32/3 := by ring
      rw [hrew]
      norm_num
    · intro _ _ _
      have hrew : 4 * (768) * (-288*p0 ^ 2 + 135*p0 - 11) - (1728*p0 ^ 2 - 810*p0 + 2) ^ 2 = -2985984*p0 ^ 4 + 2799360*p0 ^ 3 - 1547748*p0 ^ 2 + 417960*p0 - 33796 := by ring
      rw [hrew]
      let u := p0 - (79 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -2985984*p0 ^ 4 + 2799360*p0 ^ 3 - 1547748*p0 ^ 2 + 417960*p0 - 33796 = ((2719120185239 / 976562500 : ℝ) * v ^ 4 + (3451013393 / 156250 : ℝ) * v ^ 3 * u + (2498005283 / 62500 : ℝ) * v ^ 2 * u ^ 2 + (131909 / 5 : ℝ) * v * u ^ 3 + (45911 / 9 : ℝ) * u ^ 4) / (84402451441 / 410062500000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hpos_den : (0 : ℝ) < 64 := by linarith only [hlo, hhi]
  have hid : (64) * ((x) - ((2 : ℝ) * x + ((2 - (9 * (1 / 4 : ℝ) * (1 - p0) - 1) * (8 * p0 + 1 / 4)) / (18 * (1 / 4 : ℝ) - 4) - (2 : ℝ) * (1 - p0)) / 8) * (1 - 6 * x)) =
      (768) * x ^ 2 + (1728*p0 ^ 2 - 810*p0 + 2) * x + (-288*p0 ^ 2 + 135*p0 - 11) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d8_g2_B2 {p0 x : ℝ} (hlo : (79 / 500 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (2 : ℝ) * x + ((2 - (9 * (1 / 4 : ℝ) * (1 - p0) - 1) * (8 * p0 + 1 / 4)) / (18 * (1 / 4 : ℝ) - 4) - (2 : ℝ) * (1 - p0)) / 8 ≤ ((8 * p0 + 1 / 4) * x) / (2 * (1 - 2 * p0 - 2 * x)) := by
  have hden_d : 0 < (2 * (1 - 2 * p0 - 2 * x)) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (256) * x ^ 2 + (576*p0 ^ 2 + 242*p0 - 98) * x + (576*p0 ^ 3 - 558*p0 ^ 2 + 157*p0 - 11) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (79 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 576*p0 ^ 3 - 558*p0 ^ 2 + 157*p0 - 11 = ((33562683 / 15625000 : ℝ) * v ^ 3 + (10457909 / 1125000 : ℝ) * v ^ 2 * u + (12089 / 1500 : ℝ) * v * u ^ 2 + (154 / 81 : ℝ) * u ^ 3) / (156590819 / 91125000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (256) / 36 + (576*p0 ^ 2 + 242*p0 - 98) / 6 + (576*p0 ^ 3 - 558*p0 ^ 2 + 157*p0 - 11) = 576*p0 ^ 3 - 462*p0 ^ 2 + 592*p0/3 - 182/9 := by ring
      rw [hrew]
      let u := p0 - (79 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 576*p0 ^ 3 - 462*p0 ^ 2 + 592*p0/3 - 182/9 = ((238359397 / 140625000 : ℝ) * v ^ 3 + (55355063 / 3375000 : ℝ) * v ^ 2 * u + (84398 / 3375 : ℝ) * v * u ^ 2 + (1829 / 162 : ℝ) * u ^ 3) / (156590819 / 91125000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro _ _ _
      have hrew : 4 * (256) * (576*p0 ^ 3 - 558*p0 ^ 2 + 157*p0 - 11) - (576*p0 ^ 2 + 242*p0 - 98) ^ 2 = -331776*p0 ^ 4 + 311040*p0 ^ 3 - 517060*p0 ^ 2 + 208200*p0 - 20868 := by ring
      rw [hrew]
      let u := p0 - (79 / 500 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -331776*p0 ^ 4 + 311040*p0 ^ 3 - 517060*p0 ^ 2 + 208200*p0 - 20868 = ((136513409471 / 976562500 : ℝ) * v ^ 4 + (11375803553 / 1406250 : ℝ) * v ^ 3 * u + (17631423967 / 1012500 : ℝ) * v ^ 2 * u ^ 2 + (914689 / 81 : ℝ) * v * u ^ 3 + (142567 / 81 : ℝ) * u ^ 4) / (84402451441 / 410062500000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hpos_den : (0 : ℝ) < 32 := by linarith only [hlo, hhi]
  have hid : (32) * (((8 * p0 + 1 / 4) * x) - ((2 : ℝ) * x + ((2 - (9 * (1 / 4 : ℝ) * (1 - p0) - 1) * (8 * p0 + 1 / 4)) / (18 * (1 / 4 : ℝ) - 4) - (2 : ℝ) * (1 - p0)) / 8) * (2 * (1 - 2 * p0 - 2 * x))) =
      (256) * x ^ 2 + (576*p0 ^ 2 + 242*p0 - 98) * x + (576*p0 ^ 3 - 558*p0 ^ 2 + 157*p0 - 11) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d9_g1_B1 {p0 x : ℝ} (hlo : (39 / 250 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (3 * p0 + 48 / 100) * x + ((4 - 9 * p0) / 4 * (7 * p0 + 1 / 4) - p0 / 2 - (3 * p0 + 48 / 100) * (1 - p0)) / 9 ≤ ((1 - 3 * x) * x) / (1 - 6 * x) := by
  have hden_d : 0 < (1 - 6 * x) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (64800*p0 - 432) * x ^ 2 + (-30600*p0 ^ 2 - 2598*p0 + 1320) * x + (5100*p0 ^ 2 - 1367*p0 + 92) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (39 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 5100*p0 ^ 2 - 1367*p0 + 92 = ((3577 / 1250 : ℝ) * v ^ 2 + (37154 / 1125 : ℝ) * v * u + (5713 / 54 : ℝ) * u ^ 2) / (18769 / 1265625 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (64800*p0 - 432) / 36 + (-30600*p0 ^ 2 - 2598*p0 + 1320) / 6 + (5100*p0 ^ 2 - 1367*p0 + 92) = 300 := by ring
      rw [hrew]
      norm_num
    · intro _ _ _
      have hrew : 4 * (64800*p0 - 432) * (5100*p0 ^ 2 - 1367*p0 + 92) - (-30600*p0 ^ 2 - 2598*p0 + 1320) ^ 2 = -936360000*p0 ^ 4 + 1162922400*p0 ^ 3 - 289104804*p0 ^ 2 + 33067296*p0 - 1901376 := by ring
      rw [hrew]
      let u := p0 - (39 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -936360000*p0 ^ 4 + 1162922400*p0 ^ 3 - 289104804*p0 ^ 2 + 33067296*p0 - 1901376 = ((31974291639 / 390625 : ℝ) * v ^ 4 + (154492507768 / 78125 : ℝ) * v ^ 3 * u + (1012152021386 / 140625 : ℝ) * v ^ 2 * u ^ 2 + (33192906424 / 3375 : ℝ) * v * u ^ 3 + (350497679 / 81 : ℝ) * u ^ 4) / (352275361 / 1601806640625 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hpos_den : (0 : ℝ) < 3600 := by linarith only [hlo, hhi]
  have hid : (3600) * (((1 - 3 * x) * x) - ((3 * p0 + 48 / 100) * x + ((4 - 9 * p0) / 4 * (7 * p0 + 1 / 4) - p0 / 2 - (3 * p0 + 48 / 100) * (1 - p0)) / 9) * (1 - 6 * x)) =
      (64800*p0 - 432) * x ^ 2 + (-30600*p0 ^ 2 - 2598*p0 + 1320) * x + (5100*p0 ^ 2 - 1367*p0 + 92) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d9_g1_B2 {p0 x : ℝ} (hlo : (39 / 250 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (3 * p0 + 48 / 100) * x + ((4 - 9 * p0) / 4 * (7 * p0 + 1 / 4) - p0 / 2 - (3 * p0 + 48 / 100) * (1 - p0)) / 9 ≤ ((1 - 3 * x) * (7 * p0 + 1 / 4) * x) / (2 * (1 - 2 * p0 - 2 * x)) := by
  have hden_d : 0 < (2 * (1 - 2 * p0 - 2 * x)) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (2106 - 16200*p0) * x ^ 2 + (11400*p0 ^ 2 + 7990*p0 - 1462) * x + (-10200*p0 ^ 3 + 7834*p0 ^ 2 - 1551*p0 + 92) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (39 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -10200*p0 ^ 3 + 7834*p0 ^ 2 - 1551*p0 + 92 = ((153811 / 78125 : ℝ) * v ^ 3 + (1124698 / 46875 : ℝ) * v ^ 2 * u + (885593 / 10125 : ℝ) * v * u ^ 2 + (11426 / 243 : ℝ) * u ^ 3) / (2571353 / 1423828125 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (2106 - 16200*p0) / 36 + (11400*p0 ^ 2 + 7990*p0 - 1462) / 6 + (-10200*p0 ^ 3 + 7834*p0 ^ 2 - 1551*p0 + 92) = -10200*p0 ^ 3 + 9734*p0 ^ 2 - 2008*p0/3 - 559/6 := by ring
      rw [hrew]
      let u := p0 - (39 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -10200*p0 ^ 3 + 9734*p0 ^ 2 - 2008*p0/3 - 559/6 = ((136058 / 234375 : ℝ) * v ^ 3 + (84115982 / 421875 : ℝ) * v ^ 2 * u + (4764748 / 10125 : ℝ) * v * u ^ 2 + (61568 / 243 : ℝ) * u ^ 3) / (2571353 / 1423828125 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro hc2 _ _
      have hle : 0 ≤ -(2106 - 16200*p0) := by
        have hrew : -(2106 - 16200*p0) = 16200*p0 - 2106 := by ring
        rw [hrew]
        let u := p0 - (39 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
        have hbern : 16200*p0 - 2106 = ((2106 / 5 : ℝ) * v + 2394 * u) / (137 / 1125 : ℝ) := by dsimp only [u, v]; ring
        rw [hbern]; positivity
      linarith only [hc2, hle]
  have hpos_den : (0 : ℝ) < 1800 := by linarith only [hlo, hhi]
  have hid : (1800) * (((1 - 3 * x) * (7 * p0 + 1 / 4) * x) - ((3 * p0 + 48 / 100) * x + ((4 - 9 * p0) / 4 * (7 * p0 + 1 / 4) - p0 / 2 - (3 * p0 + 48 / 100) * (1 - p0)) / 9) * (2 * (1 - 2 * p0 - 2 * x))) =
      (2106 - 16200*p0) * x ^ 2 + (11400*p0 ^ 2 + 7990*p0 - 1462) * x + (-10200*p0 ^ 3 + 7834*p0 ^ 2 - 1551*p0 + 92) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d9_g2_B1 {p0 x : ℝ} (hlo : (39 / 250 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (9 / 5 : ℝ) * x + ((2 - (9 * (7 / 27 : ℝ) * (1 - p0) - 1) * (7 * p0 + 1 / 4)) / (18 * (7 / 27 : ℝ) - 4) - (9 / 5 : ℝ) * (1 - p0)) / 9 ≤ (x) / (1 - 6 * x) := by
  have hden_d : 0 < (1 - 6 * x) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (3888) * x ^ 2 + (5880*p0 ^ 2 - 2718*p0 - 120) * x + (-980*p0 ^ 2 + 453*p0 - 28) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (39 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -980*p0 ^ 2 + 453*p0 - 28 = ((117617 / 6250 : ℝ) * v ^ 2 + (6946 / 125 : ℝ) * v * u + (3599 / 162 : ℝ) * u ^ 2) / (18769 / 1265625 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (3888) / 36 + (5880*p0 ^ 2 - 2718*p0 - 120) / 6 + (-980*p0 ^ 2 + 453*p0 - 28) = 60 := by ring
      rw [hrew]
      norm_num
    · intro _ _ _
      have hrew : 4 * (3888) * (-980*p0 ^ 2 + 453*p0 - 28) - (5880*p0 ^ 2 - 2718*p0 - 120) ^ 2 = -34574400*p0 ^ 4 + 31963680*p0 ^ 3 - 21217284*p0 ^ 2 + 6392736*p0 - 449856 := by ring
      rw [hrew]
      let u := p0 - (39 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -34574400*p0 ^ 4 + 31963680*p0 ^ 3 - 21217284*p0 ^ 2 + 6392736*p0 - 449856 = ((1288457471799 / 9765625 : ℝ) * v ^ 4 + (281384867448 / 390625 : ℝ) * v ^ 3 * u + (168993442106 / 140625 : ℝ) * v ^ 2 * u ^ 2 + (887558728 / 1125 : ℝ) * v * u ^ 3 + (122481791 / 729 : ℝ) * u ^ 4) / (352275361 / 1601806640625 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hpos_den : (0 : ℝ) < 360 := by linarith only [hlo, hhi]
  have hid : (360) * ((x) - ((9 / 5 : ℝ) * x + ((2 - (9 * (7 / 27 : ℝ) * (1 - p0) - 1) * (7 * p0 + 1 / 4)) / (18 * (7 / 27 : ℝ) - 4) - (9 / 5 : ℝ) * (1 - p0)) / 9) * (1 - 6 * x)) =
      (3888) * x ^ 2 + (5880*p0 ^ 2 - 2718*p0 - 120) * x + (-980*p0 ^ 2 + 453*p0 - 28) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6_cert_d9_g2_B2 {p0 x : ℝ} (hlo : (39 / 250 : ℝ) ≤ p0) (hhi : p0 ≤ (5 / 18 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (9 / 5 : ℝ) * x + ((2 - (9 * (7 / 27 : ℝ) * (1 - p0) - 1) * (7 * p0 + 1 / 4)) / (18 * (7 / 27 : ℝ) - 4) - (9 / 5 : ℝ) * (1 - p0)) / 9 ≤ ((7 * p0 + 1 / 4) * x) / (2 * (1 - 2 * p0 - 2 * x)) := by
  have hden_d : 0 < (2 * (1 - 2 * p0 - 2 * x)) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (1296) * x ^ 2 + (1960*p0 ^ 2 + 1650*p0 - 547) * x + (1960*p0 ^ 3 - 1886*p0 ^ 2 + 509*p0 - 28) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (39 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 1960*p0 ^ 3 - 1886*p0 ^ 2 + 509*p0 - 28 = ((5057531 / 390625 : ℝ) * v ^ 3 + (6552374 / 140625 : ℝ) * v ^ 2 * u + (404813 / 10125 : ℝ) * v * u ^ 2 + (7198 / 729 : ℝ) * u ^ 3) / (2571353 / 1423828125 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (1296) / 36 + (1960*p0 ^ 2 + 1650*p0 - 547) / 6 + (1960*p0 ^ 3 - 1886*p0 ^ 2 + 509*p0 - 28) = 1960*p0 ^ 3 - 4678*p0 ^ 2/3 + 784*p0 - 499/6 := by ring
      rw [hrew]
      let u := p0 - (39 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 1960*p0 ^ 3 - 4678*p0 ^ 2/3 + 784*p0 - 499/6 = ((10113718 / 1171875 : ℝ) * v ^ 3 + (11185934 / 140625 : ℝ) * v ^ 2 * u + (3756664 / 30375 : ℝ) * v * u ^ 2 + (41044 / 729 : ℝ) * u ^ 3) / (2571353 / 1423828125 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro _ _ _
      have hrew : 4 * (1296) * (1960*p0 ^ 3 - 1886*p0 ^ 2 + 509*p0 - 28) - (1960*p0 ^ 2 + 1650*p0 - 547) ^ 2 = -3841600*p0 ^ 4 + 3692640*p0 ^ 3 - 10355284*p0 ^ 2 + 4443756*p0 - 444361 := by ring
      rw [hrew]
      let u := p0 - (39 / 250 : ℝ); let v := (5 / 18 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -3841600*p0 ^ 4 + 3692640*p0 ^ 3 - 10355284*p0 ^ 2 + 4443756*p0 - 444361 = ((84007710236 / 9765625 : ℝ) * v ^ 4 + (81187848104 / 390625 : ℝ) * v ^ 3 * u + (551370723404 / 1265625 : ℝ) * v ^ 2 * u ^ 2 + (2880849392 / 10125 : ℝ) * v * u ^ 3 + (310145264 / 6561 : ℝ) * u ^ 4) / (352275361 / 1601806640625 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hpos_den : (0 : ℝ) < 180 := by linarith only [hlo, hhi]
  have hid : (180) * (((7 * p0 + 1 / 4) * x) - ((9 / 5 : ℝ) * x + ((2 - (9 * (7 / 27 : ℝ) * (1 - p0) - 1) * (7 * p0 + 1 / 4)) / (18 * (7 / 27 : ℝ) - 4) - (9 / 5 : ℝ) * (1 - p0)) / 9) * (2 * (1 - 2 * p0 - 2 * x))) =
      (1296) * x ^ 2 + (1960*p0 ^ 2 + 1650*p0 - 547) * x + (1960*p0 ^ 3 - 1886*p0 ^ 2 + 509*p0 - 28) := by ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6b_cert_B1 {p0 x : ℝ} (hlo : (1 / 6 : ℝ) ≤ p0) (hhi : p0 ≤ (172 / 1000 : ℝ)) (hx0 : (12 / 100 : ℝ) ≤ x) (hx1 : x < 1 / 6) :
    (5 / 2 : ℝ) * x + (((4 - 9 * p0) / (2 * (1 - 2 * p0)) - p0 / 2) - (5 / 2 : ℝ) * (96 / 100 - p0) - 4 / 100) / 5 ≤ ((1 - 3 * x) * x) / (1 - 6 * x) := by
  have hden_d : 0 < (1 - 6 * x) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  let y := x - (12 / 100 : ℝ)
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith only [hx0]
  have hy1 : y ≤ (7 / 150 : ℝ) := by dsimp only [y]; linarith only [hx1]
  have hpoly : 0 ≤ (3000 - 6000*p0) * y ^ 2 + (-1200*p0 ^ 2 + 24*p0 + 213) * y + (56*p0 ^ 2 - 743*p0/25 + 109/25) := by
    refine quad_nonneg_on_zero_bound (B := (7 / 150 : ℝ)) (by norm_num) hy0 hy1 ?_ ?_ ?_
    · let u := p0 - (1 / 6 : ℝ); let v := (43 / 250 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 56*p0 ^ 2 - 743*p0/25 + 109/25 = ((433 / 450 : ℝ) * v ^ 2 + (17489 / 9375 : ℝ) * v * u + (28277 / 31250 : ℝ) * u ^ 2) / (4 / 140625 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (3000 - 6000*p0) * (7 / 150 : ℝ) ^ 2 + (-1200*p0 ^ 2 + 24*p0 + 213) * (7 / 150 : ℝ) + (56*p0 ^ 2 - 743*p0/25 + 109/25) = 125/6 - 125*p0/3 := by ring
      rw [hrew]
      let u := p0 - (1 / 6 : ℝ); let v := (43 / 250 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 125/6 - 125*p0/3 = ((125 / 9 : ℝ) * v + (41 / 3 : ℝ) * u) / (2 / 375 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro _ hc1 _
      have hle : 0 ≤ (-1200*p0 ^ 2 + 24*p0 + 213) := by
        let u := p0 - (1 / 6 : ℝ); let v := (43 / 250 : ℝ) - p0
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
        have hbern : -1200*p0 ^ 2 + 24*p0 + 213 = ((551 / 3 : ℝ) * v ^ 2 + (45666 / 125 : ℝ) * v * u + (113517 / 625 : ℝ) * u ^ 2) / (4 / 140625 : ℝ) := by dsimp only [u, v]; ring
        rw [hbern]; positivity
      linarith only [hc1, hle]
  have hpos_den : (0 : ℝ) < 250 - 500*p0 := by linarith only [hlo, hhi]
  have h1m2 : 1 - 2 * p0 ≠ 0 := by linarith only [hhi]
  have h1m2' : 1 - p0 * 2 ≠ 0 := by linarith only [hhi]
  have hid : (250 - 500*p0) * (((1 - 3 * x) * x) - ((5 / 2 : ℝ) * x + (((4 - 9 * p0) / (2 * (1 - 2 * p0)) - p0 / 2) - (5 / 2 : ℝ) * (96 / 100 - p0) - 4 / 100) / 5) * (1 - 6 * x)) =
      (3000 - 6000*p0) * y ^ 2 + (-1200*p0 ^ 2 + 24*p0 + 213) * y + (56*p0 ^ 2 - 743*p0/25 + 109/25) := by
    dsimp only [y]; field_simp [h1m2, h1m2']; ring
  nlinarith only [hpos_den, hpoly, hid]

lemma l6b_cert_B2 {p0 x : ℝ} (hlo : (1 / 6 : ℝ) ≤ p0) (hhi : p0 ≤ (172 / 1000 : ℝ)) (hx0 : (12 / 100 : ℝ) ≤ x) (hx1 : x < 1 / 6) :
    (5 / 2 : ℝ) * x + (((4 - 9 * p0) / (2 * (1 - 2 * p0)) - p0 / 2) - (5 / 2 : ℝ) * (96 / 100 - p0) - 4 / 100) / 5 ≤ ((1 - 3 * x) * x) / ((1 - 2 * p0) * (1 - 2 * p0 - 2 * x)) := by
  have hden_d : 0 < ((1 - 2 * p0) * (1 - 2 * p0 - 2 * x)) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  let y := x - (12 / 100 : ℝ)
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith only [hx0]
  have hy1 : y ≤ (7 / 150 : ℝ) := by dsimp only [y]; linarith only [hx1]
  have hpoly : 0 ≤ (500 - 2500*p0) * y ^ 2 + (-2900*p0 ^ 2 + 2138*p0 - 299) * y + (-400*p0 ^ 3 + 90*p0 ^ 2 + 3239*p0/25 - 527/25) := by
    refine quad_nonneg_on_zero_bound (B := (7 / 150 : ℝ)) (by norm_num) hy0 hy1 ?_ ?_ ?_
    · let u := p0 - (1 / 6 : ℝ); let v := (43 / 250 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -400*p0 ^ 3 + 90*p0 ^ 2 + 3239*p0/25 - 527/25 = ((784 / 675 : ℝ) * v ^ 3 + (38978 / 9375 : ℝ) * v ^ 2 * u + (9052 / 1875 : ℝ) * v * u ^ 2 + (143086 / 78125 : ℝ) * u ^ 3) / (8 / 52734375 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have hrew : (500 - 2500*p0) * (7 / 150 : ℝ) ^ 2 + (-2900*p0 ^ 2 + 2138*p0 - 299) * (7 / 150 : ℝ) + (-400*p0 ^ 3 + 90*p0 ^ 2 + 3239*p0/25 - 527/25) = -400*p0 ^ 3 - 136*p0 ^ 2/3 + 2015*p0/9 - 611/18 := by ring
      rw [hrew]
      let u := p0 - (1 / 6 : ℝ); let v := (43 / 250 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -400*p0 ^ 3 - 136*p0 ^ 2/3 + 2015*p0/9 - 611/18 = ((7 / 27 : ℝ) * v ^ 3 + (5783 / 3375 : ℝ) * v ^ 2 * u + (1114681 / 421875 : ℝ) * v * u ^ 2 + (835259 / 703125 : ℝ) * u ^ 3) / (8 / 52734375 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro _ _ hv0
      have hle : 0 ≤ -(2 * (500 - 2500*p0) * (7 / 150 : ℝ) + (-2900*p0 ^ 2 + 2138*p0 - 299)) := by
        have hrew : -(2 * (500 - 2500*p0) * (7 / 150 : ℝ) + (-2900*p0 ^ 2 + 2138*p0 - 299)) = 2900*p0 ^ 2 - 5714*p0/3 + 757/3 := by ring
        rw [hrew]
        let u := p0 - (1 / 6 : ℝ); let v := (43 / 250 : ℝ) - p0
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
        have hbern : 2900*p0 ^ 2 - 5714*p0/3 + 757/3 = ((139 / 9 : ℝ) * v ^ 2 + (29122 / 1125 : ℝ) * v * u + (19733 / 1875 : ℝ) * u ^ 2) / (4 / 140625 : ℝ) := by dsimp only [u, v]; ring
        rw [hbern]; positivity
      linarith only [hv0, hle]
  have hpos_den : (0 : ℝ) < 250 := by linarith only [hlo, hhi]
  have h1m2 : 1 - 2 * p0 ≠ 0 := by linarith only [hhi]
  have h1m2' : 1 - p0 * 2 ≠ 0 := by linarith only [hhi]
  have hid : (250) * (((1 - 3 * x) * x) - ((5 / 2 : ℝ) * x + (((4 - 9 * p0) / (2 * (1 - 2 * p0)) - p0 / 2) - (5 / 2 : ℝ) * (96 / 100 - p0) - 4 / 100) / 5) * ((1 - 2 * p0) * (1 - 2 * p0 - 2 * x))) =
      (500 - 2500*p0) * y ^ 2 + (-2900*p0 ^ 2 + 2138*p0 - 299) * y + (-400*p0 ^ 3 + 90*p0 ^ 2 + 3239*p0/25 - 527/25) := by
    dsimp only [y]; field_simp [h1m2, h1m2']; ring
  nlinarith only [hpos_den, hpoly, hid]

/-- Helper: sum over `j ≠ 0` of a linear lower bound `a * p j + b` on `Fin (d + 1)`. -/
lemma sum_tail_linear_ge {d : ℕ} (p f : Fin (d + 1) → ℝ) (a b : ℝ)
    (hp_sum : ∑ i, p i = 1) (hf0 : f ⟨0, by omega⟩ = 0)
    (hpt : ∀ j : Fin (d + 1), j ≠ ⟨0, by omega⟩ → a * p j + b ≤ f j) :
    a * (1 - p ⟨0, by omega⟩) + (d : ℝ) * b ≤ ∑ j : Fin (d + 1), f j := by
  let i0 : Fin (d + 1) := ⟨0, by omega⟩
  have hsum_p : ∑ j ∈ Finset.univ.erase i0, p j = 1 - p i0 := by
    have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i0); linarith
  have hcard : (Finset.univ.erase i0 : Finset (Fin (d + 1))).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]; omega
  have hsum_f : ∑ j : Fin (d + 1), f j = ∑ j ∈ Finset.univ.erase i0, f j := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0), hf0, zero_add]
  rw [hsum_f]
  calc a * (1 - p i0) + (d : ℝ) * b
      = ∑ j ∈ Finset.univ.erase i0, (a * p j + b) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_p, Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.univ.erase i0, f j :=
          Finset.sum_le_sum (fun j hj => hpt j (Finset.mem_erase.mp hj).1)

/-- Lemma 6 (`d = 5`): Capped Pin-0 (`κ = 3`) for `p 0 ∈ [1/6, 5/18]`, `p 1 < 1/6`,
achieving rational `43 / 200 < (16 - 2√10) / 45`. -/
lemma lemma6_d5
    (p : Fin 6 → ℝ) (y : Fin 6 → Fin 5 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp0_lo : 1 / 6 ≤ p 0) (hp0_hi : p 0 ≤ 5 / 18) (hp1_lt : p 1 < 1 / 6) :
    ∃ J : Fin 3 → Fin 6,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤
        ((16 - 2 * Real.sqrt 10) / 45) * ∑ i, p i * normSq (y i) := by
  let p0 := p 0
  have hpj_lt : ∀ j : Fin 6, j ≠ 0 → p j < 1 / 6 := by
    intro j hj
    have hj1 : (1 : Fin 6) ≤ j := Fin.le_iff_val_le_val.mpr (by
      have hne : j.1 ≠ 0 := by simpa using Fin.val_ne_of_ne hj
      change 1 ≤ j.1; omega)
    exact lt_of_le_of_lt (hsort 1 j hj1) hp1_lt
  let q : Fin 6 → ℝ := fun j =>
    if j = 0 then 0 else min (p j / (1 - 6 * p j)) (3 * p j / (1 - 2 * p0 - 2 * p j))
  let A : ℝ := (2 * p0 + 4 * ∑ j : Fin 6, (1 - 3 * p j) * q j) / (4 - 9 * p0)
  have h4m9 : 0 < 4 - 9 * p0 := by linarith
  have hq0 : q 0 = 0 := by simp [q]
  have hq_nn : ∀ j, 0 ≤ q j := by
    intro j; dsimp only [q]; split_ifs with h
    · exact le_refl 0
    · refine le_min (div_nonneg (hp j) (by linarith [hpj_lt j h]))
        (div_nonneg (by linarith [hp j]) (by linarith [hpj_lt j h]))
  have hq_cap1 : ∀ j, j ≠ 0 → (1 - 6 * p j) * q j ≤ p j := by
    intro j hj; dsimp only [q]; rw [if_neg hj]
    have h1m6 : 0 < 1 - 6 * p j := by linarith [hpj_lt j hj]
    calc (1 - 6 * p j) * min (p j / (1 - 6 * p j)) (3 * p j / (1 - 2 * p0 - 2 * p j))
        ≤ (1 - 6 * p j) * (p j / (1 - 6 * p j)) := mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt h1m6)
      _ = p j := mul_div_cancel₀ _ (ne_of_gt h1m6)
  -- Check `∑ (1 - 3 p j) q j ≥ 6 - 14 p0`, hence `A ≥ 6`!
  have hsum_g1 : 6 - 14 * p0 ≤ ∑ j : Fin 6, (1 - 3 * p j) * q j := by
    have hlin := sum_tail_linear_ge p (fun j => (1 - 3 * p j) * q j) 15 ((6 - 14 * p0 - 15 * (1 - p0)) / 5)
      hp_sum (by show (1 - 3 * p 0) * q 0 = 0; rw [hq0, mul_zero]) (fun j hj => by
        have hj' : j ≠ 0 := hj
        dsimp only [q]; rw [if_neg hj']
        have h1m3 : 0 ≤ 1 - 3 * p j := by linarith [hpj_lt j hj']
        rw [mul_min_of_nonneg _ _ h1m3]
        refine le_min ?_ ?_
        · have h := l6_cert_d5_g1_B1 hp0_lo hp0_hi (hp j) (hpj_lt j hj')
          have hrw : (1 - 3 * p j) * (p j / (1 - 6 * p j)) = (1 - 3 * p j) * p j / (1 - 6 * p j) := by ring
          linarith
        · have h := l6_cert_d5_g1_B2 hp0_lo hp0_hi (hp j) (hpj_lt j hj')
          have hrw : (1 - 3 * p j) * (3 * p j / (1 - 2 * p0 - 2 * p j)) =
              (1 - 3 * p j) * (3 * p j) / (1 - 2 * p0 - 2 * p j) := by ring
          linarith)
    norm_num at hlin; linarith
  have hA_ge6 : 6 ≤ A := by
    dsimp only [A]; rw [le_div_iff₀ h4m9]; linarith
  have hq_cap2 : ∀ j, j ≠ 0 → 2 * (1 - 2 * p0 - 2 * p j) * q j ≤ A * p j := by
    intro j hj; dsimp only [q]; rw [if_neg hj]
    have hden : 0 < 1 - 2 * p0 - 2 * p j := by linarith [hpj_lt j hj]
    calc 2 * (1 - 2 * p0 - 2 * p j) * min (p j / (1 - 6 * p j)) (3 * p j / (1 - 2 * p0 - 2 * p j))
        ≤ 2 * (1 - 2 * p0 - 2 * p j) * (3 * p j / (1 - 2 * p0 - 2 * p j)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = 6 * p j := by
          have : 2 * (1 - 2 * p0 - 2 * p j) * (3 * p j / (1 - 2 * p0 - 2 * p j)) =
              2 * ((1 - 2 * p0 - 2 * p j) * (3 * p j / (1 - 2 * p0 - 2 * p j))) := by ring
          rw [this, mul_div_cancel₀ _ (ne_of_gt hden)]; ring
      _ ≤ A * p j := mul_le_mul_of_nonneg_right hA_ge6 (hp j)
  have hg1 : 0 ≤ p0 / 2 + (∑ j : Fin 6, (1 - 3 * p j) * q j) - (4 - 9 * p0) / 4 * A := by
    dsimp only [A]
    have : (4 - 9 * p0) / 4 * ((2 * p0 + 4 * ∑ j : Fin 6, (1 - 3 * p j) * q j) / (4 - 9 * p0)) =
        (2 * p0 + 4 * ∑ j : Fin 6, (1 - 3 * p j) * q j) / 4 := by
      have h' : 4 - 9 * p0 ≠ 0 := ne_of_gt h4m9
      calc (4 - 9 * p0) / 4 * ((2 * p0 + 4 * ∑ j : Fin 6, (1 - 3 * p j) * q j) / (4 - 9 * p0))
          = ((4 - 9 * p0) * ((2 * p0 + 4 * ∑ j : Fin 6, (1 - 3 * p j) * q j) / (4 - 9 * p0))) / 4 := by ring
        _ = (2 * p0 + 4 * ∑ j : Fin 6, (1 - 3 * p j) * q j) / 4 := by rw [mul_div_cancel₀ _ h']
    linarith
  -- Check `hg2` at rational `ρ = 43 / 200`!
  have hg2_rat : 0 ≤ (9 * (43 / 200 : ℝ) * (1 - p0) - 1) * A + (18 * (43 / 200 : ℝ) - 4) * (∑ j : Fin 6, q j) - 2 := by
    let c1 : ℝ := 4 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1)
    let c2 : ℝ := (4 - 9 * p0) * (18 * (43 / 200 : ℝ) - 4)
    have hsum_g2 : 2 * (4 - 9 * p0) - 2 * p0 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1) ≤
        ∑ j : Fin 6, (c1 * (1 - 3 * p j) + c2) * q j := by
      have hlin := sum_tail_linear_ge p (fun j => (c1 * (1 - 3 * p j) + c2) * q j) 15
        ((2 * (4 - 9 * p0) - 2 * p0 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1) - 15 * (1 - p0)) / 5)
        hp_sum (by show (c1 * (1 - 3 * p 0) + c2) * q 0 = 0; rw [hq0, mul_zero]) (fun j hj => by
          have hj' : j ≠ 0 := hj
          dsimp only [q]; rw [if_neg hj']
          have hfac_nn : 0 ≤ c1 * (1 - 3 * p j) + c2 := by
            dsimp only [c1, c2]; nlinarith [hpj_lt j hj']
          rw [mul_min_of_nonneg _ _ hfac_nn]
          refine le_min ?_ ?_
          · have h := l6_cert_d5_g2_B1 hp0_lo hp0_hi (hp j) (hpj_lt j hj')
            dsimp only [c1, c2] at h ⊢
            have hrw : (4 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1) * (1 - 3 * p j) +
                (4 - 9 * p0) * (18 * (43 / 200 : ℝ) - 4)) * (p j / (1 - 6 * p j)) =
                (4 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1) * (1 - 3 * p j) +
                (4 - 9 * p0) * (18 * (43 / 200 : ℝ) - 4)) * p j / (1 - 6 * p j) := by ring
            linarith
          · have h := l6_cert_d5_g2_B2 hp0_lo hp0_hi (hp j) (hpj_lt j hj')
            dsimp only [c1, c2] at h ⊢
            have hrw : (4 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1) * (1 - 3 * p j) +
                (4 - 9 * p0) * (18 * (43 / 200 : ℝ) - 4)) * (3 * p j / (1 - 2 * p0 - 2 * p j)) =
                (4 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1) * (1 - 3 * p j) +
                (4 - 9 * p0) * (18 * (43 / 200 : ℝ) - 4)) * (3 * p j) / (1 - 2 * p0 - 2 * p j) := by ring
            linarith)
      norm_num at hlin; linarith
    have hexp : ∑ j : Fin 6, (c1 * (1 - 3 * p j) + c2) * q j =
        c1 * (∑ j : Fin 6, (1 - 3 * p j) * q j) + c2 * (∑ j : Fin 6, q j) := by
      have : ∀ j : Fin 6, (c1 * (1 - 3 * p j) + c2) * q j = c1 * ((1 - 3 * p j) * q j) + c2 * q j := fun j => by ring
      rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hmul_eq : (4 - 9 * p0) * ((9 * (43 / 200 : ℝ) * (1 - p0) - 1) * A +
          (18 * (43 / 200 : ℝ) - 4) * (∑ j : Fin 6, q j) - 2) =
        c1 * (∑ j : Fin 6, (1 - 3 * p j) * q j) + c2 * (∑ j : Fin 6, q j) -
          (2 * (4 - 9 * p0) - 2 * p0 * (9 * (43 / 200 : ℝ) * (1 - p0) - 1)) := by
      dsimp only [A, c1, c2]
      have h' : 4 - 9 * p0 ≠ 0 := ne_of_gt h4m9
      calc _ = (9 * (43 / 200 : ℝ) * (1 - p0) - 1) *
              ((4 - 9 * p0) * ((2 * p0 + 4 * ∑ j : Fin 6, (1 - 3 * p j) * q j) / (4 - 9 * p0))) +
            (4 - 9 * p0) * ((18 * (43 / 200 : ℝ) - 4) * (∑ j : Fin 6, q j) - 2) := by ring
        _ = (9 * (43 / 200 : ℝ) * (1 - p0) - 1) * (2 * p0 + 4 * ∑ j : Fin 6, (1 - 3 * p j) * q j) +
            (4 - 9 * p0) * ((18 * (43 / 200 : ℝ) - 4) * (∑ j : Fin 6, q j) - 2) := by rw [mul_div_cancel₀ _ h']
        _ = _ := by ring
    nlinarith
  obtain ⟨J, hJ⟩ := pin0_general_identity (d := 5) (by omega) p y hp hp_sum hcenter A q (43 / 200)
    (by linarith) (by show p 0 < 1; linarith) hq0 hq_nn hq_cap1 hq_cap2 hg1 hg2_rat
  have hrat_lt : (43 / 200 : ℝ) ≤ (16 - 2 * Real.sqrt 10) / 45 := by
    have hsq10 : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have h10 : 400 * Real.sqrt 10 < 1265 := by
      have : (400 * Real.sqrt 10) ^ 2 < (1265 : ℝ) ^ 2 := by
        calc (400 * Real.sqrt 10) ^ 2 = 160000 * (Real.sqrt 10) ^ 2 := by ring
          _ = 1600000 := by rw [hsq10]; norm_num
          _ < (1265 : ℝ) ^ 2 := by norm_num
      nlinarith [Real.sqrt_nonneg 10]
    linarith
  have hV_nn : 0 ≤ ∑ i : Fin 6, p i * normSq (y i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (normSq_nonneg _))
  exact ⟨J, le_trans hJ (mul_le_mul_of_nonneg_right hrat_lt hV_nn)⟩

/-- Theorem 3 (Exact Irrational Upper Bound for `d = 5, n = 3`): `F(5, 3) ≤ (61 - 2√10) / 45`.
Completely closed by Lemmas 1–6! -/
theorem mean_selection_d5_n3_upper {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Fin 5 → ℝ) :
    ∃ I : Fin 3 → Fin N,
      sqLoss x (tupleMean x I) ≤
        ((61 - 2 * Real.sqrt 10) / 45) * sqLoss x (meanVec x) := by
  have hsq10 : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h10_hi : Real.sqrt 10 < 317 / 100 := by
    have : (Real.sqrt 10) ^ 2 < (317 / 100 : ℝ) ^ 2 := by rw [hsq10]; norm_num
    nlinarith [Real.sqrt_nonneg 10]
  have hsq13 : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h13_lo : 36 / 10 < Real.sqrt 13 := by
    have : (36 / 10 : ℝ) ^ 2 < (Real.sqrt 13) ^ 2 := by rw [hsq13]; norm_num
    nlinarith [Real.sqrt_nonneg 13]
  have hρ5_ge15 : (1 / 5 : ℝ) ≤ (16 - 2 * Real.sqrt 10) / 45 := by linarith
  have hρ4_le_ρ5 : (11 - Real.sqrt 13) / 36 ≤ (16 - 2 * Real.sqrt 10) / 45 := by linarith
  have hrew : (61 - 2 * Real.sqrt 10) / 45 = 1 + (16 - 2 * Real.sqrt 10) / 45 := by ring
  rw [hrew]
  refine upper_of_sorted_simplex hN (by linarith) x (fun p y hp hp_sum hsort hcenter => ?_)
  have hV_nn : 0 ≤ ∑ i : Fin 6, p i * normSq (y i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (normSq_nonneg _))
  by_cases h1 : 4 / 9 ≤ p 0 ∨ 2 / 9 ≤ p 1
  · obtain ⟨J, hJ⟩ := lemma1_upward_star (by omega : 4 ≤ 5) p y hp hp_sum hsort hcenter h1
    exact ⟨J, le_trans hJ (mul_le_mul_of_nonneg_right hρ5_ge15 hV_nn)⟩
  push Not at h1; obtain ⟨hp0_lt, hp1_lt29⟩ := h1
  by_cases hS : 4 / 9 ≤ p 0 + p 1
  · by_cases hp1_16 : 1 / 6 ≤ p 1
    · obtain ⟨J, hJ⟩ := lemma2_A2 (by omega : 4 ≤ 5) p y hp hp_sum hcenter hp0_lt hp1_16 hp1_lt29 hS
      exact ⟨J, le_trans hJ (mul_le_mul_of_nonneg_right hρ5_ge15 hV_nn)⟩
    · push Not at hp1_16
      have hp0_lo : 5 / 18 ≤ p 0 := by linarith
      exact lemma3_uncapped_pin0 (by omega : 4 ≤ 5) p y hp hp_sum hsort hcenter hp0_lo hp0_lt hp1_16
        (Rd_bound_d5 hp0_lt)
  · push Not at hS
    by_cases hp2_16 : 1 / 6 ≤ p 2
    · obtain ⟨J, hJ⟩ := lemma4_A3 (by omega : 4 ≤ 5) p y hp hp_sum hsort hcenter hS hp2_16
      exact ⟨J, le_trans hJ (mul_le_mul_of_nonneg_right hρ5_ge15 hV_nn)⟩
    · push Not at hp2_16
      by_cases hp1_16 : 1 / 6 ≤ p 1
      · have hS_gt13 : 1 / 3 < p 0 + p 1 := by
          have hsum6 : p 0 + p 1 + p 2 + p 3 + p 4 + p 5 = 1 := by simpa [Fin.sum_univ_six] using hp_sum
          have h23 : p 3 ≤ p 2 := hsort 2 3 (by decide)
          have h24 : p 4 ≤ p 2 := hsort 2 4 (by decide)
          have h25 : p 5 ≤ p 2 := hsort 2 5 (by decide)
          linarith
        have hbd : ((4 : ℝ) * (1 - (p 0 + p 1)) * (9 - 18 * (p 0 + p 1)) +
              (5 - 9 * (p 0 + p 1)) * (4 - 6 + 6 * (p 0 + p 1))) /
            (9 * (1 - (p 0 + p 1)) * (4 - 6 + 6 * (p 0 + p 1) + 5 * 4 * (1 - 2 * (p 0 + p 1)))) ≤
            (16 - 2 * Real.sqrt 10) / 45 :=
          le_trans (Rd_bound_d4 hS_gt13 hS) hρ4_le_ρ5
        exact lemma5_pin01 (le_refl 5) p y hp hp_sum hsort hcenter hS hp1_16 hp2_16
          (by simpa using hbd)
      · push Not at hp1_16
        by_cases hp0_518 : 5 / 18 ≤ p 0
        · exact lemma3_uncapped_pin0 (by omega : 4 ≤ 5) p y hp hp_sum hsort hcenter hp0_518 hp0_lt hp1_16
            (Rd_bound_d5 hp0_lt)
        · push Not at hp0_518
          have hp0_ge16 : 1 / 6 ≤ p 0 := by
            have hsum6 : p 0 + p 1 + p 2 + p 3 + p 4 + p 5 = 1 := by simpa [Fin.sum_univ_six] using hp_sum
            have h01 : p 1 ≤ p 0 := hsort 0 1 (by decide)
            have h02 : p 2 ≤ p 0 := hsort 0 2 (by decide)
            have h03 : p 3 ≤ p 0 := hsort 0 3 (by decide)
            have h04 : p 4 ≤ p 0 := hsort 0 4 (by decide)
            have h05 : p 5 ≤ p 0 := hsort 0 5 (by decide)
            linarith
          exact lemma6_d5 p y hp hp_sum hsort hcenter hp0_ge16 (le_of_lt hp0_518) hp1_16

/-- Lemma 6 (`d = 6`): Capped Pin-0 (`A = 2 / (1 - 2 p0)`) for `p 0 ∈ [172/1000, 5/18]`, `p 1 < 1/6`. -/
lemma lemma6_d6
    (p : Fin 7 → ℝ) (y : Fin 7 → Fin 6 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp0_lo : (172 / 1000 : ℝ) ≤ p 0) (hp0_hi : p 0 ≤ 5 / 18) (hp1_lt : p 1 < 1 / 6) :
    ∃ J : Fin 3 → Fin 7,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (2 / 9 : ℝ) * ∑ i, p i * normSq (y i) := by
  let p0 := p 0
  have hpj_lt : ∀ j : Fin 7, j ≠ 0 → p j < 1 / 6 := by
    intro j hj
    have hj1 : (1 : Fin 7) ≤ j := Fin.le_iff_val_le_val.mpr (by
      have hne : j.1 ≠ 0 := by simpa using Fin.val_ne_of_ne hj
      change 1 ≤ j.1; omega)
    exact lt_of_le_of_lt (hsort 1 j hj1) hp1_lt
  let A : ℝ := 2 / (1 - 2 * p0)
  have h1m2 : 0 < 1 - 2 * p0 := by linarith
  let q : Fin 7 → ℝ := fun j =>
    if j = 0 then 0 else min (p j / (1 - 6 * p j)) (p j / ((1 - 2 * p0) * (1 - 2 * p0 - 2 * p j)))
  have hq0 : q 0 = 0 := by simp [q]
  have hq_nn : ∀ j, 0 ≤ q j := by
    intro j; dsimp only [q]; split_ifs with h
    · exact le_refl 0
    · refine le_min (div_nonneg (hp j) (by linarith [hpj_lt j h]))
        (div_nonneg (hp j) (mul_nonneg (le_of_lt h1m2) (by linarith [hpj_lt j h])))
  have hq_cap1 : ∀ j, j ≠ 0 → (1 - 6 * p j) * q j ≤ p j := by
    intro j hj; dsimp only [q]; rw [if_neg hj]
    have h1m6 : 0 < 1 - 6 * p j := by linarith [hpj_lt j hj]
    calc (1 - 6 * p j) * min (p j / (1 - 6 * p j)) _
        ≤ (1 - 6 * p j) * (p j / (1 - 6 * p j)) := mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt h1m6)
      _ = p j := mul_div_cancel₀ _ (ne_of_gt h1m6)
  have hq_cap2 : ∀ j, j ≠ 0 → 2 * (1 - 2 * p0 - 2 * p j) * q j ≤ A * p j := by
    intro j hj; dsimp only [q]; rw [if_neg hj]
    have hden : 0 < 1 - 2 * p0 - 2 * p j := by linarith [hpj_lt j hj]
    calc 2 * (1 - 2 * p0 - 2 * p j) * min _ (p j / ((1 - 2 * p0) * (1 - 2 * p0 - 2 * p j)))
        ≤ 2 * (1 - 2 * p0 - 2 * p j) * (p j / ((1 - 2 * p0) * (1 - 2 * p0 - 2 * p j))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = A * p j := by
          dsimp only [A]; field_simp [ne_of_gt h1m2, ne_of_gt hden]
  have hg1 : 0 ≤ p0 / 2 + (∑ j : Fin 7, (1 - 3 * p j) * q j) - (4 - 9 * p0) / 4 * A := by
    have hp0_lo' : (43 / 250 : ℝ) ≤ p0 := by linarith
    have hlin := sum_tail_linear_ge p (fun j => (1 - 3 * p j) * q j) (10 * p0 + 158 / 100)
      (((4 - 9 * p0) / (2 * (1 - 2 * p0)) - p0 / 2 - (10 * p0 + 158 / 100) * (1 - p0)) / 6)
      hp_sum (by show (1 - 3 * p 0) * q 0 = 0; rw [hq0, mul_zero]) (fun j hj => by
        have hj' : j ≠ 0 := hj
        dsimp only [q]; rw [if_neg hj']
        have h1m3 : 0 ≤ 1 - 3 * p j := by linarith [hpj_lt j hj']
        rw [mul_min_of_nonneg _ _ h1m3]
        refine le_min ?_ ?_
        · have h := l6_cert_d6_g1_B1 hp0_lo' hp0_hi (hp j) (hpj_lt j hj')
          have hrw : (1 - 3 * p j) * (p j / (1 - 6 * p j)) = (1 - 3 * p j) * p j / (1 - 6 * p j) := by ring
          linarith
        · have h := l6_cert_d6_g1_B2 hp0_lo' hp0_hi (hp j) (hpj_lt j hj')
          have hrw : (1 - 3 * p j) * (p j / ((1 - 2 * p0) * (1 - 2 * p0 - 2 * p j))) =
              (1 - 3 * p j) * p j / ((1 - 2 * p0) * (1 - 2 * p0 - 2 * p j)) := by ring
          linarith)
    have hA_rew : (4 - 9 * p0) / 4 * A = (4 - 9 * p0) / (2 * (1 - 2 * p0)) := by dsimp only [A]; field_simp [ne_of_gt h1m2]; ring
    norm_num at hlin; linarith
  have hg2 : 0 ≤ (9 * (2 / 9 : ℝ) * (1 - p0) - 1) * A + (18 * (2 / 9 : ℝ) - 4) * (∑ j : Fin 7, q j) - 2 := by
    dsimp only [A]
    have hrew : (9 * (2 / 9 : ℝ) * (1 - p0) - 1) * (2 / (1 - 2 * p0)) = 2 := by
      calc (9 * (2 / 9 : ℝ) * (1 - p0) - 1) * (2 / (1 - 2 * p0))
          = (1 - 2 * p0) * (2 / (1 - 2 * p0)) := by ring
        _ = 2 := mul_div_cancel₀ 2 (ne_of_gt h1m2)
    linarith
  exact pin0_general_identity (d := 6) (by omega) p y hp hp_sum hcenter A q (2 / 9)
    (by positivity) (by show p 0 < 1; linarith) hq0 hq_nn hq_cap1 hq_cap2 hg1 hg2

/-- Lemma 6b (`d = 6`): Capped Pin-0 (`A = 2 / (1 - 2 p0)`) for `p 0 ∈ [1/6, 172/1000]`,
`p 1 < 1/6`, and `p 6 ≤ 4/100`. -/
lemma lemma6b_d6
    (p : Fin 7 → ℝ) (y : Fin 7 → Fin 6 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp0_lo : (1 / 6 : ℝ) ≤ p 0) (hp0_hi : p 0 ≤ (172 / 1000 : ℝ))
    (hp1_lt : p 1 < 1 / 6) (hp6_le : p 6 ≤ (4 / 100 : ℝ)) :
    ∃ J : Fin 3 → Fin 7,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (2 / 9 : ℝ) * ∑ i, p i * normSq (y i) := by
  let p0 := p 0
  have hpj_lt : ∀ j : Fin 7, j ≠ 0 → p j < 1 / 6 := by
    intro j hj
    have hj1 : (1 : Fin 7) ≤ j := Fin.le_iff_val_le_val.mpr (by
      have hne : j.1 ≠ 0 := by simpa using Fin.val_ne_of_ne hj
      change 1 ≤ j.1; omega)
    exact lt_of_le_of_lt (hsort 1 j hj1) hp1_lt
  have hsum7 : p 0 + p 1 + p 2 + p 3 + p 4 + p 5 + p 6 = 1 := by
    have h := hp_sum; rw [Fin.sum_univ_seven] at h; exact h
  have hp5_ge : (12 / 100 : ℝ) ≤ p 5 := by
    have h1 := hpj_lt 1 (by decide); have h2 := hpj_lt 2 (by decide)
    have h3 := hpj_lt 3 (by decide); have h4 := hpj_lt 4 (by decide)
    linarith
  let A : ℝ := 2 / (1 - 2 * p0)
  have h1m2 : 0 < 1 - 2 * p0 := by linarith
  let q : Fin 7 → ℝ := fun j =>
    if j = 0 then 0 else min (p j / (1 - 6 * p j)) (p j / ((1 - 2 * p0) * (1 - 2 * p0 - 2 * p j)))
  have hq0 : q 0 = 0 := by simp [q]
  have hq_nn : ∀ j, 0 ≤ q j := by
    intro j; dsimp only [q]; split_ifs with h
    · exact le_refl 0
    · refine le_min (div_nonneg (hp j) (by linarith [hpj_lt j h]))
        (div_nonneg (hp j) (mul_nonneg (le_of_lt h1m2) (by linarith [hpj_lt j h])))
  have hq_cap1 : ∀ j, j ≠ 0 → (1 - 6 * p j) * q j ≤ p j := by
    intro j hj; dsimp only [q]; rw [if_neg hj]
    have h1m6 : 0 < 1 - 6 * p j := by linarith [hpj_lt j hj]
    calc (1 - 6 * p j) * min (p j / (1 - 6 * p j)) _
        ≤ (1 - 6 * p j) * (p j / (1 - 6 * p j)) := mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt h1m6)
      _ = p j := mul_div_cancel₀ _ (ne_of_gt h1m6)
  have hq_cap2 : ∀ j, j ≠ 0 → 2 * (1 - 2 * p0 - 2 * p j) * q j ≤ A * p j := by
    intro j hj; dsimp only [q]; rw [if_neg hj]
    have hden : 0 < 1 - 2 * p0 - 2 * p j := by linarith [hpj_lt j hj]
    calc 2 * (1 - 2 * p0 - 2 * p j) * min _ (p j / ((1 - 2 * p0) * (1 - 2 * p0 - 2 * p j)))
        ≤ 2 * (1 - 2 * p0 - 2 * p j) * (p j / ((1 - 2 * p0) * (1 - 2 * p0 - 2 * p j))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = A * p j := by dsimp only [A]; field_simp [ne_of_gt h1m2, ne_of_gt hden]
  have hg1 : 0 ≤ p0 / 2 + (∑ j : Fin 7, (1 - 3 * p j) * q j) - (4 - 9 * p0) / 4 * A := by
    let b6 := (((4 - 9 * p0) / (2 * (1 - 2 * p0)) - p0 / 2) - (5 / 2 : ℝ) * (96 / 100 - p0) - 4 / 100) / 5
    have hmid : ∀ j : Fin 7, j ≠ 0 → (12 / 100 : ℝ) ≤ p j →
        (5 / 2 : ℝ) * p j + b6 ≤ (1 - 3 * p j) * q j := by
      intro j hj hlo_j; dsimp only [q]; rw [if_neg hj]
      have h1m3 : 0 ≤ 1 - 3 * p j := by linarith [hpj_lt j hj]
      rw [mul_min_of_nonneg _ _ h1m3]
      refine le_min ?_ ?_
      · have h := l6b_cert_B1 hp0_lo hp0_hi hlo_j (hpj_lt j hj)
        have hrw : (1 - 3 * p j) * (p j / (1 - 6 * p j)) = (1 - 3 * p j) * p j / (1 - 6 * p j) := by ring
        dsimp only [b6]; linarith
      · have h := l6b_cert_B2 hp0_lo hp0_hi hlo_j (hpj_lt j hj)
        have hrw : (1 - 3 * p j) * (p j / ((1 - 2 * p0) * (1 - 2 * p0 - 2 * p j))) =
            (1 - 3 * p j) * p j / ((1 - 2 * p0) * (1 - 2 * p0 - 2 * p j)) := by ring
        dsimp only [b6]; linarith
    have hlast : p 6 ≤ (1 - 3 * p 6) * q 6 := by
      dsimp only [q]; rw [if_neg (by decide : (6 : Fin 7) ≠ 0)]
      have h1m3 : 0 ≤ 1 - 3 * p 6 := by linarith
      rw [mul_min_of_nonneg _ _ h1m3]
      refine le_min ?_ ?_
      · have h1m6 : 0 < 1 - 6 * p 6 := by linarith
        have hrw : (1 - 3 * p 6) * (p 6 / (1 - 6 * p 6)) = (1 - 3 * p 6) * p 6 / (1 - 6 * p 6) := by ring
        rw [hrw, le_div_iff₀ h1m6]; nlinarith [hp 6]
      · have hden : 0 < (1 - 2 * p0) * (1 - 2 * p0 - 2 * p 6) := mul_pos h1m2 (by linarith)
        have hrw : (1 - 3 * p 6) * (p 6 / ((1 - 2 * p0) * (1 - 2 * p0 - 2 * p 6))) =
            (1 - 3 * p 6) * p 6 / ((1 - 2 * p0) * (1 - 2 * p0 - 2 * p 6)) := by ring
        have hdiff : (1 - 3 * p 6) - (1 - 2 * p0) * (1 - 2 * p0 - 2 * p 6) =
            4 * p0 * (1 - p0) - (1 + 4 * p0) * p 6 := by ring
        have hpos_d : 0 ≤ 4 * p0 * (1 - p0) - (1 + 4 * p0) * p 6 := by nlinarith
        rw [hrw, le_div_iff₀ hden]; nlinarith [hp 6]
    have h1 := hmid 1 (by decide) (le_trans hp5_ge (hsort 1 5 (by decide)))
    have h2 := hmid 2 (by decide) (le_trans hp5_ge (hsort 2 5 (by decide)))
    have h3 := hmid 3 (by decide) (le_trans hp5_ge (hsort 3 5 (by decide)))
    have h4 := hmid 4 (by decide) (le_trans hp5_ge (hsort 4 5 (by decide)))
    have h5 := hmid 5 (by decide) hp5_ge
    have hsum_q : ∑ j : Fin 7, (1 - 3 * p j) * q j =
        (1 - 3 * p 1) * q 1 + (1 - 3 * p 2) * q 2 + (1 - 3 * p 3) * q 3 +
        (1 - 3 * p 4) * q 4 + (1 - 3 * p 5) * q 5 + (1 - 3 * p 6) * q 6 := by
      rw [Fin.sum_univ_seven, hq0, mul_zero, zero_add]
    have hA_rew : (4 - 9 * p0) / 4 * A = (4 - 9 * p0) / (2 * (1 - 2 * p0)) := by dsimp only [A]; field_simp [ne_of_gt h1m2]; ring
    rw [hsum_q, hA_rew]; dsimp only [b6, p0] at *; linarith
  have hg2 : 0 ≤ (9 * (2 / 9 : ℝ) * (1 - p0) - 1) * A + (18 * (2 / 9 : ℝ) - 4) * (∑ j : Fin 7, q j) - 2 := by
    dsimp only [A]
    have hrew : (9 * (2 / 9 : ℝ) * (1 - p0) - 1) * (2 / (1 - 2 * p0)) = 2 := by
      calc (9 * (2 / 9 : ℝ) * (1 - p0) - 1) * (2 / (1 - 2 * p0))
          = (1 - 2 * p0) * (2 / (1 - 2 * p0)) := by ring
        _ = 2 := mul_div_cancel₀ 2 (ne_of_gt h1m2)
    linarith
  exact pin0_general_identity (d := 6) (by omega) p y hp hp_sum hcenter A q (2 / 9)
    (by positivity) (by show p 0 < 1; linarith) hq0 hq_nn hq_cap1 hq_cap2 hg1 hg2

/-- Reusable Lemma 6 fixed-`A` wrapper for `d ∈ {7, 8, 9}`. -/
lemma lemma6_fixed_A {d : ℕ} (hd : 7 ≤ d)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp0_hi : p ⟨0, by omega⟩ ≤ 5 / 18) (hp1_lt : p ⟨1, by omega⟩ < 1 / 6)
    (A ρ a1 a2 : ℝ) (hA_pos : 0 < A) (h18ρ : 0 < 18 * ρ - 4)
    (hB1_1 : ∀ x : ℝ, 0 ≤ x → x < 1 / 6 →
      a1 * x + ((4 - 9 * p ⟨0, by omega⟩) / 4 * A - p ⟨0, by omega⟩ / 2 - a1 * (1 - p ⟨0, by omega⟩)) / (d : ℝ) ≤
        (1 - 3 * x) * x / (1 - 6 * x))
    (hB2_1 : ∀ x : ℝ, 0 ≤ x → x < 1 / 6 →
      a1 * x + ((4 - 9 * p ⟨0, by omega⟩) / 4 * A - p ⟨0, by omega⟩ / 2 - a1 * (1 - p ⟨0, by omega⟩)) / (d : ℝ) ≤
        (1 - 3 * x) * A * x / (2 * (1 - 2 * p ⟨0, by omega⟩ - 2 * x)))
    (hB1_2 : ∀ x : ℝ, 0 ≤ x → x < 1 / 6 →
      a2 * x + ((2 - (9 * ρ * (1 - p ⟨0, by omega⟩) - 1) * A) / (18 * ρ - 4) - a2 * (1 - p ⟨0, by omega⟩)) / (d : ℝ) ≤
        x / (1 - 6 * x))
    (hB2_2 : ∀ x : ℝ, 0 ≤ x → x < 1 / 6 →
      a2 * x + ((2 - (9 * ρ * (1 - p ⟨0, by omega⟩) - 1) * A) / (18 * ρ - 4) - a2 * (1 - p ⟨0, by omega⟩)) / (d : ℝ) ≤
        A * x / (2 * (1 - 2 * p ⟨0, by omega⟩ - 2 * x))) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ ρ * ∑ i, p i * normSq (y i) := by
  let i0 : Fin (d + 1) := ⟨0, by omega⟩
  let p0 := p i0
  have hpj_lt : ∀ j : Fin (d + 1), j ≠ i0 → p j < 1 / 6 := by
    intro j hj
    have hj1 : (⟨1, by omega⟩ : Fin (d + 1)) ≤ j :=
      Fin.mk_le_mk.mpr (by have := Fin.val_ne_of_ne hj; dsimp only [i0] at this; omega)
    exact lt_of_le_of_lt (hsort ⟨1, by omega⟩ j hj1) hp1_lt
  let q : Fin (d + 1) → ℝ := fun j =>
    if j = i0 then 0 else min (p j / (1 - 6 * p j)) (A * p j / (2 * (1 - 2 * p0 - 2 * p j)))
  have hq0 : q i0 = 0 := by simp [q]
  have hq_nn : ∀ j, 0 ≤ q j := by
    intro j; dsimp only [q]; split_ifs with h
    · exact le_refl 0
    · refine le_min (div_nonneg (hp j) (by linarith [hpj_lt j h]))
        (div_nonneg (mul_nonneg (le_of_lt hA_pos) (hp j)) (by linarith [hpj_lt j h]))
  have hq_cap1 : ∀ j, j ≠ i0 → (1 - 6 * p j) * q j ≤ p j := by
    intro j hj; dsimp only [q]; rw [if_neg hj]
    have h1m6 : 0 < 1 - 6 * p j := by linarith [hpj_lt j hj]
    calc (1 - 6 * p j) * min (p j / (1 - 6 * p j)) _
        ≤ (1 - 6 * p j) * (p j / (1 - 6 * p j)) := mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt h1m6)
      _ = p j := mul_div_cancel₀ _ (ne_of_gt h1m6)
  have hq_cap2 : ∀ j, j ≠ i0 → 2 * (1 - 2 * p0 - 2 * p j) * q j ≤ A * p j := by
    intro j hj; dsimp only [q]; rw [if_neg hj]
    have hden : 0 < 2 * (1 - 2 * p0 - 2 * p j) := by linarith [hpj_lt j hj]
    calc 2 * (1 - 2 * p0 - 2 * p j) * min _ (A * p j / (2 * (1 - 2 * p0 - 2 * p j)))
        ≤ 2 * (1 - 2 * p0 - 2 * p j) * (A * p j / (2 * (1 - 2 * p0 - 2 * p j))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hden)
      _ = A * p j := mul_div_cancel₀ _ (ne_of_gt hden)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hg1 : 0 ≤ p0 / 2 + (∑ j : Fin (d + 1), (1 - 3 * p j) * q j) - (4 - 9 * p0) / 4 * A := by
    have hlin := sum_tail_linear_ge p (fun j => (1 - 3 * p j) * q j) a1
      (((4 - 9 * p0) / 4 * A - p0 / 2 - a1 * (1 - p0)) / (d : ℝ))
      hp_sum (by show (1 - 3 * p i0) * q i0 = 0; rw [hq0, mul_zero]) (fun j hj => by
        dsimp only [q]; rw [if_neg hj]
        have h1m3 : 0 ≤ 1 - 3 * p j := by linarith [hpj_lt j hj]
        rw [mul_min_of_nonneg _ _ h1m3]
        refine le_min ?_ ?_
        · have h := hB1_1 (p j) (hp j) (hpj_lt j hj)
          have hrw : (1 - 3 * p j) * (p j / (1 - 6 * p j)) = (1 - 3 * p j) * p j / (1 - 6 * p j) := by ring
          linarith
        · have h := hB2_1 (p j) (hp j) (hpj_lt j hj)
          have hrw : (1 - 3 * p j) * (A * p j / (2 * (1 - 2 * p0 - 2 * p j))) =
              (1 - 3 * p j) * A * p j / (2 * (1 - 2 * p0 - 2 * p j)) := by ring
          linarith)
    have hcancel : (d : ℝ) * (((4 - 9 * p0) / 4 * A - p0 / 2 - a1 * (1 - p0)) / (d : ℝ)) =
        (4 - 9 * p0) / 4 * A - p0 / 2 - a1 * (1 - p0) := mul_div_cancel₀ _ (ne_of_gt hd_pos)
    linarith
  have hg2 : 0 ≤ (9 * ρ * (1 - p0) - 1) * A + (18 * ρ - 4) * (∑ j : Fin (d + 1), q j) - 2 := by
    have hlin := sum_tail_linear_ge p q a2
      (((2 - (9 * ρ * (1 - p0) - 1) * A) / (18 * ρ - 4) - a2 * (1 - p0)) / (d : ℝ))
      hp_sum hq0 (fun j hj => by
        dsimp only [q]; rw [if_neg hj]
        exact le_min (hB1_2 (p j) (hp j) (hpj_lt j hj)) (hB2_2 (p j) (hp j) (hpj_lt j hj)))
    have hcancel : (d : ℝ) * (((2 - (9 * ρ * (1 - p0) - 1) * A) / (18 * ρ - 4) - a2 * (1 - p0)) / (d : ℝ)) =
        (2 - (9 * ρ * (1 - p0) - 1) * A) / (18 * ρ - 4) - a2 * (1 - p0) := mul_div_cancel₀ _ (ne_of_gt hd_pos)
    have hQ : (2 - (9 * ρ * (1 - p0) - 1) * A) / (18 * ρ - 4) ≤ ∑ j : Fin (d + 1), q j := by linarith
    rw [div_le_iff₀ h18ρ] at hQ; linarith
  exact pin0_general_identity (by omega) p y hp hp_sum hcenter A q ρ
    hA_pos (by linarith) hq0 hq_nn hq_cap1 hq_cap2 hg1 hg2

lemma lemma6_d7
    (p : Fin 8 → ℝ) (y : Fin 8 → Fin 7 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp0_lo : (162 / 1000 : ℝ) ≤ p 0) (hp0_hi : p 0 ≤ 5 / 18) (hp1_lt : p 1 < 1 / 6) :
    ∃ J : Fin 3 → Fin 8,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (5 / 21 : ℝ) * ∑ i, p i * normSq (y i) :=
  lemma6_fixed_A (d := 7) (le_refl 7) p y hp hp_sum hsort hcenter hp0_hi hp1_lt
    (10 * p 0 + 3 / 10) (5 / 21) (5 * p 0 + 69 / 100) 3 (by linarith) (by norm_num)
    (fun x hx0 hx1 => by simpa using l6_cert_d7_g1_B1 (by linarith : (81 / 500 : ℝ) ≤ p 0) hp0_hi hx0 hx1)
    (fun x hx0 hx1 => by simpa using l6_cert_d7_g1_B2 (by linarith : (81 / 500 : ℝ) ≤ p 0) hp0_hi hx0 hx1)
    (fun x hx0 hx1 => by simpa using l6_cert_d7_g2_B1 (by linarith : (81 / 500 : ℝ) ≤ p 0) hp0_hi hx0 hx1)
    (fun x hx0 hx1 => by simpa using l6_cert_d7_g2_B2 (by linarith : (81 / 500 : ℝ) ≤ p 0) hp0_hi hx0 hx1)

lemma lemma6_d8
    (p : Fin 9 → ℝ) (y : Fin 9 → Fin 8 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp0_lo : (158 / 1000 : ℝ) ≤ p 0) (hp0_hi : p 0 ≤ 5 / 18) (hp1_lt : p 1 < 1 / 6) :
    ∃ J : Fin 3 → Fin 9,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (1 / 4 : ℝ) * ∑ i, p i * normSq (y i) :=
  lemma6_fixed_A (d := 8) (by omega) p y hp hp_sum hsort hcenter hp0_hi hp1_lt
    (8 * p 0 + 1 / 4) (1 / 4) (3 * p 0 + 61 / 100) 2 (by linarith) (by norm_num)
    (fun x hx0 hx1 => by simpa using l6_cert_d8_g1_B1 (by linarith : (79 / 500 : ℝ) ≤ p 0) hp0_hi hx0 hx1)
    (fun x hx0 hx1 => by simpa using l6_cert_d8_g1_B2 (by linarith : (79 / 500 : ℝ) ≤ p 0) hp0_hi hx0 hx1)
    (fun x hx0 hx1 => by simpa using l6_cert_d8_g2_B1 (by linarith : (79 / 500 : ℝ) ≤ p 0) hp0_hi hx0 hx1)
    (fun x hx0 hx1 => by simpa using l6_cert_d8_g2_B2 (by linarith : (79 / 500 : ℝ) ≤ p 0) hp0_hi hx0 hx1)

lemma lemma6_d9
    (p : Fin 10 → ℝ) (y : Fin 10 → Fin 9 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp0_lo : (156 / 1000 : ℝ) ≤ p 0) (hp0_hi : p 0 ≤ 5 / 18) (hp1_lt : p 1 < 1 / 6) :
    ∃ J : Fin 3 → Fin 10,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (7 / 27 : ℝ) * ∑ i, p i * normSq (y i) :=
  lemma6_fixed_A (d := 9) (by omega) p y hp hp_sum hsort hcenter hp0_hi hp1_lt
    (7 * p 0 + 1 / 4) (7 / 27) (3 * p 0 + 48 / 100) (9 / 5) (by linarith) (by norm_num)
    (fun x hx0 hx1 => by simpa using l6_cert_d9_g1_B1 (by linarith : (39 / 250 : ℝ) ≤ p 0) hp0_hi hx0 hx1)
    (fun x hx0 hx1 => by simpa using l6_cert_d9_g1_B2 (by linarith : (39 / 250 : ℝ) ≤ p 0) hp0_hi hx0 hx1)
    (fun x hx0 hx1 => by simpa using l6_cert_d9_g2_B1 (by linarith : (39 / 250 : ℝ) ≤ p 0) hp0_hi hx0 hx1)
    (fun x hx0 hx1 => by simpa using l6_cert_d9_g2_B2 (by linarith : (39 / 250 : ℝ) ≤ p 0) hp0_hi hx0 hx1)


/-! ### Wave 2B: Universal Pair-Marginal Theorem & Lemma 7 (Exact d = 6 Johnson Inverse) -/

/-- Exact 1D coordinate identity for any symmetric pair-marginal triple weighting `W3`. -/
lemma pair_marginal_coord_identity {d : ℕ}
    (p z q : Fin (d + 1) → ℝ)
    (W3 : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℝ)
    (hp_sum : ∑ i, p i = 1) (hcenter : ∑ i, p i * z i = 0)
    (hp_lt : ∀ i, p i < 4 / 9)
    (hW3_sym12 : ∀ i j k, W3 j i k = W3 i j k)
    (hW3_sym23 : ∀ i j k, W3 i k j = W3 i j k)
    (hW3_pm : ∀ i j, i ≠ j → ∑ k ∈ (Finset.univ.erase i).erase j, W3 i j k = q i * p j + q j * p i) :
    let f : Fin (d + 1) → ℝ := fun i => (p i - (1 - 6 * p i) * q i) / (2 * (4 - 9 * p i))
    let Φ : Fin (d + 1) → ℝ := fun i => (p i + 3 * (1 - p i) * q i) / (4 - 9 * p i)
    (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
      (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k / 6 else 0) * ((z i + z j + z k) / 3) ^ 2) +
    (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      (if i ≠ j then f i * p j else 0) * ((2 * z i + z j) / 3) ^ 2) =
    (((∑ i, Φ i) + 1) / 18) * ∑ i, p i * (z i) ^ 2 := by
  intro f Φ
  have h4m9 : ∀ i, 4 - 9 * p i ≠ 0 := fun i => by linarith [hp_lt i]
  have h4m9r : ∀ i, 4 - p i * 9 ≠ 0 := fun i => by linarith [hp_lt i]
  have hq2f : ∀ i, q i + 2 * f i = Φ i := fun i => by
    dsimp only [f, Φ]; field_simp [h4m9 i, h4m9r i]; ring
  let Q : ℝ := ∑ i, q i
  let F : ℝ := ∑ i, f i
  let SΦ : ℝ := ∑ i, Φ i
  have hSΦ : SΦ = Q + 2 * F := by
    dsimp only [SΦ, Q, F]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (hq2f i).symm)
  -- Helper: sum of `W3 i j k` over distinct `(i, j, k)` with a function of `(i, j)`
  have hW3_sum_k : ∀ i j : Fin (d + 1), i ≠ j →
      ∑ k : Fin (d + 1), (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) = q i * p j + q j * p i := by
    intro i j hij
    have hfilt : Finset.univ.filter (fun k : Fin (d + 1) => i ≠ j ∧ i ≠ k ∧ j ≠ k) =
        (Finset.univ.erase i).erase j := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; exact ⟨fun ⟨_, h1, h2⟩ => ⟨h2.symm, h1.symm⟩, fun ⟨h2, h1⟩ => ⟨hij, h1.symm, h2.symm⟩⟩
    rw [← Finset.sum_filter, hfilt, hW3_pm i j hij]
  -- Expand distinct-triple term into diagonal + cross via symmetry of W3
  have h3_diag_sym :
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * (z i ^ 2 + z j ^ 2 + z k ^ 2)) =
      3 * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * z i ^ 2 := by
    have hA : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * z j ^ 2 =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * z i ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_)))
      by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · have h' : j ≠ i ∧ j ≠ k ∧ i ≠ k := ⟨h.1.symm, h.2.2, h.2.1⟩
        rw [if_pos h', if_pos h, hW3_sym12]
      · have h' : ¬ (j ≠ i ∧ j ≠ k ∧ i ≠ k) := fun ⟨a, b, c⟩ => h ⟨a.symm, c, b⟩
        rw [if_neg h', if_neg h]
    have hB : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * z k ^ 2 =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * z j ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
      by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · have h' : i ≠ k ∧ i ≠ j ∧ k ≠ j := ⟨h.2.1, h.1, h.2.2.symm⟩
        rw [if_pos h', if_pos h, hW3_sym23]
      · have h' : ¬ (i ≠ k ∧ i ≠ j ∧ k ≠ j) := fun ⟨a, b, c⟩ => h ⟨b, a, c.symm⟩
        rw [if_neg h', if_neg h]
    simp_rw [mul_add, Finset.sum_add_distrib]
    linarith only [hA, hB]
  have h3_cross_sym :
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * (z i * z j + z i * z k + z j * z k)) =
      3 * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * (z i * z j) := by
    have hA : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * (z i * z k) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * (z i * z j) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
      by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · have h' : i ≠ k ∧ i ≠ j ∧ k ≠ j := ⟨h.2.1, h.1, h.2.2.symm⟩
        rw [if_pos h', if_pos h, hW3_sym23]
      · have h' : ¬ (i ≠ k ∧ i ≠ j ∧ k ≠ j) := fun ⟨a, b, c⟩ => h ⟨b, a, c.symm⟩
        rw [if_neg h', if_neg h]
    have hB : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * (z j * z k) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * (z i * z k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_)))
      by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · have h' : j ≠ i ∧ j ≠ k ∧ i ≠ k := ⟨h.1.symm, h.2.2, h.2.1⟩
        rw [if_pos h', if_pos h, hW3_sym12]
      · have h' : ¬ (j ≠ i ∧ j ≠ k ∧ i ≠ k) := fun ⟨a, b, c⟩ => h ⟨a.symm, c, b⟩
        rw [if_neg h', if_neg h]
    simp_rw [mul_add, Finset.sum_add_distrib]
    linarith only [hA, hB]
  -- Reduce the distinct-triple sum to pair sums via hW3_sum_k
  have h3_diag_val :
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * z i ^ 2) =
      ∑ i : Fin (d + 1), (q i * (1 - p i) + p i * (Q - q i)) * z i ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hinner : ∀ j : Fin (d + 1),
        ∑ k : Fin (d + 1), (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * z i ^ 2 =
        (if i ≠ j then q i * p j + q j * p i else 0) * z i ^ 2 := by
      intro j; rw [← Finset.sum_mul]
      by_cases hij : i ≠ j
      · rw [if_pos hij, hW3_sum_k i j hij]
      · simp [hij]
    rw [Finset.sum_congr rfl (fun j _ => hinner j), ← Finset.sum_mul]
    congr 1
    have hsp := Finset.add_sum_erase Finset.univ (fun j => q i * p j + q j * p i) (Finset.mem_univ i)
    have hfilt : Finset.univ.filter (fun j : Fin (d + 1) => i ≠ j) = Finset.univ.erase i := by
      ext j; simp [ne_comm]
    rw [← Finset.sum_filter, hfilt]
    have htot : ∑ j : Fin (d + 1), (q i * p j + q j * p i) = q i * 1 + Q * p i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp_sum]
    linarith only [hsp, htot]
  have h3_cross_val :
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * (z i * z j)) =
      2 * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (if i ≠ j then q i * p j else (0 : ℝ)) * (z i * z j) := by
    have hstep : ∀ i j : Fin (d + 1),
        ∑ k : Fin (d + 1), (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * (z i * z j) =
        (if i ≠ j then q i * p j else (0 : ℝ)) * (z i * z j) +
        (if i ≠ j then q j * p i else (0 : ℝ)) * (z i * z j) := by
      intro i j; rw [← Finset.sum_mul]
      by_cases hij : i ≠ j
      · rw [if_pos hij, if_pos hij, hW3_sum_k i j hij]; ring
      · simp [hij]
    simp_rw [hstep, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (if i ≠ j then q j * p i else (0 : ℝ)) * (z i * z j)) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (if i ≠ j then q i * p j else (0 : ℝ)) * (z i * z j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      by_cases hij : i ≠ j
      · rw [if_pos hij, if_pos hij.symm]; ring
      · have hij' : ¬ j ≠ i := fun h => hij h.symm
        rw [if_neg hij, if_neg hij']; ring
    linarith only [hswap]
  have hterm3 :
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k / 6 else 0) * ((z i + z j + z k) / 3) ^ 2) =
      (1 / 18 : ℝ) * (∑ i, (q i * (1 - p i) + p i * (Q - q i)) * z i ^ 2) +
      (2 / 9 : ℝ) * (∑ i, ∑ j, (if i ≠ j then q i * p j else (0 : ℝ)) * (z i * z j)) := by
    have hrew : ∀ i j k : Fin (d + 1),
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k / 6 else 0) * ((z i + z j + z k) / 3) ^ 2 =
        (1 / 54 : ℝ) * ((if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * (z i ^ 2 + z j ^ 2 + z k ^ 2)) +
        (1 / 27 : ℝ) * ((if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else (0 : ℝ)) * (z i * z j + z i * z k + z j * z k)) := by
      intro i j k; split_ifs <;> ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h3_diag_sym, h3_cross_sym, h3_diag_val, h3_cross_val]; ring
  -- Expand 2+1 term
  have hterm21 :
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (if i ≠ j then f i * p j else 0) * ((2 * z i + z j) / 3) ^ 2) =
      (1 / 9 : ℝ) * (∑ i, (4 * f i * (1 - p i) + p i * (F - f i)) * z i ^ 2) +
      (4 / 9 : ℝ) * (∑ i, ∑ j, (if i ≠ j then f i * p j else (0 : ℝ)) * (z i * z j)) := by
    have hrew : ∀ i j : Fin (d + 1),
        (if i ≠ j then f i * p j else 0) * ((2 * z i + z j) / 3) ^ 2 =
        (4 / 9 : ℝ) * ((if i ≠ j then f i * p j else (0 : ℝ)) * z i ^ 2) +
        (1 / 9 : ℝ) * ((if i ≠ j then f i * p j else (0 : ℝ)) * z j ^ 2) +
        (4 / 9 : ℝ) * ((if i ≠ j then f i * p j else (0 : ℝ)) * (z i * z j)) := by
      intro i j; split_ifs <;> ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (if i ≠ j then f i * p j else (0 : ℝ)) * z i ^ 2 =
        ∑ i, f i * (1 - p i) * z i ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_mul]
      have hsp := Finset.add_sum_erase Finset.univ (fun j => f i * p j) (Finset.mem_univ i)
      have hfilt : Finset.univ.filter (fun j : Fin (d + 1) => i ≠ j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [← Finset.sum_filter, hfilt]
      have htot : ∑ j : Fin (d + 1), f i * p j = f i := by rw [← Finset.mul_sum, hp_sum, mul_one]
      have : ∑ j ∈ Finset.univ.erase i, f i * p j = f i * (1 - p i) := by linarith only [hsp, htot]
      rw [this]
    have hB : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (if i ≠ j then f i * p j else (0 : ℝ)) * z j ^ 2 =
        ∑ j, p j * (F - f j) * z j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.sum_mul]
      have hsp := Finset.add_sum_erase Finset.univ (fun i => f i * p j) (Finset.mem_univ j)
      have hfilt : Finset.univ.filter (fun i : Fin (d + 1) => i ≠ j) = Finset.univ.erase j := by
        ext i; simp
      rw [← Finset.sum_filter, hfilt]
      have htot : ∑ i : Fin (d + 1), f i * p j = F * p j := by rw [← Finset.sum_mul]
      have : ∑ i ∈ Finset.univ.erase j, f i * p j = p j * (F - f j) := by linarith only [hsp, htot]
      rw [this]
    rw [hA, hB]
    have hcomb : (4 / 9 : ℝ) * ∑ i, f i * (1 - p i) * z i ^ 2 + (1 / 9 : ℝ) * ∑ j, p j * (F - f j) * z j ^ 2 =
        (1 / 9 : ℝ) * ∑ i, (4 * f i * (1 - p i) + p i * (F - f i)) * z i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    linarith only [hcomb]
  -- Cross term cancellation via hcenter
  have hcross_cancel :
      (2 / 9 : ℝ) * (∑ i, ∑ j, (if i ≠ j then q i * p j else (0 : ℝ)) * (z i * z j)) +
      (4 / 9 : ℝ) * (∑ i, ∑ j, (if i ≠ j then f i * p j else (0 : ℝ)) * (z i * z j)) =
      -(2 / 9 : ℝ) * ∑ i, Φ i * p i * z i ^ 2 := by
    have hmerge : (2 / 9 : ℝ) * (∑ i, ∑ j, (if i ≠ j then q i * p j else (0 : ℝ)) * (z i * z j)) +
        (4 / 9 : ℝ) * (∑ i, ∑ j, (if i ≠ j then f i * p j else (0 : ℝ)) * (z i * z j)) =
        (2 / 9 : ℝ) * ∑ i, ∑ j, (if i ≠ j then Φ i * p j else (0 : ℝ)) * (z i * z j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs
      · rw [← hq2f i]; ring
      · ring
    rw [hmerge]
    have hinner : ∀ i : Fin (d + 1),
        ∑ j : Fin (d + 1), (if i ≠ j then Φ i * p j else (0 : ℝ)) * (z i * z j) = -(Φ i * p i * z i ^ 2) := by
      intro i
      have hfilt : Finset.univ.filter (fun j : Fin (d + 1) => i ≠ j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      have hpt : ∀ j : Fin (d + 1),
          (if i ≠ j then Φ i * p j else (0 : ℝ)) * (z i * z j) =
          if i ≠ j then Φ i * z i * (p j * z j) else 0 := fun j => by split_ifs <;> ring
      simp_rw [hpt]; rw [← Finset.sum_filter, hfilt, ← Finset.mul_sum]
      have hsp := Finset.add_sum_erase Finset.univ (fun j => p j * z j) (Finset.mem_univ i)
      have hrem : ∑ j ∈ Finset.univ.erase i, p j * z j = -(p i * z i) := by linarith only [hsp, hcenter]
      rw [hrem]; ring
    simp_rw [hinner, Finset.sum_neg_distrib]; ring
  rw [hterm3, hterm21]
  have hsum_all :
      (1 / 18 : ℝ) * (∑ i, (q i * (1 - p i) + p i * (Q - q i)) * z i ^ 2) +
      (1 / 9 : ℝ) * (∑ i, (4 * f i * (1 - p i) + p i * (F - f i)) * z i ^ 2) +
      -(2 / 9 : ℝ) * ∑ i, Φ i * p i * z i ^ 2 =
      ((SΦ + 1) / 18) * ∑ i, p i * z i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hF : F = (SΦ - Q) / 2 := by linarith only [hSΦ]
    rw [hF]; dsimp only [f, Φ]; field_simp [h4m9 i, h4m9r i]; ring
  linarith only [hcross_cancel, hsum_all]


end MathStudio.PS1D_ColumnN3_Exact
