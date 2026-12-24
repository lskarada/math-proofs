import MathStudio.Solutions.PS1D_Part2

open BigOperators Finset

namespace MathStudio.PS1D_ColumnN3_Exact

/-- Universal pair-marginal dual theorem for all `d ≥ 6`:
any symmetric nonnegative triple weighting `W3` with pair marginal `q_i p_j + q_j p_i`
satisfying `(1 - 6 p_i) q_i ≤ p_i` and `∑ Φ_i ≥ (d + 1) / (d - 5)` yields ratio `(d - 2) / (3 d)`. -/
lemma pair_marginal_general_identity {d : ℕ} (hd : 6 ≤ d)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ) (q : Fin (d + 1) → ℝ)
    (W3 : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp_lt : ∀ i, p i < 4 / 9)
    (hq_cap : ∀ i, (1 - 6 * p i) * q i ≤ p i)
    (hW3_sym12 : ∀ i j k, W3 j i k = W3 i j k)
    (hW3_sym23 : ∀ i j k, W3 i k j = W3 i j k)
    (hW3_nn : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 ≤ W3 i j k)
    (hW3_pm : ∀ i j, i ≠ j → ∑ k ∈ (Finset.univ.erase i).erase j, W3 i j k = q i * p j + q j * p i)
    (hPhi_sum : ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) - 6) ≤
      ∑ i, (p i + 3 * (1 - p i) * q i) / (4 - 9 * p i)) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤
        (((d : ℝ) - 2) / (3 * (d : ℝ))) * ∑ i, p i * normSq (y i) := by
  let f : Fin (d + 1) → ℝ := fun i => (p i - (1 - 6 * p i) * q i) / (2 * (4 - 9 * p i))
  let Φ : Fin (d + 1) → ℝ := fun i => (p i + 3 * (1 - p i) * q i) / (4 - 9 * p i)
  have h4m9_pos : ∀ i, 0 < 4 - 9 * p i := fun i => by linarith [hp_lt i]
  have hf_nn : ∀ i, 0 ≤ f i := fun i =>
    div_nonneg (by linarith [hq_cap i]) (by linarith [h4m9_pos i])
  let W : (Fin (d + 1) × Fin (d + 1) × Fin (d + 1)) ⊕ (Fin (d + 1) × Fin (d + 1)) → ℝ := fun o =>
    match o with
    | Sum.inl (i, j, k) => if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k / 6 else 0
    | Sum.inr (i, j) => if i ≠ j then f i * p j else 0
  let trip : (Fin (d + 1) × Fin (d + 1) × Fin (d + 1)) ⊕ (Fin (d + 1) × Fin (d + 1)) →
      Fin (d + 1) × Fin (d + 1) × Fin (d + 1) := fun o =>
    match o with
    | Sum.inl (i, j, k) => (i, j, k)
    | Sum.inr (i, j) => (i, i, j)
  have hW_nn : ∀ o, 0 ≤ W o := by
    intro o; rcases o with ⟨i, j, k⟩ | ⟨i, j⟩
    · dsimp only [W]; split_ifs with h
      · exact div_nonneg (hW3_nn i j k h.1 h.2.1 h.2.2) (by norm_num)
      · exact le_refl 0
    · dsimp only [W]; split_ifs with h
      · exact mul_nonneg (hf_nn i) (hp j)
      · exact le_refl 0
  let SΦ : ℝ := ∑ i, Φ i
  have hZ : ∑ o, W o = (5 * SΦ + 1) / 18 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    dsimp only [W]
    have hZ3 : (∑ i : Fin (d + 1), ∑ x : Fin (d + 1) × Fin (d + 1),
          if i ≠ x.1 ∧ i ≠ x.2 ∧ x.1 ≠ x.2 then W3 i x.1 x.2 / 6 else 0) =
        ∑ i, q i * (1 - p i) / 3 := by
      have h1 : ∀ i : Fin (d + 1),
          ∑ x : Fin (d + 1) × Fin (d + 1), (if i ≠ x.1 ∧ i ≠ x.2 ∧ x.1 ≠ x.2 then W3 i x.1 x.2 / 6 else (0 : ℝ)) =
          (1 / 6 : ℝ) * ∑ j : Fin (d + 1), (if i ≠ j then q i * p j + q j * p i else 0) := by
        intro i; rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hrew : ∀ k : Fin (d + 1),
            (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k / 6 else (0 : ℝ)) =
            (1 / 6 : ℝ) * (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k else 0) := fun k => by split_ifs <;> ring
        simp_rw [hrew, ← Finset.mul_sum]
        congr 1
        by_cases hij : i ≠ j
        · have hfilt : Finset.univ.filter (fun k : Fin (d + 1) => i ≠ j ∧ i ≠ k ∧ j ≠ k) =
              (Finset.univ.erase i).erase j := by ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; exact ⟨fun ⟨_, h1, h2⟩ => ⟨h2.symm, h1.symm⟩, fun ⟨h2, h1⟩ => ⟨hij, h1.symm, h2.symm⟩⟩
          rw [if_pos hij, ← Finset.sum_filter, hfilt, hW3_pm i j hij]
        · simp [hij]
      rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.mul_sum]
      have hpair : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (if i ≠ j then q i * p j + q j * p i else (0 : ℝ)) =
          2 * ∑ i, q i * (1 - p i) := by
        have hsp : ∀ i j : Fin (d + 1),
            (if i ≠ j then q i * p j + q j * p i else (0 : ℝ)) =
            (if i ≠ j then q i * p j else 0) + (if i ≠ j then q j * p i else 0) := fun i j => by split_ifs <;> ring
        simp_rw [hsp, Finset.sum_add_distrib]
        have hswap : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), if i ≠ j then q j * p i else (0 : ℝ)) =
            ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), if i ≠ j then q i * p j else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          by_cases hij : i ≠ j
          · rw [if_pos hij, if_pos hij.symm]
          · have hij' : ¬ j ≠ i := fun h => hij h.symm
            rw [if_neg hij, if_neg hij']
        have hsingle : ∀ i : Fin (d + 1), ∑ j : Fin (d + 1), (if i ≠ j then q i * p j else (0 : ℝ)) = q i * (1 - p i) := by
          intro i
          have hfilt : Finset.univ.filter (fun j : Fin (d + 1) => i ≠ j) = Finset.univ.erase i := by
            ext j; simp [ne_comm]
          rw [← Finset.sum_filter, hfilt]
          have hadd := Finset.add_sum_erase Finset.univ (fun j => q i * p j) (Finset.mem_univ i)
          have htot : ∑ j : Fin (d + 1), q i * p j = q i := by rw [← Finset.mul_sum, hp_sum, mul_one]
          linarith only [hadd, htot]
        rw [hswap]; simp_rw [hsingle]; ring
      rw [hpair, ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hZ21 : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), if i ≠ j then f i * p j else (0 : ℝ)) =
        ∑ i, f i * (1 - p i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hfilt : Finset.univ.filter (fun j : Fin (d + 1) => i ≠ j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [← Finset.sum_filter, hfilt]
      have hadd := Finset.add_sum_erase Finset.univ (fun j => f i * p j) (Finset.mem_univ i)
      have htot : ∑ j : Fin (d + 1), f i * p j = f i := by rw [← Finset.mul_sum, hp_sum, mul_one]
      linarith only [hadd, htot]
    rw [hZ3, hZ21, ← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin (d + 1), q i * (1 - p i) / 3 + f i * (1 - p i) = (5 * Φ i + p i) / 18 := by
      intro i; dsimp only [f, Φ]; have h4r : 4 - p i * 9 ≠ 0 := by linarith [hp_lt i]
      field_simp [ne_of_gt (h4m9_pos i), h4r]; ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    have hsum_div18 : ∑ i : Fin (d + 1), (5 * Φ i + p i) / 18 = (5 * SΦ + 1) / 18 := by
      have hrew : ∀ i : Fin (d + 1), (5 * Φ i + p i) / 18 = (1 / 18 : ℝ) * (5 * Φ i + p i) := fun _ => by ring
      rw [Finset.sum_congr rfl (fun i _ => hrew i), ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp_sum]; dsimp only [SΦ]; ring
    exact hsum_div18
  have hSΦ_pos : 0 < SΦ := by
    have hm_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) - 6 := by
      have : (7 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 7 ≤ d + 1)
      linarith
    have h1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) - 6) := by positivity
    exact lt_of_lt_of_le h1 hPhi_sum
  have hZ_pos : 0 < ∑ o, W o := by rw [hZ]; linarith
  have havg : ∑ o, W o * normSq3 y (trip o).1 (trip o).2.1 (trip o).2.2 ≤
      (∑ o, W o) * ((((d : ℝ) - 2) / (3 * (d : ℝ))) * ∑ i, p i * normSq (y i)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    dsimp only [W, trip, normSq3, normSq]
    have hL1 : (∑ i : Fin (d + 1), ∑ x : Fin (d + 1) × Fin (d + 1),
          (if i ≠ x.1 ∧ i ≠ x.2 ∧ x.1 ≠ x.2 then W3 i x.1 x.2 / 6 else 0) *
            ∑ c : Fin d, ((y i c + y x.1 c + y x.2 c) / 3) ^ 2) =
        ∑ c : Fin d, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k / 6 else 0) * ((y i c + y j c + y k c) / 3) ^ 2 := by
      have h1 : ∀ i : Fin (d + 1),
          ∑ x : Fin (d + 1) × Fin (d + 1),
            (if i ≠ x.1 ∧ i ≠ x.2 ∧ x.1 ≠ x.2 then W3 i x.1 x.2 / 6 else 0) *
              ∑ c : Fin d, ((y i c + y x.1 c + y x.2 c) / 3) ^ 2 =
          ∑ c : Fin d, ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
            (if i ≠ j ∧ i ≠ k ∧ j ≠ k then W3 i j k / 6 else 0) * ((y i c + y j c + y k c) / 3) ^ 2 := by
        intro i; rw [Fintype.sum_prod_type]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun j _ => Finset.sum_comm), Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
    have hL2 : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (if i ≠ j then f i * p j else 0) * ∑ c : Fin d, ((y i c + y i c + y j c) / 3) ^ 2) =
        ∑ c : Fin d, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (if i ≠ j then f i * p j else 0) * ((2 * y i c + y j c) / 3) ^ 2 := by
      have h1 : ∀ i : Fin (d + 1),
          ∑ j : Fin (d + 1), (if i ≠ j then f i * p j else 0) * ∑ c : Fin d, ((y i c + y i c + y j c) / 3) ^ 2 =
          ∑ c : Fin d, ∑ j : Fin (d + 1), (if i ≠ j then f i * p j else 0) * ((2 * y i c + y j c) / 3) ^ 2 := by
        intro i
        have h2 : ∀ j : Fin (d + 1),
            (if i ≠ j then f i * p j else 0) * ∑ c : Fin d, ((y i c + y i c + y j c) / 3) ^ 2 =
            ∑ c : Fin d, (if i ≠ j then f i * p j else 0) * ((2 * y i c + y j c) / 3) ^ 2 := by
          intro j; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c _ => by ring)
        rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
    rw [hL1, hL2, ← Finset.sum_add_distrib]
    have hsum_c := Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) =>
      pair_marginal_coord_identity p (fun i => y i c) q W3 hp_sum (hcenter c) hp_lt hW3_sym12 hW3_sym23 hW3_pm)
    rw [hsum_c, ← Finset.mul_sum]
    have hV_eq : ∑ c : Fin d, ∑ i : Fin (d + 1), p i * (y i c) ^ 2 =
        ∑ i : Fin (d + 1), p i * ∑ c : Fin d, (y i c) ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
    rw [hV_eq, hZ]
    have hV_nn : 0 ≤ ∑ i : Fin (d + 1), p i * ∑ c : Fin d, (y i c) ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _)))
    have hcoeff : (SΦ + 1) / 18 ≤ ((5 * SΦ + 1) / 18) * (((d : ℝ) - 2) / (3 * (d : ℝ))) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hm6_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) - 6 := by
        have : (7 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 7 ≤ d + 1)
        linarith
      have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
      rw [hcast, div_le_iff₀ (by linarith : (0 : ℝ) < (d : ℝ) + 1 - 6)] at hPhi_sum
      have hgoal : ((5 * SΦ + 1) / 18) * (((d : ℝ) - 2) / (3 * (d : ℝ))) - (SΦ + 1) / 18 =
          (((d : ℝ) - 5) * SΦ - ((d : ℝ) + 1)) / (27 * (d : ℝ)) := by
        field_simp [ne_of_gt hd_pos]; ring
      have hnum : 0 ≤ ((d : ℝ) - 5) * SΦ - ((d : ℝ) + 1) := by linarith only [hPhi_sum]
      have hdiff_nn : 0 ≤ ((5 * SΦ + 1) / 18) * (((d : ℝ) - 2) / (3 * (d : ℝ))) - (SΦ + 1) / 18 := by
        rw [hgoal]; exact div_nonneg hnum (by positivity)
      linarith only [hdiff_nn]
    calc (SΦ + 1) / 18 * ∑ i, p i * ∑ c, (y i c) ^ 2
        ≤ ((5 * SΦ + 1) / 18 * (((d : ℝ) - 2) / (3 * (d : ℝ)))) * ∑ i, p i * ∑ c, (y i c) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff hV_nn
      _ = (5 * SΦ + 1) / 18 * ((((d : ℝ) - 2) / (3 * (d : ℝ))) * ∑ i, p i * ∑ c, (y i c) ^ 2) := by ring
  exact exists_fin3_of_weighted_triples y W trip hW_nn hZ_pos havg

/-- Piecewise `q̃` for `d = 6` (`m = 7`) in the exact Johnson inverse (Lemma 7). -/
noncomputable def qt6 (x : ℝ) : ℝ :=
  if x ≤ 1 / 7 then x / (1 - 6 * x) else (83 * x - 147 * x ^ 2 - 8) / (1 - x)

lemma qt6_cap {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 4 / 9) :
    (1 - 6 * x) * qt6 x ≤ x := by
  unfold qt6; split_ifs with h
  · have h16 : 0 < 1 - 6 * x := by linarith
    have : (1 - 6 * x) * (x / (1 - 6 * x)) = x := mul_div_cancel₀ x (ne_of_gt h16)
    linarith
  · have h1x : 0 < 1 - x := by linarith
    have h49 : 0 < 4 - 9 * x := by linarith
    have hid : x - (1 - 6 * x) * ((83 * x - 147 * x ^ 2 - 8) / (1 - x)) =
        2 * (4 - 9 * x) * (7 * x - 1) ^ 2 / (1 - x) := by field_simp [ne_of_gt h1x]; ring
    have hnn : 0 ≤ 2 * (4 - 9 * x) * (7 * x - 1) ^ 2 / (1 - x) := by positivity
    linarith

lemma qt6_phi_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 4 / 9) :
    1 + 49 * (x - 1 / 7) ≤ (x + 3 * (1 - x) * qt6 x) / (4 - 9 * x) := by
  have h49 : 0 < 4 - 9 * x := by linarith
  unfold qt6; split_ifs with h
  · have h16 : 0 < 1 - 6 * x := by linarith
    have hid : (x + 3 * (1 - x) * (x / (1 - 6 * x))) / (4 - 9 * x) - (1 + 49 * (x - 1 / 7)) =
        6 * (7 * x - 1) ^ 2 / (1 - 6 * x) := by
      have h4r : 4 - x * 9 ≠ 0 := by linarith
      have h16r : 1 - x * 6 ≠ 0 := by linarith
      field_simp [ne_of_gt h49, ne_of_gt h16, h4r, h16r]; ring
    have hnn : 0 ≤ 6 * (7 * x - 1) ^ 2 / (1 - 6 * x) := by positivity
    linarith
  · have h1x : 0 < 1 - x := by linarith
    have hid : (x + 3 * (1 - x) * ((83 * x - 147 * x ^ 2 - 8) / (1 - x))) / (4 - 9 * x) =
        1 + 49 * (x - 1 / 7) := by
      have h4r : 4 - x * 9 ≠ 0 := by linarith
      field_simp [ne_of_gt h49, ne_of_gt h1x, h4r]; ring
    linarith

/-- Core exact Johnson inverse for `d = 6` (`m = 7`): reduces `d = 6` to proving `W3_6 ≥ 0` on distinct triples. -/
lemma lemma7_d6_johnson_core
    (p : Fin 7 → ℝ) (y : Fin 7 → Fin 6 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp_lt : ∀ i, p i < 4 / 9)
    (hW3_nn : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
      let s := p i + p j + p k
      let S : Finset (Fin 7) := {i, j, k}
      0 ≤ (∑ a ∈ S, qt6 (p a) * (15 * s - 12 * p a - 3)) -
          (∑ r ∈ Finset.univ \ S, qt6 (p r) * (5 * s + 2 * p r - 2))) :
    ∃ J : Fin 3 → Fin 7,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (2 / 9 : ℝ) * ∑ i, p i * normSq (y i) := by
  let q : Fin 7 → ℝ := fun i => qt6 (p i)
  let Q : ℝ := ∑ i : Fin 7, q i
  let Pq : ℝ := ∑ i : Fin 7, p i * q i
  let W3 : Fin 7 → Fin 7 → Fin 7 → ℝ := fun i j k =>
    let s := p i + p j + p k
    (5 * (q i * (4 * s - 2 * p i - 1) + q j * (4 * s - 2 * p j - 1) + q k * (4 * s - 2 * p k - 1)) +
      (2 - 5 * s) * Q - 2 * Pq) / 60
  have hW3_sym12 : ∀ i j k, W3 j i k = W3 i j k := fun i j k => by dsimp only [W3]; ring
  have hW3_sym23 : ∀ i j k, W3 i k j = W3 i j k := fun i j k => by dsimp only [W3]; ring
  have hW3_eq_split : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
      let s := p i + p j + p k
      let S : Finset (Fin 7) := {i, j, k}
      60 * W3 i j k = (∑ a ∈ S, qt6 (p a) * (15 * s - 12 * p a - 3)) -
          (∑ r ∈ Finset.univ \ S, qt6 (p r) * (5 * s + 2 * p r - 2)) := by
    intro i j k hij hik hjk s S
    have hsplit : ∑ r : Fin 7, q r * (5 * s + 2 * p r - 2) =
        (∑ a ∈ S, q a * (5 * s + 2 * p a - 2)) + (∑ r ∈ Finset.univ \ S, q r * (5 * s + 2 * p r - 2)) :=
      (Finset.sum_add_sum_compl S _).symm
    have hfull : ∑ r : Fin 7, q r * (5 * s + 2 * p r - 2) = (5 * s - 2) * Q + 2 * Pq := by
      have h1 : ∀ r : Fin 7, q r * (5 * s + 2 * p r - 2) = (5 * s - 2) * q r + 2 * (p r * q r) := fun _ => by ring
      rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hS_sum : ∀ f : Fin 7 → ℝ, ∑ a ∈ S, f a = f i + f j + f k := by
      intro f; dsimp only [S]
      rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]), Finset.sum_singleton]; ring
    have hS1 := hS_sum (fun a => q a * (15 * s - 12 * p a - 3))
    have hS2 := hS_sum (fun a => q a * (5 * s + 2 * p a - 2))
    have hW60 : 60 * W3 i j k =
        5 * (q i * (4 * s - 2 * p i - 1) + q j * (4 * s - 2 * p j - 1) + q k * (4 * s - 2 * p k - 1)) +
          (2 - 5 * s) * Q - 2 * Pq := by dsimp only [W3]; ring
    linarith only [hsplit, hfull, hS1, hS2, hW60]
  have hW3_nn' : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 ≤ W3 i j k := by
    intro i j k hij hik hjk
    have h1 := hW3_nn i j k hij hik hjk
    have h2 := hW3_eq_split i j k hij hik hjk
    linarith only [h1, h2]
  have hW3_pm : ∀ i j, i ≠ j → ∑ k ∈ (Finset.univ.erase i).erase j, W3 i j k = q i * p j + q j * p i := by
    intro i j hij
    let E := (Finset.univ.erase i).erase j
    have hcard : E.card = 5 := by
      dsimp only [E]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    have hsp_sum : ∀ g : Fin 7 → ℝ, ∑ k ∈ E, g k = (∑ k : Fin 7, g k) - g i - g j := by
      intro g; dsimp only [E]
      have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase (Finset.univ.erase i) g
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      linarith only [h1, h2]
    have hE_p : ∑ k ∈ E, p k = 1 - p i - p j := by rw [hsp_sum p, hp_sum]
    have hE_q : ∑ k ∈ E, q k = Q - q i - q j := hsp_sum q
    have hE_pq : ∑ k ∈ E, p k * q k = Pq - p i * q i - p j * q j := hsp_sum (fun k => p k * q k)
    have hterm : ∀ k ∈ E,
        60 * W3 i j k =
          (20 * (q i + q j) - 5 * Q) * p k + (20 * (p i + p j) - 5) * q k + 10 * (p k * q k) +
          (5 * (q i * (4 * p i + 4 * p j - 2 * p i - 1) + q j * (4 * p i + 4 * p j - 2 * p j - 1)) +
            (2 - 5 * (p i + p j)) * Q - 2 * Pq) := by
      intro k _; dsimp only [W3]; ring
    have hsum60 : 60 * ∑ k ∈ E, W3 i j k = 60 * (q i * p j + q j * p i) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hE_p, hE_q, hE_pq]
      push_cast; ring
    linarith only [hsum60]
  have hPhi_sum : ((6 + 1 : ℕ) : ℝ) / (((6 + 1 : ℕ) : ℝ) - 6) ≤
      ∑ i : Fin 7, (p i + 3 * (1 - p i) * q i) / (4 - 9 * p i) := by
    have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => qt6_phi_ge (hp i) (hp_lt i))
    have h2 : ∑ i : Fin 7, (1 + 49 * (p i - 1 / 7)) = 7 := by
      have hrew : ∀ i : Fin 7, 1 + 49 * (p i - 1 / 7) = 49 * p i - 6 := fun _ => by ring
      rw [Finset.sum_congr rfl (fun i _ => hrew i), Finset.sum_sub_distrib, ← Finset.mul_sum,
        hp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have h7 : ((6 + 1 : ℕ) : ℝ) / (((6 + 1 : ℕ) : ℝ) - 6) = 7 := by norm_num
    linarith only [h1, h2, h7]
  have hres := pair_marginal_general_identity (d := 6) (le_refl 6) p y q W3
    hp hp_sum hcenter hp_lt (fun i => qt6_cap (hp i) (hp_lt i))
    hW3_sym12 hW3_sym23 hW3_nn' hW3_pm hPhi_sum
  have hratio : ((6 : ℝ) - 2) / (3 * (6 : ℝ)) = 2 / 9 := by norm_num
  simpa [hratio] using hres

lemma l7a_disc_pos_lo {t : ℝ} (hlo : (1 / 30 : ℝ) ≤ t) (hhi : t ≤ (1 / 10 : ℝ)) :
    0 ≤ 2700*t ^ 3 - 726*t ^ 2 + 58*t - 1 := by
  let u := t - (1 / 30 : ℝ); let v := (1 / 10 : ℝ) - t
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
  have hbern : 2700*t ^ 3 - 726*t ^ 2 + 58*t - 1 = ((17 / 75 : ℝ) * v ^ 3 + (48 / 25 : ℝ) * v ^ 2 * u + (17 / 15 : ℝ) * v * u ^ 2 + (6 / 25 : ℝ) * u ^ 3) / (1 / 3375 : ℝ) := by dsimp only [u, v]; ring
  rw [hbern]; positivity

lemma l7a_disc_pos_hi {t : ℝ} (hlo : (1 / 10 : ℝ) ≤ t) (hhi : t ≤ (1 / 4 : ℝ)) :
    0 ≤ 2700*t ^ 3 - 726*t ^ 2 + 58*t - 1 := by
  let u := t - (1 / 10 : ℝ); let v := (1 / 4 : ℝ) - t
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
  have hbern : 2700*t ^ 3 - 726*t ^ 2 + 58*t - 1 = ((6 / 25 : ℝ) * v ^ 4 + (3 / 100 : ℝ) * v ^ 3 * u + (27 / 50 : ℝ) * v ^ 2 * u ^ 2 + (177 / 16 : ℝ) * v * u ^ 3 + (165 / 16 : ℝ) * u ^ 4) / (81 / 160000 : ℝ) := by dsimp only [u, v]; ring
  rw [hbern]; positivity

lemma l7b_Rsec2_s_lo {x : ℝ} (hlo : (1 / 6 : ℝ) ≤ x) (hhi : x ≤ (43 / 250 : ℝ)) :
    0 ≤ 6762000*x ^ 3 - 5116064*x ^ 2 + 1150893*x - 80989 := by
  let u := x - (1 / 6 : ℝ); let v := (43 / 250 : ℝ) - x
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
  have hbern : 6762000*x ^ 3 - 5116064*x ^ 2 + 1150893*x - 80989 = ((115 / 6 : ℝ) * v ^ 3 + (47567 / 450 : ℝ) * v ^ 2 * u + (9802121 / 93750 : ℝ) * v * u ^ 2 + (4761 / 250 : ℝ) * u ^ 3) / (8 / 52734375 : ℝ) := by dsimp only [u, v]; ring
  rw [hbern]; positivity

lemma l7b_Rsec2_s_hi {x : ℝ} (hlo : (1 / 6 : ℝ) ≤ x) (hhi : x ≤ (43 / 250 : ℝ)) :
    0 ≤ 6762000*x ^ 3 - 3052064*x ^ 2 + 451885*x - 21821 := by
  let u := x - (1 / 6 : ℝ); let v := (43 / 250 : ℝ) - x
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
  have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
  have hbern : 6762000*x ^ 3 - 3052064*x ^ 2 + 451885*x - 21821 = ((115 / 6 : ℝ) * v ^ 3 + (105739 / 2250 : ℝ) * v ^ 2 * u + (1432707 / 31250 : ℝ) * v * u ^ 2 + (4761 / 250 : ℝ) * u ^ 3) / (8 / 52734375 : ℝ) := by dsimp only [u, v]; ring
  rw [hbern]; positivity

lemma l7b_A_k0_lo {s : ℝ} (_hlo : (1 / 3 : ℝ) ≤ s) (_hhi : s ≤ (156391 / 383125 : ℝ)) :
    0 ≤ 83242031250*s ^ 2 - 58416970625*s + 10268280771 := by
  have hsos : 83242031250*s ^ 2 - 58416970625*s + 10268280771 = 83242031250 * (s + (-93467153 / 266374500 : ℝ)) ^ 2 + (82787050128787 / 4261992 : ℝ) := by ring
  rw [hsos]; positivity

lemma l7b_A_k0_hi {s : ℝ} (_hlo : (156391 / 383125 : ℝ) ≤ s) (_hhi : s ≤ (379 / 750 : ℝ)) :
    0 ≤ 231630*s ^ 2 - 164091*s + 29201 := by
  have hsos : 231630*s ^ 2 - 164091*s + 29201 = 231630 * (s + (-54697 / 154420 : ℝ)) ^ 2 + (43151413 / 308840 : ℝ) := by ring
  rw [hsos]; positivity

lemma l7b_A_k1_1 {s : ℝ} (_hlo : (367 / 1050 : ℝ) ≤ s) (_hhi : s ≤ (55 / 151 : ℝ)) :
    0 ≤ 200781375000*s ^ 2 - 142104983375*s + 25182544521 := by
  have hsos : 200781375000*s ^ 2 - 142104983375*s + 25182544521 = 200781375000 * (s + (-1136839867 / 3212502000 : ℝ)) ^ 2 + (1978711020246983 / 51400032 : ℝ) := by ring
  rw [hsos]; positivity

lemma l7b_A_k1_2 {s : ℝ} (_hlo : (55 / 151 : ℝ) ≤ s) (_hhi : s ≤ (156391 / 383125 : ℝ)) :
    0 ≤ 291347109375*s ^ 2 - 201540373750*s + 34965974886 := by
  have hsos : 291347109375*s ^ 2 - 201540373750*s + 34965974886 = 291347109375 * (s + (-161232299 / 466155375 : ℝ)) ^ 2 + (417345877664293 / 3729243 : ℝ) := by ring
  rw [hsos]; positivity

lemma l7b_A_k1_3 {s : ℝ} (_hlo : (156391 / 383125 : ℝ) ≤ s) (_hhi : s ≤ (379 / 750 : ℝ)) :
    0 ≤ 810705*s ^ 2 - 566196*s + 99496 := by
  have hsos : 810705*s ^ 2 - 566196*s + 99496 = 810705 * (s + (-94366 / 270235 : ℝ)) ^ 2 + (172475692 / 270235 : ℝ) := by ring
  rw [hsos]; positivity

lemma l7b_A_k2 {s : ℝ} (_hlo : (19 / 42 : ℝ) ≤ s) (_hhi : s ≤ (379 / 750 : ℝ)) :
    0 ≤ 279348*s ^ 2 - 213269*s + 40773 := by
  have hsos : 279348*s ^ 2 - 213269*s + 40773 = 279348 * (s + (-213269 / 558696 : ℝ)) ^ 2 + (75757655 / 1117392 : ℝ) := by ring
  rw [hsos]; positivity

lemma l7b_B1_k0 {s : ℝ} (_hlo : (41 / 125 : ℝ) ≤ s) (_hhi : s ≤ (1 / 3 : ℝ)) :
    0 ≤ 227268750000*s ^ 2 - 160603245000*s + 28948026389 := by
  have hsos : 227268750000*s ^ 2 - 160603245000*s + 28948026389 = 227268750000 * (s + (-10706883 / 30302500 : ℝ)) ^ 2 + (6966997134002 / 12121 : ℝ) := by ring
  rw [hsos]; positivity

lemma l7b_B1_k1 {s : ℝ} (_hlo : (41 / 125 : ℝ) ≤ s) (_hhi : s ≤ (1 / 3 : ℝ)) :
    0 ≤ 227268750000*s ^ 2 - 146892370000*s + 24031776389 := by
  have hsos : 227268750000*s ^ 2 - 146892370000*s + 24031776389 = 227268750000 * (s + (-14689237 / 45453750 : ℝ)) ^ 2 + (10772750264531 / 36363 : ℝ) := by ring
  rw [hsos]; positivity

lemma l7b_B1_k2 {s : ℝ} (_hlo : (41 / 125 : ℝ) ≤ s) (_hhi : s ≤ (1 / 3 : ℝ)) :
    0 ≤ 803125500000*s ^ 2 - 554650515000*s + 96202326389 := by
  have hsos : 803125500000*s ^ 2 - 554650515000*s + 96202326389 = 803125500000 * (s + (-36976701 / 107083400 : ℝ)) ^ 2 + (470990713183351 / 1070834 : ℝ) := by ring
  rw [hsos]; positivity

lemma l7b_B2_k0 {s : ℝ} (_hlo : (1 / 3 : ℝ) ≤ s) (_hhi : s ≤ (3 / 7 : ℝ)) :
    0 ≤ 332968125000*s ^ 2 - 251144182500*s + 47383963889 := by
  have hsos : 332968125000*s ^ 2 - 251144182500*s + 47383963889 = 332968125000 * (s + (-33485891 / 88791500 : ℝ)) ^ 2 + (9599477642359 / 355166 : ℝ) := by ring
  rw [hsos]; positivity

lemma l7b_B2_k1_lo {s : ℝ} (_hlo : (1 / 3 : ℝ) ≤ s) (_hhi : s ≤ (55 / 151 : ℝ)) :
    0 ≤ 332968125000*s ^ 2 - 236613932500*s + 42194588889 := by
  have hsos : 332968125000*s ^ 2 - 236613932500*s + 42194588889 = 332968125000 * (s + (-94645573 / 266374500 : ℝ)) ^ 2 + (169327629560077 / 1065498 : ℝ) := by ring
  rw [hsos]; positivity

lemma l7b_B2_k1_hi {s : ℝ} (_hlo : (55 / 151 : ℝ) ≤ s) (_hhi : s ≤ (1 / 2 : ℝ)) :
    0 ≤ 2330776875000*s ^ 2 - 1734657090000*s + 323903684723 := by
  have hsos : 2330776875000*s ^ 2 - 1734657090000*s + 323903684723 = 2330776875000 * (s + (-57821903 / 155385125 : ℝ)) ^ 2 + (1433820324182483 / 1243081 : ℝ) := by ring
  rw [hsos]; positivity

lemma l7b_B2_k2_lo {s : ℝ} (_hlo : (1 / 3 : ℝ) ≤ s) (_hhi : s ≤ (55 / 151 : ℝ)) :
    0 ≤ 803125500000*s ^ 2 - 568858477500*s + 100938313889 := by
  have hsos : 803125500000*s ^ 2 - 568858477500*s + 100938313889 = 803125500000 * (s + (-75847797 / 214166800 : ℝ)) ^ 2 + (886090428563029 / 4283336 : ℝ) := by ring
  rw [hsos]; positivity

lemma l7b_B2_k2_hi {s : ℝ} (_hlo : (55 / 151 : ℝ) ≤ s) (_hhi : s ≤ (1 / 2 : ℝ)) :
    0 ≤ 2330776875000*s ^ 2 - 1711304902500*s + 316119622223 := by
  have hsos : 2330776875000*s ^ 2 - 1711304902500*s + 316119622223 = 2330776875000 * (s + (-228173987 / 621540500 : ℝ)) ^ 2 + (4974067073035591 / 2486162 : ℝ) := by ring
  rw [hsos]; positivity

lemma l7b_B2_k3 {s : ℝ} (_hlo : (3 / 7 : ℝ) ≤ s) (_hhi : s ≤ (1 / 2 : ℝ)) :
    0 ≤ 803125500000*s ^ 2 - 613881495000*s + 117440526389 := by
  have hsos : 803125500000*s ^ 2 - 613881495000*s + 117440526389 = 803125500000 * (s + (-40925433 / 107083400 : ℝ)) ^ 2 + (142478667426751 / 1070834 : ℝ) := by ring
  rw [hsos]; positivity

/-! ### Lemma 7a (`p 0 ≤ 1/6`) and Lemma 7b (`p 0 ∈ (1/6, 43/250]`, `p 1 < 1/6`, `p 6 > 1/25`) -/

lemma l7a_phiL_ge {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 6)
    (hs0 : 1 / 3 ≤ s) (hs1 : s ≤ 1 / 2) :
    let t := 3 * s - 1
    (21 / 2 : ℝ) * t - t * (86 + 540 * t) * (1 / 6 - x) ≤ qt6 x * (15 * s - 12 * x - 3) := by
  intro t
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 / 2 := by dsimp only [t]; linarith
  have hs_eq : s = (t + 1) / 3 := by dsimp only [t]; ring
  unfold qt6; split_ifs with h7
  · have h16 : 0 < 1 - 6 * x := by linarith
    have hid : x / (1 - 6 * x) * (15 * s - 12 * x - 3) -
        ((21 / 2 : ℝ) * t - t * (86 + 540 * t) * (1 / 6 - x)) =
        ((19440 * t ^ 2 + 3096 * t - 72) * x ^ 2 + (-6480 * t ^ 2 - 624 * t + 12) * x +
          (540 * t ^ 2 + 23 * t)) / (6 * (1 - 6 * x)) := by
      have h16r : 1 - x * 6 ≠ 0 := by linarith
      rw [hs_eq]; field_simp [ne_of_gt h16, h16r]; ring
    have hpoly : 0 ≤ (19440 * t ^ 2 + 3096 * t - 72) * x ^ 2 +
        (-6480 * t ^ 2 - 624 * t + 12) * x + (540 * t ^ 2 + 23 * t) := by
      refine quad_nonneg_on_zero_bound (by norm_num : (0 : ℝ) < 1 / 7) hx0 h7 (by positivity) ?_ ?_
      · have h17 : (19440 * t ^ 2 + 3096 * t - 72) * (1 / 7 : ℝ) ^ 2 +
            (-6480 * t ^ 2 - 624 * t + 12) * (1 / 7) + (540 * t ^ 2 + 23 * t) =
            (540 * (t - 145 / 1080) ^ 2 + 4895 / 2160) / 49 := by ring
        rw [h17]; positivity
      · intro hc2 hc1 hvert
        have h540 : 540 * t ^ 2 - 152 * t + 5 < 0 := by linarith
        have ht_lo : (1 / 30 : ℝ) ≤ t := by
          by_contra hlt; push_neg at hlt
          have hpos : 540 * t ^ 2 - 152 * t + 5 = 540 * (t - 1 / 30) ^ 2 + 116 * (1 / 30 - t) + 8 / 15 := by ring
          nlinarith [sq_nonneg (t - 1 / 30)]
        have ht_hi : t ≤ 1 / 4 := by
          by_contra hgt; push_neg at hgt
          have hpos : 540 * t ^ 2 - 152 * t + 5 = 540 * (t - 1 / 4) ^ 2 + 118 * (t - 1 / 4) + 3 / 4 := by ring
          nlinarith [sq_nonneg (t - 1 / 4)]
        have hdisc : 4 * (19440 * t ^ 2 + 3096 * t - 72) * (540 * t ^ 2 + 23 * t) -
            (-6480 * t ^ 2 - 624 * t + 12) ^ 2 = 144 * (2700 * t ^ 3 - 726 * t ^ 2 + 58 * t - 1) := by ring
        rw [hdisc]
        have hd0 : 0 ≤ 2700 * t ^ 3 - 726 * t ^ 2 + 58 * t - 1 := by
          by_cases hmid : t ≤ 1 / 10
          · exact l7a_disc_pos_lo ht_lo hmid
          · exact l7a_disc_pos_hi (le_of_not_ge hmid) ht_hi
        linarith
    have hnn : 0 ≤ ((19440 * t ^ 2 + 3096 * t - 72) * x ^ 2 + (-6480 * t ^ 2 - 624 * t + 12) * x +
        (540 * t ^ 2 + 23 * t)) / (6 * (1 - 6 * x)) := div_nonneg hpoly (by linarith)
    linarith
  · push_neg at h7
    have h1x : 0 < 1 - x := by linarith
    have hid : (83 * x - 147 * x ^ 2 - 8) / (1 - x) * (15 * s - 12 * x - 3) -
        ((21 / 2 : ℝ) * t - t * (86 + 540 * t) * (1 / 6 - x)) =
        (1 - 6 * x) * (-1764 * x ^ 2 + (-540 * t ^ 2 + 649 * t + 996) * x +
          (540 * t ^ 2 - 217 * t - 96)) / (6 * (1 - x)) := by
      rw [hs_eq]; field_simp [ne_of_gt h1x]; ring
    have hP2_17 : 0 ≤ 6 * (540 * t ^ 2 - 145 * t + 12) / 7 := by
      have : 540 * t ^ 2 - 145 * t + 12 = 540 * (t - 145 / 1080) ^ 2 + 4895 / 2160 := by ring
      rw [this]; positivity
    have hP2_16 : 0 ≤ (2700 * t ^ 2 - 653 * t + 126) / 6 := by
      have : 2700 * t ^ 2 - 653 * t + 126 = 2700 * (t - 653 / 5400) ^ 2 + 934391 / 10800 := by ring
      rw [this]; positivity
    have hconc : -1764 * x ^ 2 + (-540 * t ^ 2 + 649 * t + 996) * x + (540 * t ^ 2 - 217 * t - 96) =
        42 * (1 / 6 - x) * (6 * (540 * t ^ 2 - 145 * t + 12) / 7) +
        42 * (x - 1 / 7) * ((2700 * t ^ 2 - 653 * t + 126) / 6) +
        1764 * (x - 1 / 7) * (1 / 6 - x) := by ring
    have hP2_nn : 0 ≤ -1764 * x ^ 2 + (-540 * t ^ 2 + 649 * t + 996) * x + (540 * t ^ 2 - 217 * t - 96) := by
      rw [hconc]; have h1 : 0 ≤ 1 / 6 - x := by linarith
      have h2 : 0 ≤ x - 1 / 7 := by linarith
      positivity
    have h16_nn : 0 ≤ 1 - 6 * x := by linarith
    have hnn : 0 ≤ (1 - 6 * x) * (-1764 * x ^ 2 + (-540 * t ^ 2 + 649 * t + 996) * x +
        (540 * t ^ 2 - 217 * t - 96)) / (6 * (1 - x)) := by positivity
    linarith

lemma l7a_phiR_le_lo {x s : ℝ} (hx0 : 0 ≤ x) (hx7 : x ≤ 1 / 7) (hs0 : 1 / 3 ≤ s) :
    qt6 x * (5 * s + 2 * x - 2) ≤ (35 * s - 12) * x := by
  unfold qt6; rw [if_pos hx7]
  have h16 : 0 < 1 - 6 * x := by linarith
  have hid : (35 * s - 12) * x - x / (1 - 6 * x) * (5 * s + 2 * x - 2) =
      10 * x * (3 * s - 1) * (1 - 7 * x) / (1 - 6 * x) := by
    have h16r : 1 - x * 6 ≠ 0 := by linarith
    field_simp [ne_of_gt h16, h16r]; ring
  have hnn : 0 ≤ 10 * x * (3 * s - 1) * (1 - 7 * x) / (1 - 6 * x) := by
    have : 0 ≤ 3 * s - 1 := by linarith
    have : 0 ≤ 1 - 7 * x := by linarith
    positivity
  linarith

lemma l7a_phiR_le_hi {x s : ℝ} (hx7 : 1 / 7 < x) (hx6 : x ≤ 1 / 6) (hs1 : s ≤ 48 / 100) :
    qt6 x * (5 * s + 2 * x - 2) ≤ (231 * s - 75) * x + (9 - 28 * s) := by
  unfold qt6; rw [if_neg (not_le.mpr hx7)]
  have h1x : 0 < 1 - x := by linarith
  have hid : ((231 * s - 75) * x + (9 - 28 * s)) - (83 * x - 147 * x ^ 2 - 8) / (1 - x) * (5 * s + 2 * x - 2) =
      (1 - 6 * x) * (7 * x - 1) * (7 - 12 * s - 7 * x) / (1 - x) := by field_simp [ne_of_gt h1x]; ring
  have hnn : 0 ≤ (1 - 6 * x) * (7 * x - 1) * (7 - 12 * s - 7 * x) / (1 - x) := by
    have : 0 ≤ 1 - 6 * x := by linarith
    have : 0 ≤ 7 * x - 1 := by linarith
    have : 0 ≤ 7 - 12 * s - 7 * x := by linarith
    positivity
  linarith

lemma l7a_phiR_le_large_s {x s : ℝ} (hx0 : 0 ≤ x) (hx6 : x ≤ 1 / 6)
    (hs0 : 48 / 100 ≤ s) (hs1 : s ≤ 1 / 2) :
    qt6 x * (5 * s + 2 * x - 2) ≤ 21 * (3 * s - 1) * x := by
  unfold qt6; split_ifs with h7
  · have h16 : 0 < 1 - 6 * x := by linarith
    have hid : 21 * (3 * s - 1) * x - x / (1 - 6 * x) * (5 * s + 2 * x - 2) =
        x * (58 * s - 19 - (378 * s - 124) * x) / (1 - 6 * x) := by
      have h16r : 1 - x * 6 ≠ 0 := by linarith
      field_simp [ne_of_gt h16, h16r]; ring
    have hfac : 0 ≤ 58 * s - 19 - (378 * s - 124) * x := by
      have : 0 ≤ 378 * s - 124 := by linarith
      nlinarith
    have hnn : 0 ≤ x * (58 * s - 19 - (378 * s - 124) * x) / (1 - 6 * x) := by positivity
    linarith
  · push_neg at h7
    have h1x : 0 < 1 - x := by linarith
    have hid : 21 * (3 * s - 1) * x - (83 * x - 147 * x ^ 2 - 8) / (1 - x) * (5 * s + 2 * x - 2) =
        (1 - 6 * x) * (-49 * x ^ 2 + (65 - 112 * s) * x + (40 * s - 16)) / (1 - x) := by
      field_simp [ne_of_gt h1x]; ring
    have hconc : -49 * x ^ 2 + (65 - 112 * s) * x + (40 * s - 16) =
        42 * (1 / 6 - x) * (24 * s - 54 / 7) +
        42 * (x - 1 / 7) * ((64 / 3) * s - 235 / 36) +
        49 * (x - 1 / 7) * (1 / 6 - x) := by ring
    have hq_nn : 0 ≤ -49 * x ^ 2 + (65 - 112 * s) * x + (40 * s - 16) := by
      rw [hconc]
      have : 0 ≤ 1 / 6 - x := by linarith
      have : 0 ≤ x - 1 / 7 := by linarith
      have : 0 ≤ 24 * s - 54 / 7 := by linarith
      have : 0 ≤ (64 / 3 : ℝ) * s - 235 / 36 := by linarith
      positivity
    have h16_nn : 0 ≤ 1 - 6 * x := by linarith
    have hnn : 0 ≤ (1 - 6 * x) * (-49 * x ^ 2 + (65 - 112 * s) * x + (40 * s - 16)) / (1 - x) := by positivity
    linarith

/-- Lemma 7a: Exact `d = 6` Johnson inverse when `p 0 ≤ 1/6`. -/
lemma lemma7a_d6
    (p : Fin 7 → ℝ) (y : Fin 7 → Fin 6 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp0_le : p 0 ≤ 1 / 6) :
    ∃ J : Fin 3 → Fin 7,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (2 / 9 : ℝ) * ∑ i, p i * normSq (y i) := by
  have hpi_le : ∀ i : Fin 7, p i ≤ 1 / 6 := fun i => le_trans (hsort 0 i (Fin.zero_le i)) hp0_le
  refine lemma7_d6_johnson_core p y hp hp_sum hcenter (fun i => by linarith [hpi_le i]) ?_
  intro i j k hij hik hjk
  dsimp only []
  let s : ℝ := p i + p j + p k
  let S : Finset (Fin 7) := {i, j, k}
  let Sc : Finset (Fin 7) := Finset.univ \ S
  have hS_card : S.card = 3 := by
    dsimp only [S]; rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
      Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]
  have hSc_card : Sc.card = 4 := by
    dsimp only [Sc]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS_card]
  have hS_sum : ∑ a ∈ S, p a = s := by
    dsimp only [S, s]; rw [Finset.sum_insert (by simp [hij, hik]),
      Finset.sum_insert (by simp [hjk]), Finset.sum_singleton]; ring
  have hSc_sum : ∑ r ∈ Sc, p r = 1 - s := by
    have := Finset.sum_add_sum_compl S p
    have hcomp : Sᶜ = Sc := by ext r; simp [Sc]
    rw [hcomp, hS_sum, hp_sum] at this; linarith
  have hs1 : s ≤ 1 / 2 := by linarith [hpi_le i, hpi_le j, hpi_le k]
  have hSc_le : 1 - s ≤ 4 * (1 / 6 : ℝ) := by
    rw [← hSc_sum]
    calc ∑ r ∈ Sc, p r ≤ ∑ _r ∈ Sc, (1 / 6 : ℝ) := Finset.sum_le_sum (fun r _ => hpi_le r)
      _ = 4 * (1 / 6 : ℝ) := by rw [Finset.sum_const, hSc_card, nsmul_eq_mul]; norm_num
  have hs0 : 1 / 3 ≤ s := by linarith
  let t : ℝ := 3 * s - 1
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 / 2 := by dsimp only [t]; linarith
  have hLHS : (63 / 2 : ℝ) * t - t * (86 + 540 * t) * (1 / 2 - s) ≤
      ∑ a ∈ S, qt6 (p a) * (15 * s - 12 * p a - 3) := by
    have h1 := Finset.sum_le_sum (fun a (_ : a ∈ S) => l7a_phiL_ge (hp a) (hpi_le a) hs0 hs1)
    have h2 : ∑ a ∈ S, ((21 / 2 : ℝ) * t - t * (86 + 540 * t) * (1 / 6 - p a)) =
        (63 / 2 : ℝ) * t - t * (86 + 540 * t) * (1 / 2 - s) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hS_card, nsmul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_const, hS_card, nsmul_eq_mul, hS_sum]
      push_cast; ring
    linarith only [h1, h2]
  by_cases hs48 : s ≤ 48 / 100
  · let A2 := Sc.filter (fun r => 1 / 7 < p r)
    let A1 := Sc.filter (fun r => ¬ (1 / 7 < p r))
    have hdisj : Disjoint A2 A1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : A2 ∪ A1 = Sc := Finset.filter_union_filter_not_eq _ Sc
    have hcard_sum : A2.card + A1.card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hSc_card]
    let S2 : ℝ := ∑ r ∈ A2, p r
    let S1 : ℝ := ∑ r ∈ A1, p r
    have hS12 : S2 + S1 = 1 - s := by
      dsimp only [S2, S1]; rw [← Finset.sum_union hdisj, hunion, hSc_sum]
    have hRHS : ∑ r ∈ Sc, qt6 (p r) * (5 * s + 2 * p r - 2) ≤
        (35 * s - 12) * (1 - s) + (196 * s - 63) * S2 + (A2.card : ℝ) * (9 - 28 * s) := by
      rw [← hunion, Finset.sum_union hdisj]
      have hB2 : ∑ r ∈ A2, qt6 (p r) * (5 * s + 2 * p r - 2) ≤
          (231 * s - 75) * S2 + (A2.card : ℝ) * (9 - 28 * s) := by
        calc ∑ r ∈ A2, qt6 (p r) * (5 * s + 2 * p r - 2)
            ≤ ∑ r ∈ A2, ((231 * s - 75) * p r + (9 - 28 * s)) :=
              Finset.sum_le_sum (fun r hr => l7a_phiR_le_hi (Finset.mem_filter.mp hr).2 (hpi_le r) hs48)
          _ = (231 * s - 75) * S2 + (A2.card : ℝ) * (9 - 28 * s) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hB1 : ∑ r ∈ A1, qt6 (p r) * (5 * s + 2 * p r - 2) ≤ (35 * s - 12) * S1 := by
        calc ∑ r ∈ A1, qt6 (p r) * (5 * s + 2 * p r - 2)
            ≤ ∑ r ∈ A1, (35 * s - 12) * p r :=
              Finset.sum_le_sum (fun r hr => l7a_phiR_le_lo (hp r) (le_of_not_gt (Finset.mem_filter.mp hr).2) hs0)
          _ = (35 * s - 12) * S1 := by rw [← Finset.mul_sum]
      have hcomb : (231 * s - 75) * S2 + (A2.card : ℝ) * (9 - 28 * s) + (35 * s - 12) * S1 =
          (35 * s - 12) * (S2 + S1) + (196 * s - 63) * S2 + (A2.card : ℝ) * (9 - 28 * s) := by ring
      rw [hS12] at hcomb; linarith only [hB2, hB1, hcomb]
    have hS2_le : S2 ≤ (A2.card : ℝ) / 6 := by
      dsimp only [S2]
      calc ∑ r ∈ A2, p r ≤ ∑ _r ∈ A2, (1 / 6 : ℝ) := Finset.sum_le_sum (fun r _ => hpi_le r)
        _ = (A2.card : ℝ) / 6 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    by_cases hk4 : A2.card = 4
    · have hA1_0 : A1 = ∅ := Finset.card_eq_zero.mp (by omega)
      have hS2_eq : S2 = 1 - s := by
        have : S1 = 0 := by dsimp only [S1]; rw [hA1_0, Finset.sum_empty]
        linarith only [hS12, this]
      have hdiff : ((63 / 2 : ℝ) * t - t * (86 + 540 * t) * (1 / 2 - s)) -
          ((35 * s - 12) * (1 - s) + (196 * s - 63) * (1 - s) + 4 * (9 - 28 * s)) =
          t * (1080 * (t - 107 / 1080) ^ 2 + 13391 / 1080) / 6 := by dsimp only [t]; ring
      have hnn : 0 ≤ t * (1080 * (t - 107 / 1080) ^ 2 + 13391 / 1080) / 6 := by positivity
      have hk4r : (A2.card : ℝ) = 4 := by exact_mod_cast hk4
      rw [hk4r, hS2_eq] at hRHS; linarith only [hLHS, hRHS, hdiff, hnn]
    · have hk_le3 : (A2.card : ℝ) ≤ 3 := by exact_mod_cast (show A2.card ≤ 3 by omega)
      have h196_nn : 0 ≤ 196 * s - 63 := by linarith
      have hRHS2 : (35 * s - 12) * (1 - s) + (196 * s - 63) * S2 + (A2.card : ℝ) * (9 - 28 * s) ≤
          (35 * s - 12) * (1 - s) + (196 * s - 63) * ((A2.card : ℝ) / 6) + (A2.card : ℝ) * (9 - 28 * s) := by
        nlinarith only [h196_nn, hS2_le]
      have hdiff : ((63 / 2 : ℝ) * t - t * (86 + 540 * t) * (1 / 2 - s)) -
          ((35 * s - 12) * (1 - s) + (196 * s - 63) * ((A2.card : ℝ) / 6) + (A2.card : ℝ) * (9 - 28 * s)) =
          (3240 * t * (t - 517 / 3240) ^ 2 + (1631 / 3240) * t + (3 - (A2.card : ℝ)) * (28 * t + 1) + 1) / 18 := by
        dsimp only [t]; ring
      have hnn : 0 ≤ (3240 * t * (t - 517 / 3240) ^ 2 + (1631 / 3240) * t +
          (3 - (A2.card : ℝ)) * (28 * t + 1) + 1) / 18 := by
        have : 0 ≤ 3 - (A2.card : ℝ) := by linarith
        positivity
      linarith only [hLHS, hRHS, hRHS2, hdiff, hnn]
  · push_neg at hs48
    have hRHS : ∑ r ∈ Sc, qt6 (p r) * (5 * s + 2 * p r - 2) ≤ 21 * t * (1 - s) := by
      calc ∑ r ∈ Sc, qt6 (p r) * (5 * s + 2 * p r - 2)
          ≤ ∑ r ∈ Sc, 21 * (3 * s - 1) * p r :=
            Finset.sum_le_sum (fun r _ => l7a_phiR_le_large_s (hp r) (hpi_le r) (le_of_lt hs48) hs1)
        _ = 21 * t * (1 - s) := by rw [← Finset.mul_sum, hSc_sum]
    have ht_lo : (11 / 25 : ℝ) ≤ t := by dsimp only [t]; linarith
    have hdiff : ((63 / 2 : ℝ) * t - t * (86 + 540 * t) * (1 / 2 - s)) - 21 * t * (1 - s) =
        t * (1080 * (t - 11 / 25) ^ 2 + (3122 / 5) * (t - 11 / 25) + 10581 / 125) / 6 := by
      dsimp only [t]; ring
    have hnn : 0 ≤ t * (1080 * (t - 11 / 25) ^ 2 + (3122 / 5) * (t - 11 / 25) + 10581 / 125) / 6 := by
      have : 0 ≤ t - 11 / 25 := by linarith
      positivity
    linarith only [hLHS, hRHS, hdiff, hnn]

/-! ### Lemma 7b pointwise linear bounds & full Lemma 7b proof -/

lemma l7b_phiR_le_sec {x s : ℝ} (hx0 : 1 / 25 ≤ x) (hx6 : x ≤ 1 / 6) (hs0 : 41 / 125 ≤ s) :
    qt6 x * (5 * s + 2 * x - 2) ≤ ((29175 * s - 9687) / 361) * x + (351 - 1072 * s) / 361 := by
  unfold qt6; split_ifs with h7
  · have h16 : 0 < 1 - 6 * x := by linarith
    have hid : (((29175 * s - 9687) / 361) * x + (351 - 1072 * s) / 361) - x / (1 - 6 * x) * (5 * s + 2 * x - 2) =
        (25 * x - 1) * ((1072 * s - 351) - (7002 * s - 2296) * x) / (361 * (1 - 6 * x)) := by
      have h16r : 1 - x * 6 ≠ 0 := by linarith
      field_simp [ne_of_gt h16, h16r]; ring
    have hlin : (1072 * s - 351) - (7002 * s - 2296) * x =
        (175 / 18) * (1 / 7 - x) * (19798 * s / 25 - 6479 / 25) +
        (175 / 18) * (x - 1 / 25) * (502 * s / 7 - 23) := by ring
    have hfac : 0 ≤ (1072 * s - 351) - (7002 * s - 2296) * x := by
      rw [hlin]
      have : 0 ≤ 1 / 7 - x := by linarith
      have : 0 ≤ x - 1 / 25 := by linarith
      have : 0 ≤ 19798 * s / 25 - 6479 / 25 := by linarith
      have : 0 ≤ 502 * s / 7 - 23 := by linarith
      positivity
    have h25 : 0 ≤ 25 * x - 1 := by linarith
    have hnn : 0 ≤ (25 * x - 1) * ((1072 * s - 351) - (7002 * s - 2296) * x) / (361 * (1 - 6 * x)) := by positivity
    linarith
  · push_neg at h7
    have h1x : 0 < 1 - x := by linarith
    have hid : (((29175 * s - 9687) / 361) * x + (351 - 1072 * s) / 361) -
        (83 * x - 147 * x ^ 2 - 8) / (1 - x) * (5 * s + 2 * x - 2) =
        (1 - 6 * x) * (-17689 * x ^ 2 + (23114 - 39360 * s) * x + (13368 * s - 5425)) / (361 * (1 - x)) := by
      field_simp [ne_of_gt h1x]; ring
    have hconc : -17689 * x ^ 2 + (23114 - 39360 * s) * x + (13368 * s - 5425) =
        42 * (1 / 6 - x) * (54216 * s / 7 - 2484) +
        42 * (x - 1 / 7) * (6808 * s - 74305 / 36) +
        17689 * (x - 1 / 7) * (1 / 6 - x) := by ring
    have hq_nn : 0 ≤ -17689 * x ^ 2 + (23114 - 39360 * s) * x + (13368 * s - 5425) := by
      rw [hconc]
      have : 0 ≤ 1 / 6 - x := by linarith
      have : 0 ≤ x - 1 / 7 := by linarith
      have : 0 ≤ 54216 * s / 7 - 2484 := by linarith
      have : 0 ≤ 6808 * s - 74305 / 36 := by linarith
      positivity
    have h16_nn : 0 ≤ 1 - 6 * x := by linarith
    have hnn : 0 ≤ (1 - 6 * x) * (-17689 * x ^ 2 + (23114 - 39360 * s) * x + (13368 * s - 5425)) /
        (361 * (1 - x)) := by positivity
    linarith

lemma l7b_phiR_le_sec2 {x s : ℝ} (hx6 : 1 / 6 ≤ x) (hxC : x ≤ 43 / 250)
    (hs0 : 41 / 125 ≤ s) (hs1 : s ≤ 1 / 2) :
    qt6 x * (5 * s + 2 * x - 2) ≤ ((4905 / 23 : ℝ) * s - 8304 / 125) * x + (7573 / 1000 - (576 / 23) * s) := by
  unfold qt6; rw [if_neg (by linarith)]
  have h1x : 0 < 1 - x := by linarith
  have hid : (((4905 / 23 : ℝ) * s - 8304 / 125) * x + (7573 / 1000 - (576 / 23) * s)) -
      (83 * x - 147 * x ^ 2 - 8) / (1 - x) * (5 * s + 2 * x - 2) =
      (12000000 * s * x ^ 2 - 4064000 * s * x + 344000 * s + 6762000 * x ^ 3 -
        9052064 * x ^ 2 + 2483885 * x - 193821) / (23000 * (1 - x)) := by
    field_simp [ne_of_gt h1x]; ring
  have hlin : 12000000 * s * x ^ 2 - 4064000 * s * x + 344000 * s + 6762000 * x ^ 3 -
      9052064 * x ^ 2 + 2483885 * x - 193821 =
      ((1 / 2 - s) / (43 / 250 : ℝ)) * (6762000 * x ^ 3 - 5116064 * x ^ 2 + 1150893 * x - 80989) +
      ((s - 41 / 125) / (43 / 250 : ℝ)) * (6762000 * x ^ 3 - 3052064 * x ^ 2 + 451885 * x - 21821) := by ring
  have hnum_nn : 0 ≤ 12000000 * s * x ^ 2 - 4064000 * s * x + 344000 * s + 6762000 * x ^ 3 -
      9052064 * x ^ 2 + 2483885 * x - 193821 := by
    rw [hlin]
    have h1 := l7b_Rsec2_s_lo hx6 hxC
    have h2 := l7b_Rsec2_s_hi hx6 hxC
    have : 0 ≤ 1 / 2 - s := by linarith
    have : 0 ≤ s - 41 / 125 := by linarith
    positivity
  have hnn : 0 ≤ (12000000 * s * x ^ 2 - 4064000 * s * x + 344000 * s + 6762000 * x ^ 3 -
      9052064 * x ^ 2 + 2483885 * x - 193821) / (23000 * (1 - x)) := by positivity
  linarith

lemma l7b_phiL_ge_L1t {x s : ℝ} (hx7 : x ≤ 1 / 7) (hs0 : 1 / 3 ≤ s) :
    (240 * s - 78) * x + (15 / 2 - 45 * s / 2) ≤ qt6 x * (15 * s - 12 * x - 3) := by
  unfold qt6; rw [if_pos hx7]
  have h16 : 0 < 1 - 6 * x := by linarith
  have hid : x / (1 - 6 * x) * (15 * s - 12 * x - 3) - ((240 * s - 78) * x + (15 / 2 - 45 * s / 2)) =
      15 * (3 * s - 1) * (8 * x - 1) ^ 2 / (2 * (1 - 6 * x)) := by
    have h16r : 1 - x * 6 ≠ 0 := by linarith
    field_simp [ne_of_gt h16, h16r]; ring
  have hnn : 0 ≤ 15 * (3 * s - 1) * (8 * x - 1) ^ 2 / (2 * (1 - 6 * x)) := by
    have : 0 ≤ 3 * s - 1 := by linarith
    positivity
  linarith

lemma l7b_phiL_ge_L1s {x s : ℝ} (hx0 : 1 / 25 ≤ x) (hx7 : x ≤ 1 / 7) (hs1 : s ≤ 1 / 3) :
    ((2625 * s - 837) / 19) * x + (30 - 90 * s) / 19 ≤ qt6 x * (15 * s - 12 * x - 3) := by
  unfold qt6; rw [if_pos hx7]
  have h16 : 0 < 1 - 6 * x := by linarith
  have hid : x / (1 - 6 * x) * (15 * s - 12 * x - 3) - (((2625 * s - 837) / 19) * x + (30 - 90 * s) / 19) =
      30 * (1 - 3 * s) * (1 - 7 * x) * (25 * x - 1) / (19 * (1 - 6 * x)) := by
    have h16r : 1 - x * 6 ≠ 0 := by linarith
    field_simp [ne_of_gt h16, h16r]; ring
  have hnn : 0 ≤ 30 * (1 - 3 * s) * (1 - 7 * x) * (25 * x - 1) / (19 * (1 - 6 * x)) := by
    have : 0 ≤ 1 - 3 * s := by linarith
    have : 0 ≤ 1 - 7 * x := by linarith
    have : 0 ≤ 25 * x - 1 := by linarith
    positivity
  linarith

lemma l7b_phiL_ge_L2 {x s : ℝ} (hx7 : 1 / 7 < x) (hx6 : x ≤ 1 / 6) (hs0 : 41 / 125 ≤ s) :
    (693 * s - 243) * x + (30 - 84 * s) ≤ qt6 x * (15 * s - 12 * x - 3) := by
  unfold qt6; rw [if_neg (not_le.mpr hx7)]
  have h1x : 0 < 1 - x := by linarith
  have hid : (83 * x - 147 * x ^ 2 - 8) / (1 - x) * (15 * s - 12 * x - 3) -
      ((693 * s - 243) * x + (30 - 84 * s)) =
      6 * (1 - 6 * x) * (7 * x - 1) * (6 * s - 7 * x + 1) / (1 - x) := by field_simp [ne_of_gt h1x]; ring
  have hnn : 0 ≤ 6 * (1 - 6 * x) * (7 * x - 1) * (6 * s - 7 * x + 1) / (1 - x) := by
    have : 0 ≤ 1 - 6 * x := by linarith
    have : 0 ≤ 7 * x - 1 := by linarith
    have : 0 ≤ 6 * s - 7 * x + 1 := by linarith
    positivity
  linarith

lemma l7b_phiL_ge_L3 {x s : ℝ} (hx6 : 1 / 6 ≤ x) (hxC : x ≤ 43 / 250) (hs0 : 1 / 3 ≤ s) :
    ((14715 / 23 : ℝ) * s - 693423 / 2875) * x + (85383 / 2875 - (1728 / 23) * s) ≤
      qt6 x * (15 * s - 12 * x - 3) := by
  unfold qt6; rw [if_neg (by linarith)]
  have h1x : 0 < 1 - x := by linarith
  have hid : (83 * x - 147 * x ^ 2 - 8) / (1 - x) * (15 * s - 12 * x - 3) -
      (((14715 / 23 : ℝ) * s - 693423 / 2875) * x + (85383 / 2875 - (1728 / 23) * s)) =
      3 * (6 * x - 1) * (43 - 250 * x) * (1000 * s - 1127 * x + 127) / (2875 * (1 - x)) := by
    field_simp [ne_of_gt h1x]; ring
  have hnn : 0 ≤ 3 * (6 * x - 1) * (43 - 250 * x) * (1000 * s - 1127 * x + 127) / (2875 * (1 - x)) := by
    have : 0 ≤ 6 * x - 1 := by linarith
    have : 0 ≤ 43 - 250 * x := by linarith
    have : 0 ≤ 1000 * s - 1127 * x + 127 := by linarith
    positivity
  linarith

/-- Lemma 7b: Exact `d = 6` Johnson inverse when `p 0 ∈ (1/6, 43/250]`, `p 1 < 1/6`, `p 6 > 1/25`. -/
lemma lemma7b_d6
    (p : Fin 7 → ℝ) (y : Fin 7 → Fin 6 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp0_gt : 1 / 6 < p 0) (hp0_le : p 0 ≤ 43 / 250)
    (hp1_lt : p 1 < 1 / 6) (hp6_gt : 1 / 25 < p 6) :
    ∃ J : Fin 3 → Fin 7,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (2 / 9 : ℝ) * ∑ i, p i * normSq (y i) := by
  have hp_lo : ∀ r : Fin 7, 1 / 25 ≤ p r := fun r =>
    le_trans (le_of_lt hp6_gt) (hsort r 6 (Fin.le_last r))
  have hp_nz_le : ∀ r : Fin 7, r ≠ 0 → p r ≤ 1 / 6 := fun r hr => by
    have h1r : (1 : Fin 7) ≤ r := Fin.le_iff_val_le_val.mpr (by
      have hne : r.1 ≠ 0 := by simpa using Fin.val_ne_of_ne hr
      change 1 ≤ r.1; omega)
    exact le_trans (hsort 1 r h1r) (le_of_lt hp1_lt)
  have hp_lt49 : ∀ r : Fin 7, p r < 4 / 9 := fun r => by
    by_cases hr : r = 0
    · rw [hr]; linarith
    · linarith [hp_nz_le r hr]
  refine lemma7_d6_johnson_core p y hp hp_sum hcenter hp_lt49 ?_
  intro i j k hij hik hjk
  dsimp only []
  let s : ℝ := p i + p j + p k
  let S : Finset (Fin 7) := {i, j, k}
  let Sc : Finset (Fin 7) := Finset.univ \ S
  have hS_card : S.card = 3 := by
    dsimp only [S]; rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
      Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]
  have hSc_card : Sc.card = 4 := by
    dsimp only [Sc]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS_card]
  have hS_sum : ∑ a ∈ S, p a = s := by
    dsimp only [S, s]; rw [Finset.sum_insert (by simp [hij, hik]),
      Finset.sum_insert (by simp [hjk]), Finset.sum_singleton]; ring
  have hSc_sum : ∑ r ∈ Sc, p r = 1 - s := by
    have := Finset.sum_add_sum_compl S p
    have hcomp : Sᶜ = Sc := by ext r; simp [Sc]
    rw [hcomp, hS_sum, hp_sum] at this; linarith
  let Ra := (29175 * s - 9687) / 361
  let Rb := (351 - 1072 * s) / 361
  let R2a := (4905 / 23 : ℝ) * s - 8304 / 125
  let R2b := 7573 / 1000 - (576 / 23 : ℝ) * s
  let L1ta := 240 * s - 78
  let L1tb := 15 / 2 - 45 * s / 2
  let L1sa := (2625 * s - 837) / 19
  let L1sb := (30 - 90 * s) / 19
  let L2a := 693 * s - 243
  let L2b := 30 - 84 * s
  let L3a := (14715 / 23 : ℝ) * s - 693423 / 2875
  let L3b := 85383 / 2875 - (1728 / 23 : ℝ) * s
  by_cases h0S : (0 : Fin 7) ∈ S
  · -- Case A: 0 ∈ S
    have hSc_nz : ∀ r ∈ Sc, r ≠ 0 := fun r hr h0 => by
      have : r ∉ S := (Finset.mem_sdiff.mp hr).2
      rw [h0] at this; exact this h0S
    have hSc_le : 1 - s ≤ 4 * (1 / 6 : ℝ) := by
      rw [← hSc_sum]
      calc ∑ r ∈ Sc, p r ≤ ∑ _r ∈ Sc, (1 / 6 : ℝ) :=
            Finset.sum_le_sum (fun r hr => hp_nz_le r (hSc_nz r hr))
        _ = 4 * (1 / 6 : ℝ) := by rw [Finset.sum_const, hSc_card, nsmul_eq_mul]; norm_num
    have hs0 : 1 / 3 ≤ s := by linarith
    have hs0' : 41 / 125 ≤ s := by linarith
    let S' := S.erase 0
    have hS'_card : S'.card = 2 := by dsimp only [S']; rw [Finset.card_erase_of_mem h0S, hS_card]
    have hS'_sum : ∑ a ∈ S', p a = s - p 0 := by
      have := Finset.add_sum_erase S p h0S; linarith only [this, hS_sum]
    have hS'_nz : ∀ a ∈ S', a ≠ 0 := fun a ha => (Finset.mem_erase.mp ha).1
    have hS'_le : s - p 0 ≤ 2 * (1 / 6 : ℝ) := by
      rw [← hS'_sum]
      calc ∑ a ∈ S', p a ≤ ∑ _a ∈ S', (1 / 6 : ℝ) :=
            Finset.sum_le_sum (fun a ha => hp_nz_le a (hS'_nz a ha))
        _ = 2 * (1 / 6 : ℝ) := by rw [Finset.sum_const, hS'_card, nsmul_eq_mul]; norm_num
    have hs1 : s ≤ 379 / 750 := by linarith
    have hRHS : ∑ r ∈ Sc, qt6 (p r) * (5 * s + 2 * p r - 2) ≤ Ra * (1 - s) + 4 * Rb := by
      calc ∑ r ∈ Sc, qt6 (p r) * (5 * s + 2 * p r - 2)
          ≤ ∑ r ∈ Sc, (Ra * p r + Rb) :=
            Finset.sum_le_sum (fun r hr => l7b_phiR_le_sec (hp_lo r) (hp_nz_le r (hSc_nz r hr)) hs0')
        _ = Ra * (1 - s) + 4 * Rb := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSc_sum, Finset.sum_const, hSc_card, nsmul_eq_mul]
            push_cast; ring
    let A2 := S'.filter (fun a => 1 / 7 < p a)
    let A1 := S'.filter (fun a => ¬ (1 / 7 < p a))
    have hdisj : Disjoint A2 A1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : A2 ∪ A1 = S' := Finset.filter_union_filter_not_eq _ S'
    have hcard_sum : A2.card + A1.card = 2 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hS'_card]
    let S2 : ℝ := ∑ a ∈ A2, p a
    let S1 : ℝ := ∑ a ∈ A1, p a
    have hS12 : S2 + S1 = s - p 0 := by
      dsimp only [S2, S1]; rw [← Finset.sum_union hdisj, hunion, hS'_sum]
    have hLHS : (L3a * p 0 + L3b) + (L2a * S2 + (A2.card : ℝ) * L2b) +
        (L1ta * S1 + (A1.card : ℝ) * L1tb) ≤
        ∑ a ∈ S, qt6 (p a) * (15 * s - 12 * p a - 3) := by
      rw [← Finset.add_sum_erase S _ h0S]
      have h0 : L3a * p 0 + L3b ≤ qt6 (p 0) * (15 * s - 12 * p 0 - 3) := l7b_phiL_ge_L3 (le_of_lt hp0_gt) hp0_le hs0
      have hrest : (L2a * S2 + (A2.card : ℝ) * L2b) + (L1ta * S1 + (A1.card : ℝ) * L1tb) ≤
          ∑ a ∈ S', qt6 (p a) * (15 * s - 12 * p a - 3) := by
        rw [← hunion, Finset.sum_union hdisj]
        have hB2 : L2a * S2 + (A2.card : ℝ) * L2b ≤ ∑ a ∈ A2, qt6 (p a) * (15 * s - 12 * p a - 3) := by
          calc L2a * S2 + (A2.card : ℝ) * L2b = ∑ a ∈ A2, (L2a * p a + L2b) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ a ∈ A2, qt6 (p a) * (15 * s - 12 * p a - 3) :=
                Finset.sum_le_sum (fun a ha => l7b_phiL_ge_L2 (Finset.mem_filter.mp ha).2
                  (hp_nz_le a (hS'_nz a (Finset.mem_filter.mp ha).1)) hs0')
        have hB1 : L1ta * S1 + (A1.card : ℝ) * L1tb ≤ ∑ a ∈ A1, qt6 (p a) * (15 * s - 12 * p a - 3) := by
          calc L1ta * S1 + (A1.card : ℝ) * L1tb = ∑ a ∈ A1, (L1ta * p a + L1tb) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ a ∈ A1, qt6 (p a) * (15 * s - 12 * p a - 3) :=
                Finset.sum_le_sum (fun a ha => l7b_phiL_ge_L1t (le_of_not_gt (Finset.mem_filter.mp ha).2) hs0)
        linarith only [hB2, hB1]
      have hsum_S : ∑ a ∈ S, qt6 (p a) * (15 * s - 12 * p a - 3) =
          qt6 (p 0) * (15 * s - 12 * p 0 - 3) + ∑ a ∈ S', qt6 (p a) * (15 * s - 12 * p a - 3) := by
        exact (Finset.add_sum_erase S _ h0S).symm
      linarith only [h0, hrest]
    have hS2_lo : (A2.card : ℝ) / 7 ≤ S2 := by
      dsimp only [S2]
      calc (A2.card : ℝ) / 7 = ∑ _a ∈ A2, (1 / 7 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ a ∈ A2, p a := Finset.sum_le_sum (fun a ha => le_of_lt (Finset.mem_filter.mp ha).2)
    have hS1_lo : (A1.card : ℝ) / 25 ≤ S1 := by
      dsimp only [S1]
      calc (A1.card : ℝ) / 25 = ∑ _a ∈ A1, (1 / 25 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ a ∈ A1, p a := Finset.sum_le_sum (fun a _ => hp_lo a)
    have hcard_cases : A2.card = 0 ∨ A2.card = 1 ∨ A2.card = 2 := by omega
    rcases hcard_cases with hk0 | hk1 | hk2
    · have hA2e : A2 = ∅ := Finset.card_eq_zero.mp hk0
      have hS2_0 : S2 = 0 := by dsimp only [S2]; rw [hA2e, Finset.sum_empty]
      have hA1c : (A1.card : ℝ) = 2 := by exact_mod_cast (show A1.card = 2 by omega)
      have hA2c : (A2.card : ℝ) = 0 := by exact_mod_cast hk0
      have hS1_eq : S1 = s - p 0 := by linarith only [hS12, hS2_0]
      by_cases hs_mid : s ≤ 156391 / 383125
      · have hL3_neg : L3a - L1ta ≤ 0 := by dsimp only [L3a, L1ta]; linarith
        have hstep : (L3a - L1ta) * (43 / 250 : ℝ) ≤ (L3a - L1ta) * p 0 := by nlinarith only [hL3_neg, hp0_le]
        have hcert := l7b_A_k0_lo hs0 hs_mid
        have hid : 259468750 * ((L3a * (43 / 250 : ℝ) + L3b) + (L1ta * (s - 43 / 250) + 2 * L1tb) -
            (Ra * (1 - s) + 4 * Rb)) = 83242031250 * s ^ 2 - 58416970625 * s + 10268280771 := by
          dsimp only [L3a, L3b, L1ta, L1tb, Ra, Rb]; ring
        rw [hS2_0, hA2c, hA1c, hS1_eq] at hLHS; linarith only [hLHS, hRHS, hstep, hcert, hid]
      · push_neg at hs_mid
        have hL3_pos : 0 ≤ L3a - L1ta := by dsimp only [L3a, L1ta]; linarith
        have hstep : (L3a - L1ta) * (1 / 6 : ℝ) ≤ (L3a - L1ta) * p 0 := by nlinarith only [hL3_pos, hp0_gt]
        have hcert := l7b_A_k0_hi (le_of_lt hs_mid) hs1
        have hid : 722 * ((L3a * (1 / 6 : ℝ) + L3b) + (L1ta * (s - 1 / 6) + 2 * L1tb) -
            (Ra * (1 - s) + 4 * Rb)) = 231630 * s ^ 2 - 164091 * s + 29201 := by
          dsimp only [L3a, L3b, L1ta, L1tb, Ra, Rb]; ring
        rw [hS2_0, hA2c, hA1c, hS1_eq] at hLHS; linarith only [hLHS, hRHS, hstep, hcert, hid]
    · have hA1c : (A1.card : ℝ) = 1 := by exact_mod_cast (show A1.card = 1 by omega)
      have hA2c : (A2.card : ℝ) = 1 := by exact_mod_cast hk1
      rw [hA2c] at hS2_lo; rw [hA1c] at hS1_lo
      have hs_k1_lo : 367 / 1050 ≤ s := by linarith only [hS12, hS2_lo, hS1_lo, hp0_gt]
      by_cases hs_r2 : s ≤ 55 / 151
      · have hL2_neg : L2a - L1ta ≤ 0 := by dsimp only [L2a, L1ta]; linarith
        have hL32_neg : L3a - L2a ≤ 0 := by dsimp only [L3a, L2a]; linarith
        have hstep1 : (L2a - L1ta) * (s - p 0 - 1 / 25) ≤ (L2a - L1ta) * S2 := by
          nlinarith only [hL2_neg, hS12, hS1_lo]
        have hstep2 : (L3a - L2a) * (43 / 250 : ℝ) ≤ (L3a - L2a) * p 0 := by nlinarith only [hL32_neg, hp0_le]
        have hcert := l7b_A_k1_1 hs_k1_lo hs_r2
        have hid : 259468750 * ((L3a * (43 / 250 : ℝ) + L3b) + (L2a * (s - 43 / 250 - 1 / 25) + L2b) +
            (L1ta * (1 / 25 : ℝ) + L1tb) - (Ra * (1 - s) + 4 * Rb)) =
            200781375000 * s ^ 2 - 142104983375 * s + 25182544521 := by
          dsimp only [L3a, L3b, L2a, L2b, L1ta, L1tb, Ra, Rb]; ring
        have hS1_eq : S1 = s - p 0 - S2 := by linarith only [hS12]
        rw [hA2c, hA1c, hS1_eq] at hLHS
        have hrew : ((L3a * p 0 + L3b) + (L2a * S2 + 1 * L2b) + (L1ta * (s - p 0 - S2) + 1 * L1tb)) -
            ((L3a * (43 / 250 : ℝ) + L3b) + (L2a * (s - 43 / 250 - 1 / 25) + L2b) + (L1ta * (1 / 25 : ℝ) + L1tb)) =
            ((L2a - L1ta) * S2 - (L2a - L1ta) * (s - p 0 - 1 / 25)) + ((L3a - L2a) * p 0 - (L3a - L2a) * (43 / 250 : ℝ)) := by ring
        linarith only [hLHS, hRHS, hstep1, hstep2, hcert, hid, hrew]
      · push_neg at hs_r2
        have hL2_pos : 0 ≤ L2a - L1ta := by dsimp only [L2a, L1ta]; linarith
        have hstep1 : (L2a - L1ta) * (1 / 7 : ℝ) ≤ (L2a - L1ta) * S2 := by nlinarith only [hL2_pos, hS2_lo]
        by_cases hs_r3 : s ≤ 156391 / 383125
        · have hL3_neg : L3a - L1ta ≤ 0 := by dsimp only [L3a, L1ta]; linarith
          have hstep2 : (L3a - L1ta) * (43 / 250 : ℝ) ≤ (L3a - L1ta) * p 0 := by nlinarith only [hL3_neg, hp0_le]
          have hcert := l7b_A_k1_2 (le_of_lt hs_r2) hs_r3
          have hid : 908140625 * ((L3a * (43 / 250 : ℝ) + L3b) + (L2a * (1 / 7 : ℝ) + L2b) +
              (L1ta * (s - 43 / 250 - 1 / 7) + L1tb) - (Ra * (1 - s) + 4 * Rb)) =
              291347109375 * s ^ 2 - 201540373750 * s + 34965974886 := by
            dsimp only [L3a, L3b, L2a, L2b, L1ta, L1tb, Ra, Rb]; ring
          have hS1_eq : S1 = s - p 0 - S2 := by linarith only [hS12]
          rw [hA2c, hA1c, hS1_eq] at hLHS
          have hrew : ((L3a * p 0 + L3b) + (L2a * S2 + 1 * L2b) + (L1ta * (s - p 0 - S2) + 1 * L1tb)) -
              ((L3a * (43 / 250 : ℝ) + L3b) + (L2a * (1 / 7 : ℝ) + L2b) + (L1ta * (s - 43 / 250 - 1 / 7) + L1tb)) =
              ((L2a - L1ta) * S2 - (L2a - L1ta) * (1 / 7 : ℝ)) + ((L3a - L1ta) * p 0 - (L3a - L1ta) * (43 / 250 : ℝ)) := by ring
          linarith only [hLHS, hRHS, hstep1, hstep2, hcert, hid, hrew]
        · push_neg at hs_r3
          have hL3_pos : 0 ≤ L3a - L1ta := by dsimp only [L3a, L1ta]; linarith
          have hstep2 : (L3a - L1ta) * (1 / 6 : ℝ) ≤ (L3a - L1ta) * p 0 := by nlinarith only [hL3_pos, hp0_gt]
          have hcert := l7b_A_k1_3 (le_of_lt hs_r3) hs1
          have hid : 2527 * ((L3a * (1 / 6 : ℝ) + L3b) + (L2a * (1 / 7 : ℝ) + L2b) +
              (L1ta * (s - 1 / 6 - 1 / 7) + L1tb) - (Ra * (1 - s) + 4 * Rb)) =
              810705 * s ^ 2 - 566196 * s + 99496 := by
            dsimp only [L3a, L3b, L2a, L2b, L1ta, L1tb, Ra, Rb]; ring
          have hS1_eq : S1 = s - p 0 - S2 := by linarith only [hS12]
          rw [hA2c, hA1c, hS1_eq] at hLHS
          have hrew : ((L3a * p 0 + L3b) + (L2a * S2 + 1 * L2b) + (L1ta * (s - p 0 - S2) + 1 * L1tb)) -
              ((L3a * (1 / 6 : ℝ) + L3b) + (L2a * (1 / 7 : ℝ) + L2b) + (L1ta * (s - 1 / 6 - 1 / 7) + L1tb)) =
              ((L2a - L1ta) * S2 - (L2a - L1ta) * (1 / 7 : ℝ)) + ((L3a - L1ta) * p 0 - (L3a - L1ta) * (1 / 6 : ℝ)) := by ring
          linarith only [hLHS, hRHS, hstep1, hstep2, hcert, hid, hrew]
    · have hA1e : A1 = ∅ := Finset.card_eq_zero.mp (by omega)
      have hS1_0 : S1 = 0 := by dsimp only [S1]; rw [hA1e, Finset.sum_empty]
      have hA2c : (A2.card : ℝ) = 2 := by exact_mod_cast hk2
      have hA1c : (A1.card : ℝ) = 0 := by exact_mod_cast (show A1.card = 0 by omega)
      rw [hA2c] at hS2_lo
      have hS2_eq : S2 = s - p 0 := by linarith only [hS12, hS1_0]
      have hs_k2_lo : 19 / 42 ≤ s := by linarith only [hS2_eq, hS2_lo, hp0_gt]
      have hL32_neg : L3a - L2a ≤ 0 := by dsimp only [L3a, L2a]; linarith
      have hstep : (L3a - L2a) * (43 / 250 : ℝ) ≤ (L3a - L2a) * p 0 := by nlinarith only [hL32_neg, hp0_le]
      -- Wait: at s in [19/42, 379/750], L3a - L2a < 0 so p0 = 43/250 minimizes, AND even p0 = 1/6 gives l7b_A_k2!
      -- Check: L3a - L2a = (-1224/23)*s + 5192/2875; at s = 0.452, -24 + 1.8 < 0, wait let's bound directly via l7b_A_k2 + (L3a - L2a)*(43/250 - 1/6)!
      have hcert := l7b_A_k2 hs_k2_lo hs1
      have hgap : 0 ≤ (L3a * (43 / 250 : ℝ) + L3b + L2a * (s - 43 / 250) + 2 * L2b) - (Ra * (1 - s) + 4 * Rb) := by
        have hrel : ((L3a * (43 / 250 : ℝ) + L3b + L2a * (s - 43 / 250) + 2 * L2b) - (Ra * (1 - s) + 4 * Rb)) =
            ((L3a * (1 / 6 : ℝ) + L3b + L2a * (s - 1 / 6) + 2 * L2b) - (Ra * (1 - s) + 4 * Rb)) +
            (L3a - L2a) * (43 / 250 - 1 / 6) := by ring
        have hid : 361 * ((L3a * (1 / 6 : ℝ) + L3b + L2a * (s - 1 / 6) + 2 * L2b) - (Ra * (1 - s) + 4 * Rb)) =
            279348 * s ^ 2 - 213269 * s + 40773 := by dsimp only [L3a, L3b, L2a, L2b, Ra, Rb]; ring
        have hbig : (4 : ℝ) ≤ ((L3a * (1 / 6 : ℝ) + L3b + L2a * (s - 1 / 6) + 2 * L2b) - (Ra * (1 - s) + 4 * Rb)) := by
          have hsos : 279348 * s ^ 2 - 213269 * s + 40773 - 4 * 361 =
              279348 * (s - 19 / 42) ^ 2 + (276321 / 7) * (s - 19 / 42) + 5387 / 294 := by ring
          have : 0 ≤ s - 19 / 42 := by linarith
          have : 0 ≤ 279348 * s ^ 2 - 213269 * s + 40773 - 4 * 361 := by rw [hsos]; positivity
          linarith only [hid, this]
        have htiny : -(1 / 2 : ℝ) ≤ (L3a - L2a) * (43 / 250 - 1 / 6) := by
          dsimp only [L3a, L2a]; linarith
        linarith only [hrel, hbig, htiny]
      rw [hS1_0, hA1c, hA2c, hS2_eq] at hLHS
      have hrew : ((L3a * p 0 + L3b) + (L2a * (s - p 0) + 2 * L2b) + (L1ta * 0 + 0 * L1tb)) -
          (L3a * (43 / 250 : ℝ) + L3b + L2a * (s - 43 / 250) + 2 * L2b) =
          (L3a - L2a) * p 0 - (L3a - L2a) * (43 / 250 : ℝ) := by ring
      linarith only [hLHS, hRHS, hstep, hgap, hrew]
  · -- Case B: 0 ∉ S (so 0 ∈ Sc)
    have h0Sc : (0 : Fin 7) ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, h0S⟩
    have hS_nz : ∀ a ∈ S, a ≠ 0 := fun a ha h0 => h0S (h0 ▸ ha)
    have hs1 : s ≤ 1 / 2 := by
      rw [← hS_sum]
      calc ∑ a ∈ S, p a ≤ ∑ _a ∈ S, (1 / 6 : ℝ) := Finset.sum_le_sum (fun a ha => hp_nz_le a (hS_nz a ha))
        _ = 1 / 2 := by rw [Finset.sum_const, hS_card, nsmul_eq_mul]; norm_num
    let Sc' := Sc.erase 0
    have hSc'_card : Sc'.card = 3 := by dsimp only [Sc']; rw [Finset.card_erase_of_mem h0Sc, hSc_card]
    have hSc'_sum : ∑ r ∈ Sc', p r = 1 - s - p 0 := by
      have := Finset.add_sum_erase Sc p h0Sc; linarith only [this, hSc_sum]
    have hSc'_nz : ∀ r ∈ Sc', r ≠ 0 := fun r hr => (Finset.mem_erase.mp hr).1
    have hSc'_le : 1 - s - p 0 ≤ 3 * (1 / 6 : ℝ) := by
      rw [← hSc'_sum]
      calc ∑ r ∈ Sc', p r ≤ ∑ _r ∈ Sc', (1 / 6 : ℝ) :=
            Finset.sum_le_sum (fun r hr => hp_nz_le r (hSc'_nz r hr))
        _ = 3 * (1 / 6 : ℝ) := by rw [Finset.sum_const, hSc'_card, nsmul_eq_mul]; norm_num
    have hs0 : 41 / 125 ≤ s := by linarith
    have hRHS : ∑ r ∈ Sc, qt6 (p r) * (5 * s + 2 * p r - 2) ≤
        R2a * (43 / 250 : ℝ) + R2b + Ra * (1 - s - 43 / 250) + 3 * Rb := by
      rw [← Finset.add_sum_erase Sc _ h0Sc]
      have h0 : qt6 (p 0) * (5 * s + 2 * p 0 - 2) ≤ R2a * p 0 + R2b := l7b_phiR_le_sec2 (le_of_lt hp0_gt) hp0_le hs0 hs1
      have hrest : ∑ r ∈ Sc', qt6 (p r) * (5 * s + 2 * p r - 2) ≤ Ra * (1 - s - p 0) + 3 * Rb := by
        calc ∑ r ∈ Sc', qt6 (p r) * (5 * s + 2 * p r - 2)
            ≤ ∑ r ∈ Sc', (Ra * p r + Rb) :=
              Finset.sum_le_sum (fun r hr => l7b_phiR_le_sec (hp_lo r) (hp_nz_le r (hSc'_nz r hr)) hs0)
          _ = Ra * (1 - s - p 0) + 3 * Rb := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSc'_sum, Finset.sum_const, hSc'_card, nsmul_eq_mul]
              push_cast; ring
      have hR2R_pos : 0 ≤ R2a - Ra := by dsimp only [R2a, Ra]; linarith
      have hp0_step : (R2a - Ra) * p 0 ≤ (R2a - Ra) * (43 / 250 : ℝ) := by nlinarith only [hR2R_pos, hp0_le]
      have hrew : (R2a * p 0 + R2b) + (Ra * (1 - s - p 0) + 3 * Rb) - (R2a * (43 / 250 : ℝ) + R2b + Ra * (1 - s - 43 / 250) + 3 * Rb) = (R2a - Ra) * p 0 - (R2a - Ra) * (43 / 250 : ℝ) := by ring
      linarith only [h0, hrest, hp0_step, hrew]
    let A2 := S.filter (fun a => 1 / 7 < p a)
    let A1 := S.filter (fun a => ¬ (1 / 7 < p a))
    have hdisj : Disjoint A2 A1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : A2 ∪ A1 = S := Finset.filter_union_filter_not_eq _ S
    have hcard_sum : A2.card + A1.card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hS_card]
    let S2 : ℝ := ∑ a ∈ A2, p a
    let S1 : ℝ := ∑ a ∈ A1, p a
    have hS12 : S2 + S1 = s := by
      dsimp only [S2, S1]; rw [← Finset.sum_union hdisj, hunion, hS_sum]
    have hS2_lo : (A2.card : ℝ) / 7 ≤ S2 := by
      dsimp only [S2]
      calc (A2.card : ℝ) / 7 = ∑ _a ∈ A2, (1 / 7 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ a ∈ A2, p a := Finset.sum_le_sum (fun a ha => le_of_lt (Finset.mem_filter.mp ha).2)
    have hS2_hi : S2 ≤ (A2.card : ℝ) / 6 := by
      dsimp only [S2]
      calc ∑ a ∈ A2, p a ≤ ∑ _a ∈ A2, (1 / 6 : ℝ) :=
            Finset.sum_le_sum (fun a ha => hp_nz_le a (hS_nz a (Finset.mem_filter.mp ha).1))
        _ = (A2.card : ℝ) / 6 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hS1_lo : (A1.card : ℝ) / 25 ≤ S1 := by
      dsimp only [S1]
      calc (A1.card : ℝ) / 25 = ∑ _a ∈ A1, (1 / 25 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ a ∈ A1, p a := Finset.sum_le_sum (fun a _ => hp_lo a)
    have hS1_hi : S1 ≤ (A1.card : ℝ) / 7 := by
      dsimp only [S1]
      calc ∑ a ∈ A1, p a ≤ ∑ _a ∈ A1, (1 / 7 : ℝ) :=
            Finset.sum_le_sum (fun a ha => le_of_not_gt (Finset.mem_filter.mp ha).2)
        _ = (A1.card : ℝ) / 7 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hB2_gen : L2a * S2 + (A2.card : ℝ) * L2b ≤ ∑ a ∈ A2, qt6 (p a) * (15 * s - 12 * p a - 3) := by
      calc L2a * S2 + (A2.card : ℝ) * L2b = ∑ a ∈ A2, (L2a * p a + L2b) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ A2, qt6 (p a) * (15 * s - 12 * p a - 3) :=
            Finset.sum_le_sum (fun a ha => l7b_phiL_ge_L2 (Finset.mem_filter.mp ha).2
              (hp_nz_le a (hS_nz a (Finset.mem_filter.mp ha).1)) hs0)
    by_cases hs13 : s ≤ 1 / 3
    · -- Case B1: s ≤ 1/3 (use L1s)
      have hLHS : L2a * S2 + (A2.card : ℝ) * L2b + (L1sa * S1 + (A1.card : ℝ) * L1sb) ≤
          ∑ a ∈ S, qt6 (p a) * (15 * s - 12 * p a - 3) := by
        rw [← hunion, Finset.sum_union hdisj]
        have hB1 : L1sa * S1 + (A1.card : ℝ) * L1sb ≤ ∑ a ∈ A1, qt6 (p a) * (15 * s - 12 * p a - 3) := by
          calc L1sa * S1 + (A1.card : ℝ) * L1sb = ∑ a ∈ A1, (L1sa * p a + L1sb) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ a ∈ A1, qt6 (p a) * (15 * s - 12 * p a - 3) :=
                Finset.sum_le_sum (fun a ha => l7b_phiL_ge_L1s (hp_lo a) (le_of_not_gt (Finset.mem_filter.mp ha).2) hs13)
        linarith only [hB2_gen, hB1]
      have hL2s_neg : L2a - L1sa ≤ 0 := by dsimp only [L2a, L1sa]; linarith
      have hk_cases : A2.card = 0 ∨ A2.card = 1 ∨ A2.card = 2 ∨ A2.card = 3 := by omega
      rcases hk_cases with hk0 | hk1 | hk2 | hk3
      · have hA2e : A2 = ∅ := Finset.card_eq_zero.mp hk0
        have hS2_0 : S2 = 0 := by dsimp only [S2]; rw [hA2e, Finset.sum_empty]
        have hA2c : (A2.card : ℝ) = 0 := by exact_mod_cast hk0
        have hA1c : (A1.card : ℝ) = 3 := by exact_mod_cast (show A1.card = 3 by omega)
        have hcert := l7b_B1_k0 hs0 hs13
        have hid : 1037875000 * (L1sa * s + 3 * L1sb - (R2a * (43 / 250 : ℝ) + R2b + Ra * (1 - s - 43 / 250) + 3 * Rb)) =
            227268750000 * s ^ 2 - 160603245000 * s + 28948026389 := by
          dsimp only [L1sa, L1sb, R2a, R2b, Ra, Rb]; ring
        have hS1_eq : S1 = s := by linarith only [hS12, hS2_0]
        rw [hS2_0, hA2c, hA1c, hS1_eq] at hLHS
        have hrew : L2a * 0 + 0 * L2b + (L1sa * s + 3 * L1sb) = L1sa * s + 3 * L1sb := by ring
        linarith only [hLHS, hRHS, hcert, hid, hrew]
      · have hA2c : (A2.card : ℝ) = 1 := by exact_mod_cast hk1
        have hA1c : (A1.card : ℝ) = 2 := by exact_mod_cast (show A1.card = 2 by omega)
        rw [hA2c] at hS2_hi
        have hstep : (L2a - L1sa) * (1 / 6 : ℝ) ≤ (L2a - L1sa) * S2 := by nlinarith only [hL2s_neg, hS2_hi]
        have hcert := l7b_B1_k1 hs0 hs13
        have hid : 1037875000 * (L2a * (1 / 6 : ℝ) + L2b + L1sa * (s - 1 / 6) + 2 * L1sb -
            (R2a * (43 / 250 : ℝ) + R2b + Ra * (1 - s - 43 / 250) + 3 * Rb)) =
            227268750000 * s ^ 2 - 146892370000 * s + 24031776389 := by
          dsimp only [L2a, L2b, L1sa, L1sb, R2a, R2b, Ra, Rb]; ring
        have hS1_eq : S1 = s - S2 := by linarith only [hS12]
        rw [hA2c, hA1c, hS1_eq] at hLHS
        have hrew : (L2a * S2 + 1 * L2b + (L1sa * (s - S2) + 2 * L1sb)) -
            (L2a * (1 / 6 : ℝ) + L2b + L1sa * (s - 1 / 6) + 2 * L1sb) =
            (L2a - L1sa) * S2 - (L2a - L1sa) * (1 / 6 : ℝ) := by ring
        linarith only [hLHS, hRHS, hstep, hcert, hid, hrew]
      · have hA2c : (A2.card : ℝ) = 2 := by exact_mod_cast hk2
        have hA1c : (A1.card : ℝ) = 1 := by exact_mod_cast (show A1.card = 1 by omega)
        rw [hA1c] at hS1_lo
        have hstep : (L2a - L1sa) * (s - 1 / 25) ≤ (L2a - L1sa) * S2 := by nlinarith only [hL2s_neg, hS12, hS1_lo]
        have hcert := l7b_B1_k2 hs0 hs13
        have hid : 1037875000 * (L2a * (s - 1 / 25) + 2 * L2b + L1sa * (1 / 25 : ℝ) + L1sb -
            (R2a * (43 / 250 : ℝ) + R2b + Ra * (1 - s - 43 / 250) + 3 * Rb)) =
            803125500000 * s ^ 2 - 554650515000 * s + 96202326389 := by
          dsimp only [L2a, L2b, L1sa, L1sb, R2a, R2b, Ra, Rb]; ring
        have hS1_eq : S1 = s - S2 := by linarith only [hS12]
        rw [hA2c, hA1c, hS1_eq] at hLHS
        have hrew : (L2a * S2 + 2 * L2b + (L1sa * (s - S2) + 1 * L1sb)) -
            (L2a * (s - 1 / 25) + 2 * L2b + L1sa * (1 / 25 : ℝ) + L1sb) =
            (L2a - L1sa) * S2 - (L2a - L1sa) * (s - 1 / 25) := by ring
        linarith only [hLHS, hRHS, hstep, hcert, hid, hrew]
      · have hA2c : (A2.card : ℝ) = 3 := by exact_mod_cast hk3
        rw [hA2c] at hS2_lo
        have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg (fun a _ => hp a)
        linarith only [hS12, hS2_lo, hS1_nn, hs13]
    · -- Case B2: 1/3 < s ≤ 1/2 (use L1t)
      push_neg at hs13
      have hs13' : 1 / 3 ≤ s := le_of_lt hs13
      have hLHS : L2a * S2 + (A2.card : ℝ) * L2b + (L1ta * S1 + (A1.card : ℝ) * L1tb) ≤
          ∑ a ∈ S, qt6 (p a) * (15 * s - 12 * p a - 3) := by
        rw [← hunion, Finset.sum_union hdisj]
        have hB1 : L1ta * S1 + (A1.card : ℝ) * L1tb ≤ ∑ a ∈ A1, qt6 (p a) * (15 * s - 12 * p a - 3) := by
          calc L1ta * S1 + (A1.card : ℝ) * L1tb = ∑ a ∈ A1, (L1ta * p a + L1tb) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ a ∈ A1, qt6 (p a) * (15 * s - 12 * p a - 3) :=
                Finset.sum_le_sum (fun a ha => l7b_phiL_ge_L1t (le_of_not_gt (Finset.mem_filter.mp ha).2) hs13')
        linarith only [hB2_gen, hB1]
      have hk_cases : A2.card = 0 ∨ A2.card = 1 ∨ A2.card = 2 ∨ A2.card = 3 := by omega
      rcases hk_cases with hk0 | hk1 | hk2 | hk3
      · have hA2e : A2 = ∅ := Finset.card_eq_zero.mp hk0
        have hS2_0 : S2 = 0 := by dsimp only [S2]; rw [hA2e, Finset.sum_empty]
        have hA2c : (A2.card : ℝ) = 0 := by exact_mod_cast hk0
        have hA1c : (A1.card : ℝ) = 3 := by exact_mod_cast (show A1.card = 3 by omega)
        rw [hA1c] at hS1_hi
        have hcert := l7b_B2_k0 hs13' (by linarith only [hS12, hS2_0, hS1_hi])
        have hid : 1037875000 * (L1ta * s + 3 * L1tb - (R2a * (43 / 250 : ℝ) + R2b + Ra * (1 - s - 43 / 250) + 3 * Rb)) =
            332968125000 * s ^ 2 - 251144182500 * s + 47383963889 := by
          dsimp only [L1ta, L1tb, R2a, R2b, Ra, Rb]; ring
        have hS1_eq : S1 = s := by linarith only [hS12, hS2_0]
        rw [hS2_0, hA2c, hA1c, hS1_eq] at hLHS
        have hrew : L2a * 0 + 0 * L2b + (L1ta * s + 3 * L1tb) = L1ta * s + 3 * L1tb := by ring
        linarith only [hLHS, hRHS, hcert, hid, hrew]
      · have hA2c : (A2.card : ℝ) = 1 := by exact_mod_cast hk1
        have hA1c : (A1.card : ℝ) = 2 := by exact_mod_cast (show A1.card = 2 by omega)
        rw [hA2c] at hS2_lo hS2_hi
        by_cases hs_r2 : s ≤ 55 / 151
        · have hL2_neg : L2a - L1ta ≤ 0 := by dsimp only [L2a, L1ta]; linarith
          have hstep : (L2a - L1ta) * (1 / 6 : ℝ) ≤ (L2a - L1ta) * S2 := by nlinarith only [hL2_neg, hS2_hi]
          have hcert := l7b_B2_k1_lo hs13' hs_r2
          have hid : 1037875000 * (L2a * (1 / 6 : ℝ) + L2b + L1ta * (s - 1 / 6) + 2 * L1tb -
              (R2a * (43 / 250 : ℝ) + R2b + Ra * (1 - s - 43 / 250) + 3 * Rb)) =
              332968125000 * s ^ 2 - 236613932500 * s + 42194588889 := by
            dsimp only [L2a, L2b, L1ta, L1tb, R2a, R2b, Ra, Rb]; ring
          have hS1_eq : S1 = s - S2 := by linarith only [hS12]
          rw [hA2c, hA1c, hS1_eq] at hLHS
          have hrew : (L2a * S2 + 1 * L2b + (L1ta * (s - S2) + 2 * L1tb)) -
              (L2a * (1 / 6 : ℝ) + L2b + L1ta * (s - 1 / 6) + 2 * L1tb) =
              (L2a - L1ta) * S2 - (L2a - L1ta) * (1 / 6 : ℝ) := by ring
          linarith only [hLHS, hRHS, hstep, hcert, hid, hrew]
        · push_neg at hs_r2
          have hL2_pos : 0 ≤ L2a - L1ta := by dsimp only [L2a, L1ta]; linarith
          have hstep : (L2a - L1ta) * (1 / 7 : ℝ) ≤ (L2a - L1ta) * S2 := by nlinarith only [hL2_pos, hS2_lo]
          have hcert := l7b_B2_k1_hi (le_of_lt hs_r2) hs1
          have hid : 7265125000 * (L2a * (1 / 7 : ℝ) + L2b + L1ta * (s - 1 / 7) + 2 * L1tb -
              (R2a * (43 / 250 : ℝ) + R2b + Ra * (1 - s - 43 / 250) + 3 * Rb)) =
              2330776875000 * s ^ 2 - 1734657090000 * s + 323903684723 := by
            dsimp only [L2a, L2b, L1ta, L1tb, R2a, R2b, Ra, Rb]; ring
          have hS1_eq : S1 = s - S2 := by linarith only [hS12]
          rw [hA2c, hA1c, hS1_eq] at hLHS
          have hrew : (L2a * S2 + 1 * L2b + (L1ta * (s - S2) + 2 * L1tb)) -
              (L2a * (1 / 7 : ℝ) + L2b + L1ta * (s - 1 / 7) + 2 * L1tb) =
              (L2a - L1ta) * S2 - (L2a - L1ta) * (1 / 7 : ℝ) := by ring
          linarith only [hLHS, hRHS, hstep, hcert, hid, hrew]
      · have hA2c : (A2.card : ℝ) = 2 := by exact_mod_cast hk2
        have hA1c : (A1.card : ℝ) = 1 := by exact_mod_cast (show A1.card = 1 by omega)
        rw [hA2c] at hS2_lo; rw [hA1c] at hS1_lo
        by_cases hs_r2 : s ≤ 55 / 151
        · have hL2_neg : L2a - L1ta ≤ 0 := by dsimp only [L2a, L1ta]; linarith
          have hstep : (L2a - L1ta) * (s - 1 / 25) ≤ (L2a - L1ta) * S2 := by nlinarith only [hL2_neg, hS12, hS1_lo]
          have hcert := l7b_B2_k2_lo hs13' hs_r2
          have hid : 1037875000 * (L2a * (s - 1 / 25) + 2 * L2b + L1ta * (1 / 25 : ℝ) + L1tb -
              (R2a * (43 / 250 : ℝ) + R2b + Ra * (1 - s - 43 / 250) + 3 * Rb)) =
              803125500000 * s ^ 2 - 568858477500 * s + 100938313889 := by
            dsimp only [L2a, L2b, L1ta, L1tb, R2a, R2b, Ra, Rb]; ring
          have hS1_eq : S1 = s - S2 := by linarith only [hS12]
          rw [hA2c, hA1c, hS1_eq] at hLHS
          have hrew : (L2a * S2 + 2 * L2b + (L1ta * (s - S2) + 1 * L1tb)) -
              (L2a * (s - 1 / 25) + 2 * L2b + L1ta * (1 / 25 : ℝ) + L1tb) =
              (L2a - L1ta) * S2 - (L2a - L1ta) * (s - 1 / 25) := by ring
          linarith only [hLHS, hRHS, hstep, hcert, hid, hrew]
        · push_neg at hs_r2
          have hL2_pos : 0 ≤ L2a - L1ta := by dsimp only [L2a, L1ta]; linarith
          have hstep : (L2a - L1ta) * (2 / 7 : ℝ) ≤ (L2a - L1ta) * S2 := by nlinarith only [hL2_pos, hS2_lo]
          have hcert := l7b_B2_k2_hi (le_of_lt hs_r2) hs1
          have hid : 7265125000 * (L2a * (2 / 7 : ℝ) + 2 * L2b + L1ta * (s - 2 / 7) + L1tb -
              (R2a * (43 / 250 : ℝ) + R2b + Ra * (1 - s - 43 / 250) + 3 * Rb)) =
              2330776875000 * s ^ 2 - 1711304902500 * s + 316119622223 := by
            dsimp only [L2a, L2b, L1ta, L1tb, R2a, R2b, Ra, Rb]; ring
          have hS1_eq : S1 = s - S2 := by linarith only [hS12]
          rw [hA2c, hA1c, hS1_eq] at hLHS
          have hrew : (L2a * S2 + 2 * L2b + (L1ta * (s - S2) + 1 * L1tb)) -
              (L2a * (2 / 7 : ℝ) + 2 * L2b + L1ta * (s - 2 / 7) + L1tb) =
              (L2a - L1ta) * S2 - (L2a - L1ta) * (2 / 7 : ℝ) := by ring
          linarith only [hLHS, hRHS, hstep, hcert, hid, hrew]
      · have hA1e : A1 = ∅ := Finset.card_eq_zero.mp (by omega)
        have hS1_0 : S1 = 0 := by dsimp only [S1]; rw [hA1e, Finset.sum_empty]
        have hA2c : (A2.card : ℝ) = 3 := by exact_mod_cast hk3
        have hA1c : (A1.card : ℝ) = 0 := by exact_mod_cast (show A1.card = 0 by omega)
        rw [hA2c] at hS2_lo
        have hcert := l7b_B2_k3 (by linarith only [hS12, hS1_0, hS2_lo]) hs1
        have hid : 1037875000 * (L2a * s + 3 * L2b - (R2a * (43 / 250 : ℝ) + R2b + Ra * (1 - s - 43 / 250) + 3 * Rb)) =
            803125500000 * s ^ 2 - 613881495000 * s + 117440526389 := by
          dsimp only [L2a, L2b, R2a, R2b, Ra, Rb]; ring
        have hS2_eq : S2 = s := by linarith only [hS12, hS1_0]
        rw [hS1_0, hA2c, hA1c, hS2_eq] at hLHS
        have hrew : L2a * s + 3 * L2b + (L1ta * 0 + 0 * L1tb) = L2a * s + 3 * L2b := by ring
        linarith only [hLHS, hRHS, hcert, hid, hrew]

/-- Universal `R_{d-1}(S) ≤ (d - 2) / (3 d)` bound for Lemma 5 across all `d ≥ 6`, `S ∈ [1/3, 4/9)`. -/
lemma lemma5_Rd_bound_dge6 {d : ℕ} (hd : 6 ≤ d) {S : ℝ} (hS_lo : 1 / 3 ≤ S) (hS_hi : S < 4 / 9) :
    (((d - 1 : ℕ) : ℝ) * (1 - S) * (9 - 18 * S) +
      (5 - 9 * S) * (((d - 1 : ℕ) : ℝ) - 6 + 6 * S)) /
    (9 * (1 - S) * (((d - 1 : ℕ) : ℝ) - 6 + 6 * S + 5 * ((d - 1 : ℕ) : ℝ) * (1 - 2 * S))) ≤
    ((d : ℝ) - 2) / (3 * (d : ℝ)) := by
  have hd6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have h1 : 1 ≤ d := by omega
    rw [Nat.cast_sub h1]; simp
  rw [hcast]
  have hden1 : 0 < 9 * (1 - S) * ((d : ℝ) - 1 - 6 + 6 * S + 5 * ((d : ℝ) - 1) * (1 - 2 * S)) := by
    have : 0 < 1 - S := by linarith
    have : 0 < 1 - 2 * S := by linarith
    have : 0 < (d : ℝ) - 1 - 6 + 6 * S := by nlinarith
    have : 0 < 5 * ((d : ℝ) - 1) * (1 - 2 * S) := by nlinarith
    positivity
  have hden2 : 0 < 3 * (d : ℝ) := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  let u : ℝ := (d : ℝ) - 6
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hid : ((d : ℝ) - 2) * (9 * (1 - S) * ((d : ℝ) - 1 - 6 + 6 * S + 5 * ((d : ℝ) - 1) * (1 - 2 * S))) -
      (((d : ℝ) - 1) * (1 - S) * (9 - 18 * S) + (5 - 9 * S) * ((d : ℝ) - 1 - 6 + 6 * S)) * (3 * (d : ℝ)) =
      12 * ((3 * (S - 1 / 2) ^ 2 + 1 / 4) * u ^ 2 +
            (27 * (S - 7 / 18) ^ 2 + 11 / 12) * u +
            6 * (13 * (S - 5 / 13) ^ 2 + 1 / 13)) := by dsimp only [u]; ring
  have hnn : 0 ≤ 12 * ((3 * (S - 1 / 2) ^ 2 + 1 / 4) * u ^ 2 +
      (27 * (S - 7 / 18) ^ 2 + 11 / 12) * u +
      6 * (13 * (S - 5 / 13) ^ 2 + 1 / 13)) := by positivity
  linarith only [hid, hnn]

/-- Complete upper bound for  (): every sorted centered simplex achieves . -/
lemma lemma_d6_upper
    (p : Fin 7 → ℝ) (y : Fin 7 → Fin 6 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0) :
    ∃ J : Fin 3 → Fin 7,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (2 / 9 : ℝ) * ∑ i, p i * normSq (y i) := by
  have hV : 0 ≤ ∑ i, p i * normSq (y i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _)))
  by_cases hheavy : 4 / 9 ≤ p 0 ∨ 2 / 9 ≤ p 1
  · obtain ⟨J, hJ⟩ := lemma1_upward_star (d := 6) (by omega) p y hp hp_sum hsort hcenter hheavy
    exact ⟨J, le_trans hJ (by nlinarith)⟩
  · push_neg at hheavy
    rcases hheavy with ⟨hp0_49, hp1_29⟩
    by_cases hp1_ge : 1 / 6 ≤ p 1
    · by_cases hS : 4 / 9 ≤ p 0 + p 1
      · obtain ⟨J, hJ⟩ := lemma2_A2 (d := 6) (by omega) p y hp hp_sum hcenter hp0_49 hp1_ge hp1_29 hS
        exact ⟨J, le_trans hJ (by nlinarith)⟩
      · push_neg at hS
        by_cases hp2_ge : 1 / 6 ≤ p 2
        · obtain ⟨J, hJ⟩ := lemma4_A3 (d := 6) (by omega) p y hp hp_sum hsort hcenter hS hp2_ge
          exact ⟨J, le_trans hJ (by nlinarith)⟩
        · push_neg at hp2_ge
          have hρ := lemma5_Rd_bound_dge6 (d := 6) (le_refl 6) (S := p 0 + p 1)
            (by linarith [hsort 0 1 (by decide)]) hS
          have h29 : (((6 : ℕ) : ℝ) - 2) / (3 * ((6 : ℕ) : ℝ)) = 2 / 9 := by norm_num
          rw [h29] at hρ
          exact lemma5_pin01 (d := 6) (by omega) p y hp hp_sum hsort hcenter hS hp1_ge hp2_ge hρ
    · push_neg at hp1_ge
      by_cases hp0_518 : 5 / 18 ≤ p 0
      · have hρ := Rd_bound_dge6 (d := 6) (le_refl 6) (p0 := p 0) hp0_49
        have h29 : (((6 : ℕ) : ℝ) - 2) / (3 * ((6 : ℕ) : ℝ)) = 2 / 9 := by norm_num
        rw [h29] at hρ
        exact lemma3_uncapped_pin0 (d := 6) (by omega) p y hp hp_sum hsort hcenter hp0_518 hp0_49 hp1_ge hρ
      · push_neg at hp0_518
        by_cases hp0_43 : 43 / 250 ≤ p 0
        · exact lemma6_d6 p y hp hp_sum hsort hcenter (by linarith) (le_of_lt hp0_518) hp1_ge
        · push_neg at hp0_43
          by_cases hp0_16 : p 0 ≤ 1 / 6
          · exact lemma7a_d6 p y hp hp_sum hsort hcenter hp0_16
          · push_neg at hp0_16
            by_cases hp6_le : p 6 ≤ 1 / 25
            · exact lemma6b_d6 p y hp hp_sum hsort hcenter (le_of_lt hp0_16) (by linarith) hp1_ge (by linarith)
            · push_neg at hp6_le
              exact lemma7b_d6 p y hp hp_sum hsort hcenter hp0_16 (le_of_lt hp0_43) hp1_ge hp6_le


lemma l6_cert_d7e_g1_B1 {p0 x : ℝ} (hlo : (161 / 1000 : ℝ) ≤ p0) (hhi : p0 ≤ (81 / 500 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (29 / 20 : ℝ) * x + ((4 - 9 * p0) / 4 * (19 / 10 : ℝ) - p0 / 2 - (29 / 20 : ℝ) * (1 - p0)) / 7 ≤ (1 - 3 * x) * x / (1 - 6 * x) := by
  have hden_d : 0 < 1 - 6 * x := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (1596) * x ^ 2 + (-798*p0 - 18) * x + (133*p0 - 18) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (161 / 1000 : ℝ); let v := (81 / 500 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 133*p0 - 18 = ((3413 / 1000 : ℝ) * v + (1773 / 500 : ℝ) * u) / (1 / 1000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have h16 : (1596 : ℝ) / 36 + (-798*p0 - 18) / 6 + (133*p0 - 18) = 70/3 := by ring
      rw [h16]
      norm_num
    · intro _ _ _
      have hdisc : 4 * (1596) * (133*p0 - 18) - (-798*p0 - 18) ^ 2 = -636804*p0 ^ 2 + 820344*p0 - 115236 := by ring
      rw [hdisc]
      let u := p0 - (161 / 1000 : ℝ); let v := (81 / 500 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -636804*p0 ^ 2 + 820344*p0 - 115236 = ((83196879 / 250000 : ℝ) * v ^ 2 + (80054259 / 62500 : ℝ) * v * u + (59215239 / 62500 : ℝ) * u ^ 2) / (1 / 1000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hid : (1 - 3 * x) * x - ((29 / 20 : ℝ) * x + ((4 - 9 * p0) / 4 * (19 / 10 : ℝ) - p0 / 2 - (29 / 20 : ℝ) * (1 - p0)) / 7) * (1 - 6 * x) = ((1596) * x ^ 2 + (-798*p0 - 18) * x + (133*p0 - 18)) / 280 := by ring
  linarith only [hpoly, hid]

lemma l6_cert_d7e_g1_B2 {p0 x : ℝ} (hlo : (161 / 1000 : ℝ) ≤ p0) (hhi : p0 ≤ (81 / 500 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    (29 / 20 : ℝ) * x + ((4 - 9 * p0) / 4 * (19 / 10 : ℝ) - p0 / 2 - (29 / 20 : ℝ) * (1 - p0)) / 7 ≤ (1 - 3 * x) * (19 / 10 : ℝ) * x / (2 * (1 - 2 * p0 - 2 * x)) := by
  have hden_d : 0 < 2 * (1 - 2 * p0 - 2 * x) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (14) * x ^ 2 + (546*p0 - 104) * x + (-266*p0 ^ 2 + 169*p0 - 18) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (161 / 1000 : ℝ); let v := (81 / 500 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -266*p0 ^ 2 + 169*p0 - 18 = ((1157007 / 500000 : ℝ) * v ^ 2 + (294461 / 62500 : ℝ) * v * u + (299637 / 125000 : ℝ) * u ^ 2) / (1 / 1000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have h16 : (14 : ℝ) / 36 + (546*p0 - 104) / 6 + (-266*p0 ^ 2 + 169*p0 - 18) = -266*p0 ^ 2 + 260*p0 - 629/18 := by ring
      rw [h16]
      let u := p0 - (161 / 1000 : ℝ); let v := (81 / 500 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -266*p0 ^ 2 + 260*p0 - 629/18 = ((92563 / 4500000 : ℝ) * v ^ 2 + (242423 / 1125000 : ℝ) * v * u + (218983 / 1125000 : ℝ) * u ^ 2) / (1 / 1000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro _ _ hv
      exfalso
      have hneg : 0 ≤ -(2 * (14) * (1 / 6 : ℝ) + (546*p0 - 104)) := by
        have : -(2 * (14) * (1 / 6 : ℝ) + (546*p0 - 104)) = 298/3 - 546*p0 := by ring
        rw [this]
        let u := p0 - (161 / 1000 : ℝ); let v := (81 / 500 : ℝ) - p0
        have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
        have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
        have hbern : 298/3 - 546*p0 = ((17141 / 1500 : ℝ) * v + (8161 / 750 : ℝ) * u) / (1 / 1000 : ℝ) := by dsimp only [u, v]; ring
        rw [hbern]; positivity
      linarith only [hv, hneg]
  have hid : (1 - 3 * x) * (19 / 10 : ℝ) * x - ((29 / 20 : ℝ) * x + ((4 - 9 * p0) / 4 * (19 / 10 : ℝ) - p0 / 2 - (29 / 20 : ℝ) * (1 - p0)) / 7) * (2 * (1 - 2 * p0 - 2 * x)) = ((14) * x ^ 2 + (546*p0 - 104) * x + (-266*p0 ^ 2 + 169*p0 - 18)) / 140 := by ring
  linarith only [hpoly, hid]

lemma l6_cert_d7e_g2_B1 {p0 x : ℝ} (hlo : (161 / 1000 : ℝ) ≤ p0) (hhi : p0 ≤ (81 / 500 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    3 * x + ((2 - (9 * (5 / 21 : ℝ) * (1 - p0) - 1) * (19 / 10 : ℝ)) / (18 * (5 / 21 : ℝ) - 4) - 3 * (1 - p0)) / 7 ≤ x / (1 - 6 * x) := by
  have hden_d : 0 < 1 - 6 * x := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (2520) * x ^ 2 + (2070*p0 - 712) * x + (72 - 345*p0) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (161 / 1000 : ℝ); let v := (81 / 500 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 72 - 345*p0 = ((3291 / 200 : ℝ) * v + (1611 / 100 : ℝ) * u) / (1 / 1000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have h16 : (2520 : ℝ) / 36 + (2070*p0 - 712) / 6 + (72 - 345*p0) = 70/3 := by ring
      rw [h16]
      norm_num
    · intro _ _ _
      have hdisc : 4 * (2520) * (72 - 345*p0) - (2070*p0 - 712) ^ 2 = -4284900*p0 ^ 2 - 529920*p0 + 218816 := by ring
      rw [hdisc]
      let u := p0 - (161 / 1000 : ℝ); let v := (81 / 500 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -4284900*p0 ^ 2 - 529920*p0 + 218816 = ((224299871 / 10000 : ℝ) * v ^ 2 + (107375791 / 2500 : ℝ) * v * u + (51290111 / 2500 : ℝ) * u ^ 2) / (1 / 1000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hid : x - (3 * x + ((2 - (9 * (5 / 21 : ℝ) * (1 - p0) - 1) * (19 / 10 : ℝ)) / (18 * (5 / 21 : ℝ) - 4) - 3 * (1 - p0)) / 7) * (1 - 6 * x) = ((2520) * x ^ 2 + (2070*p0 - 712) * x + (72 - 345*p0)) / 140 := by ring
  linarith only [hpoly, hid]

lemma l6_cert_d7e_g2_B2 {p0 x : ℝ} (hlo : (161 / 1000 : ℝ) ≤ p0) (hhi : p0 ≤ (81 / 500 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    3 * x + ((2 - (9 * (5 / 21 : ℝ) * (1 - p0) - 1) * (19 / 10 : ℝ)) / (18 * (5 / 21 : ℝ) - 4) - 3 * (1 - p0)) / 7 ≤ (19 / 10 : ℝ) * x / (2 * (1 - 2 * p0 - 2 * x)) := by
  have hden_d : 0 < 2 * (1 - 2 * p0 - 2 * x) := by nlinarith only [hlo, hhi, hx0, hx1]
  rw [le_div_iff₀ hden_d]
  have hpoly : 0 ≤ (840) * x ^ 2 + (1530*p0 - 431) * x + (690*p0 ^ 2 - 489*p0 + 72) := by
    refine quad_nonneg_on_zero_sixth hx0 (le_of_lt hx1) ?_ ?_ ?_
    · let u := p0 - (161 / 1000 : ℝ); let v := (81 / 500 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 690*p0 ^ 2 - 489*p0 + 72 = ((1115649 / 100000 : ℝ) * v ^ 2 + (275577 / 12500 : ℝ) * v * u + (272259 / 25000 : ℝ) * u ^ 2) / (1 / 1000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · have h16 : (840 : ℝ) / 36 + (1530*p0 - 431) / 6 + (690*p0 ^ 2 - 489*p0 + 72) = 690*p0 ^ 2 - 234*p0 + 47/2 := by ring
      rw [h16]
      let u := p0 - (161 / 1000 : ℝ); let v := (81 / 500 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : 690*p0 ^ 2 - 234*p0 + 47/2 = ((371149 / 100000 : ℝ) * v ^ 2 + (185279 / 25000 : ℝ) * v * u + (92509 / 25000 : ℝ) * u ^ 2) / (1 / 1000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
    · intro _ _ _
      have hdisc : 4 * (840) * (690*p0 ^ 2 - 489*p0 + 72) - (1530*p0 - 431) ^ 2 = -22500*p0 ^ 2 - 324180*p0 + 56159 := by ring
      rw [hdisc]
      let u := p0 - (161 / 1000 : ℝ); let v := (81 / 500 : ℝ) - p0
      have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlo]
      have hv : 0 ≤ v := by dsimp only [v]; linarith only [hhi]
      have hbern : -22500*p0 ^ 2 - 324180*p0 + 56159 = ((1353119 / 400 : ℝ) * v ^ 2 + (643417 / 100 : ℝ) * v * u + (61027 / 20 : ℝ) * u ^ 2) / (1 / 1000000 : ℝ) := by dsimp only [u, v]; ring
      rw [hbern]; positivity
  have hid : (19 / 10 : ℝ) * x - (3 * x + ((2 - (9 * (5 / 21 : ℝ) * (1 - p0) - 1) * (19 / 10 : ℝ)) / (18 * (5 / 21 : ℝ) - 4) - 3 * (1 - p0)) / 7) * (2 * (1 - 2 * p0 - 2 * x)) = ((840) * x ^ 2 + (1530*p0 - 431) * x + (690*p0 ^ 2 - 489*p0 + 72)) / 70 := by ring
  linarith only [hpoly, hid]


/-! ### Wave 3A: `lemma6_d7_extra`, Lemma 9 (`d ≥ 10` i.i.d.-tail), and Lemma 8 SPD Core -/

lemma lemma6_d7_extra
    (p : Fin 8 → ℝ) (y : Fin 8 → Fin 7 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsort : ∀ i j, i ≤ j → p j ≤ p i) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp0_lo : (161 / 1000 : ℝ) ≤ p 0) (hp0_hi : p 0 ≤ 162 / 1000) (hp1_lt : p 1 < 1 / 6) :
    ∃ J : Fin 3 → Fin 8,
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤ (5 / 21 : ℝ) * ∑ i, p i * normSq (y i) :=
  lemma6_fixed_A (d := 7) (le_refl 7) p y hp hp_sum hsort hcenter (by linarith : p 0 ≤ 5 / 18) hp1_lt
    (19 / 10) (5 / 21) (29 / 20) 3 (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by simpa using l6_cert_d7e_g1_B1 hp0_lo (by linarith : p 0 ≤ 81 / 500) hx0 hx1)
    (fun x hx0 hx1 => by simpa using l6_cert_d7e_g1_B2 hp0_lo (by linarith : p 0 ≤ 81 / 500) hx0 hx1)
    (fun x hx0 hx1 => by simpa using l6_cert_d7e_g2_B1 hp0_lo (by linarith : p 0 ≤ 81 / 500) hx0 hx1)
    (fun x hx0 hx1 => by simpa using l6_cert_d7e_g2_B2 hp0_lo (by linarith : p 0 ≤ 81 / 500) hx0 hx1)

/-- Exact 1D coordinate expectations for the `K = 0, 1, 2` i.i.d.-tail distributions (Lemma 9). -/
lemma iid_tail_coord_identities {d : ℕ}
    (p z : Fin (d + 1) → ℝ) (hp_sum : ∑ i, p i = 1) (hcenter : ∑ i, p i * z i = 0)
    (i0 : Fin (d + 1)) (hp0_lt : p i0 < 1) :
    let p0 := p i0
    let T := Finset.univ.erase i0
    let q : Fin (d + 1) → ℝ := fun j => if j ∈ T then p j / (1 - p0) else 0
    let V : ℝ := ∑ i, p i * z i ^ 2
    (∑ j ∈ T, ∑ k ∈ T, ∑ l ∈ T, q j * q k * q l * ((z j + z k + z l) / 3) ^ 2 =
      (1 / (3 * (1 - p0))) * V + (p0 * (3 * p0 - 1) / (3 * (1 - p0) ^ 2)) * z i0 ^ 2) ∧
    (∑ j ∈ T, ∑ k ∈ T, q j * q k * ((z i0 + z j + z k) / 3) ^ 2 =
      (2 / (9 * (1 - p0))) * V + ((9 * p0 ^ 2 - 8 * p0 + 1) / (9 * (1 - p0) ^ 2)) * z i0 ^ 2) ∧
    (∑ j ∈ T, q j * ((z i0 + z i0 + z j) / 3) ^ 2 =
      (1 / (9 * (1 - p0))) * V + ((4 - 9 * p0) / (9 * (1 - p0))) * z i0 ^ 2) := by
  intro p0 T q V
  have h1m : 0 < 1 - p0 := by dsimp only [p0]; linarith
  have h1m_ne : 1 - p0 ≠ 0 := ne_of_gt h1m
  have hT_p : ∑ j ∈ T, p j = 1 - p0 := by
    have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i0)
    linarith only [this, hp_sum]
  have hT_y : ∑ j ∈ T, p j * z j = -(p0 * z i0) := by
    have := Finset.add_sum_erase Finset.univ (fun i => p i * z i) (Finset.mem_univ i0)
    linarith only [this, hcenter]
  have hT_sq : ∑ j ∈ T, p j * z j ^ 2 = V - p0 * z i0 ^ 2 := by
    have := Finset.add_sum_erase Finset.univ (fun i => p i * z i ^ 2) (Finset.mem_univ i0)
    linarith only [this]
  have hq_sum : ∑ j ∈ T, q j = 1 := by
    have h1 : ∀ j ∈ T, q j = (1 / (1 - p0)) * p j := fun j hj => by dsimp only [q]; rw [if_pos hj]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hT_p]; field_simp [h1m_ne]
  have hq_y : ∑ j ∈ T, q j * z j = -(p0 / (1 - p0)) * z i0 := by
    have h1 : ∀ j ∈ T, q j * z j = (1 / (1 - p0)) * (p j * z j) := fun j hj => by
      dsimp only [q]; rw [if_pos hj]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hT_y]; ring
  have hq_sq : ∑ j ∈ T, q j * z j ^ 2 = (V - p0 * z i0 ^ 2) / (1 - p0) := by
    have h1 : ∀ j ∈ T, q j * z j ^ 2 = (1 / (1 - p0)) * (p j * z j ^ 2) := fun j hj => by
      dsimp only [q]; rw [if_pos hj]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hT_sq]; ring
  refine ⟨?_, ?_, ?_⟩
  · -- K = 0
    have h1 : ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T,
        q j * q k * q l * ((z j + z k + z l) / 3) ^ 2 =
        (1 / 9 : ℝ) * ((q j * z j ^ 2) * q k * q l + q j * (q k * z k ^ 2) * q l + q j * q k * (q l * z l ^ 2) +
          2 * (q j * z j) * (q k * z k) * q l + 2 * (q j * z j) * q k * (q l * z l) +
          2 * q j * (q k * z k) * (q l * z l)) := fun _ _ _ _ _ _ => by ring
    have hsum3 : ∀ a b c : Fin (d + 1) → ℝ,
        ∑ j ∈ T, ∑ k ∈ T, ∑ l ∈ T, a j * b k * c l = (∑ j ∈ T, a j) * (∑ k ∈ T, b k) * (∑ l ∈ T, c l) := by
      intro a b c
      calc ∑ j ∈ T, ∑ k ∈ T, ∑ l ∈ T, a j * b k * c l
          = ∑ j ∈ T, ∑ k ∈ T, (a j * b k) * (∑ l ∈ T, c l) := Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm))
        _ = ∑ j ∈ T, (a j * ∑ k ∈ T, b k) * (∑ l ∈ T, c l) := Finset.sum_congr rfl (fun j _ => by rw [← Finset.sum_mul, ← Finset.mul_sum])
        _ = (∑ j ∈ T, a j) * (∑ k ∈ T, b k) * (∑ l ∈ T, c l) := by rw [← Finset.sum_mul, ← Finset.sum_mul]
    have h2 : ∀ a b c : Fin (d + 1) → ℝ,
        ∑ j ∈ T, ∑ k ∈ T, ∑ l ∈ T, 2 * a j * b k * c l = 2 * ((∑ j ∈ T, a j) * (∑ k ∈ T, b k) * (∑ l ∈ T, c l)) := by
      intro a b c
      have : ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, 2 * a j * b k * c l = 2 * (a j * b k * c l) := fun _ _ _ _ _ _ => by ring
      rw [Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun l hl => this j hj k hk l hl)))]
      calc ∑ j ∈ T, ∑ k ∈ T, ∑ l ∈ T, 2 * (a j * b k * c l)
          = ∑ j ∈ T, ∑ k ∈ T, 2 * ∑ l ∈ T, a j * b k * c l :=
            Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm))
        _ = ∑ j ∈ T, 2 * ∑ k ∈ T, ∑ l ∈ T, a j * b k * c l :=
            Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
        _ = 2 * ∑ j ∈ T, ∑ k ∈ T, ∑ l ∈ T, a j * b k * c l := (Finset.mul_sum _ _ _).symm
        _ = 2 * ((∑ j ∈ T, a j) * (∑ k ∈ T, b k) * (∑ l ∈ T, c l)) := by rw [hsum3]
    rw [Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun l hl => h1 j hj k hk l hl)))]
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsum3, hsum3, hsum3, h2, h2, h2, hq_sum, hq_y, hq_sq]
    field_simp [h1m_ne]; ring
  · -- K = 1
    have h1 : ∀ j ∈ T, ∀ k ∈ T,
        q j * q k * ((z i0 + z j + z k) / 3) ^ 2 =
        (1 / 9 : ℝ) * (z i0 ^ 2 * (q j * q k) + (q j * z j ^ 2) * q k + q j * (q k * z k ^ 2) +
          2 * z i0 * ((q j * z j) * q k) + 2 * z i0 * (q j * (q k * z k)) +
          2 * ((q j * z j) * (q k * z k))) := fun _ _ _ _ => by ring
    have hsum2 : ∀ a b : Fin (d + 1) → ℝ,
        ∑ j ∈ T, ∑ k ∈ T, a j * b k = (∑ j ∈ T, a j) * (∑ k ∈ T, b k) := by
      intro a b; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun k hk => h1 j hj k hk))]
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hq_sum, hq_y, hq_sq]
    field_simp [h1m_ne]; ring
  · -- K = 2
    have h1 : ∀ j ∈ T, q j * ((z i0 + z i0 + z j) / 3) ^ 2 =
        (1 / 9 : ℝ) * (4 * z i0 ^ 2 * q j + 4 * z i0 * (q j * z j) + q j * z j ^ 2) := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hq_sum, hq_y, hq_sq]
    field_simp [h1m_ne]; ring

/-- Lemma 9 (Mixed i.i.d.-Tail Duals for all `d ≥ 10`):
covers all `p 0 < 4/9` whenever either `9 p 0 ^ 2 - 8 p 0 + 1 ≤ 0` (e.g. `p 0 ≥ 151/1000`)
or `1 ≤ (d - 5) p 0 ^ 2 + 6 p 0` (e.g. `p 0 ≥ 1/7` for `d ≥ 12`, `p 0 ≥ 2/15` for `d ≥ 17`). -/
lemma lemma9_iid_tail {d : ℕ} (hd : 10 ≤ d)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp0_lt : p 0 < 4 / 9)
    (hcond : 9 * p 0 ^ 2 - 8 * p 0 + 1 ≤ 0 ∨ 1 ≤ ((d : ℝ) - 5) * p 0 ^ 2 + 6 * p 0) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤
        (((d : ℝ) - 2) / (3 * (d : ℝ))) * ∑ i, p i * normSq (y i) := by
  let p0 := p 0
  let T : Finset (Fin (d + 1)) := Finset.univ.erase 0
  let q : Fin (d + 1) → ℝ := fun j => if j ∈ T then p j / (1 - p0) else 0
  have h1m : 0 < 1 - p0 := by dsimp only [p0]; linarith
  have h1m_ne : 1 - p0 ≠ 0 := ne_of_gt h1m
  have hq_nn : ∀ j, 0 ≤ q j := fun j => by
    dsimp only [q]; split_ifs
    · exact div_nonneg (hp j) (le_of_lt h1m)
    · exact le_refl 0
  have hq_sum : ∑ j ∈ T, q j = 1 := by
    have hT_p : ∑ j ∈ T, p j = 1 - p0 := by
      have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ 0)
      linarith only [this, hp_sum]
    have h1 : ∀ j ∈ T, q j = (1 / (1 - p0)) * p j := fun j hj => by dsimp only [q]; rw [if_pos hj]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hT_p]; field_simp [h1m_ne]
  have hfilt : Finset.univ.filter (fun j : Fin (d + 1) => j ∈ T) = T := by ext j; simp [Finset.mem_filter]
  have hq_univ : ∑ j : Fin (d + 1), q j = 1 := by
    have h1 : ∀ j : Fin (d + 1), q j = if j ∈ T then q j else 0 := fun j => by dsimp only [q]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.sum_filter, hfilt, hq_sum]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd10 : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hV_nn : 0 ≤ ∑ i : Fin (d + 1), p i * normSq (y i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Finset.sum_nonneg (fun c _ => sq_nonneg _)))
  have hV_eq : ∑ c : Fin d, ∑ i : Fin (d + 1), p i * (y i c) ^ 2 = ∑ i : Fin (d + 1), p i * normSq (y i) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
  by_cases hneg : 9 * p0 ^ 2 - 8 * p0 + 1 ≤ 0
  · -- Case 1: Mix (1 - t) * (K = 1) + t * (K = 2)
    have h35 : 0 < 3 - 5 * p0 := by dsimp only [p0]; linarith
    let t : ℝ := (8 * p0 - 1 - 9 * p0 ^ 2) / (3 - 5 * p0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt h35)
    have ht1 : t ≤ 1 := by
      rw [div_le_one h35]
      have hid : (3 - 5 * p0) - (8 * p0 - 1 - 9 * p0 ^ 2) = (1 - p0) * (4 - 9 * p0) := by ring
      have : 0 < 4 - 9 * p0 := by dsimp only [p0]; linarith
      nlinarith
    let W : (Fin (d + 1) × Fin (d + 1)) ⊕ Fin (d + 1) → ℝ := fun o =>
      match o with
      | Sum.inl (j, k) => (1 - t) * q j * q k
      | Sum.inr j => t * q j
    let trip : (Fin (d + 1) × Fin (d + 1)) ⊕ Fin (d + 1) → Fin (d + 1) × Fin (d + 1) × Fin (d + 1) := fun o =>
      match o with
      | Sum.inl (j, k) => (0, j, k)
      | Sum.inr j => (0, 0, j)
    have hW_nn : ∀ o, 0 ≤ W o := by
      intro o; rcases o with ⟨j, k⟩ | j
      · exact mul_nonneg (mul_nonneg (by linarith) (hq_nn j)) (hq_nn k)
      · exact mul_nonneg ht0 (hq_nn j)
    have hZ : ∑ o, W o = 1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      dsimp only [W]
      have h1 : ∑ j : Fin (d + 1), ∑ k : Fin (d + 1), (1 - t) * q j * q k = 1 - t := by
        have hinner : ∀ j : Fin (d + 1), ∑ k : Fin (d + 1), (1 - t) * q j * q k = (1 - t) * q j := fun j => by
          rw [← Finset.mul_sum, hq_univ, mul_one]
        rw [Finset.sum_congr rfl (fun j _ => hinner j), ← Finset.mul_sum, hq_univ, mul_one]
      have h2 : ∑ j : Fin (d + 1), t * q j = t := by rw [← Finset.mul_sum, hq_univ, mul_one]
      linarith only [h1, h2]
    have havg : ∑ o, W o * normSq3 y (trip o).1 (trip o).2.1 (trip o).2.2 ≤
        (∑ o, W o) * ((((d : ℝ) - 2) / (3 * (d : ℝ))) * ∑ i, p i * normSq (y i)) := by
      rw [hZ, one_mul, Fintype.sum_sum_type, Fintype.sum_prod_type]
      dsimp only [W, trip, normSq3, normSq]
      have hL1 : ∑ j : Fin (d + 1), ∑ k : Fin (d + 1), (1 - t) * q j * q k * ∑ c : Fin d, ((y 0 c + y j c + y k c) / 3) ^ 2 =
          ∑ c : Fin d, (1 - t) * ∑ j ∈ T, ∑ k ∈ T, q j * q k * ((y 0 c + y j c + y k c) / 3) ^ 2 := by
        have h1 : ∀ j : Fin (d + 1), ∑ k : Fin (d + 1), (1 - t) * q j * q k * ∑ c : Fin d, ((y 0 c + y j c + y k c) / 3) ^ 2 =
            ∑ c : Fin d, ∑ k : Fin (d + 1), (1 - t) * q j * q k * ((y 0 c + y j c + y k c) / 3) ^ 2 := fun j => by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        have h2 : ∀ j : Fin (d + 1), ∑ k : Fin (d + 1), (1 - t) * q j * q k * ((y 0 c + y j c + y k c) / 3) ^ 2 =
            if j ∈ T then (1 - t) * ∑ k ∈ T, q j * q k * ((y 0 c + y j c + y k c) / 3) ^ 2 else 0 := by
          intro j; by_cases hj : j ∈ T
          · rw [if_pos hj, Finset.mul_sum]
            have h3 : ∀ k : Fin (d + 1), (1 - t) * q j * q k * ((y 0 c + y j c + y k c) / 3) ^ 2 =
                if k ∈ T then (1 - t) * (q j * q k * ((y 0 c + y j c + y k c) / 3) ^ 2) else 0 := by
              intro k; by_cases hk : k ∈ T
              · rw [if_pos hk]; ring
              · rw [if_neg hk]; dsimp only [q]; rw [if_neg hk]; ring
            rw [Finset.sum_congr rfl (fun k _ => h3 k), ← Finset.sum_filter, hfilt]
          · rw [if_neg hj]
            refine Finset.sum_eq_zero (fun k _ => by dsimp only [q]; rw [if_neg hj]; ring)
        rw [Finset.sum_congr rfl (fun j _ => h2 j), ← Finset.sum_filter, hfilt, ← Finset.mul_sum]
      have hL2 : ∑ j : Fin (d + 1), t * q j * ∑ c : Fin d, ((y 0 c + y 0 c + y j c) / 3) ^ 2 =
          ∑ c : Fin d, t * ∑ j ∈ T, q j * ((y 0 c + y 0 c + y j c) / 3) ^ 2 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        have h2 : ∀ j : Fin (d + 1), t * q j * ((y 0 c + y 0 c + y j c) / 3) ^ 2 =
            if j ∈ T then t * (q j * ((y 0 c + y 0 c + y j c) / 3) ^ 2) else 0 := by
          intro j; by_cases hj : j ∈ T
          · rw [if_pos hj]; ring
          · rw [if_neg hj]; dsimp only [q]; rw [if_neg hj]; ring
        rw [Finset.sum_congr rfl (fun j _ => h2 j), ← Finset.sum_filter, hfilt, ← Finset.mul_sum]
      rw [hL1, hL2, ← Finset.sum_add_distrib]
      have hcoord : ∀ c : Fin d,
          (1 - t) * (∑ j ∈ T, ∑ k ∈ T, q j * q k * ((y 0 c + y j c + y k c) / 3) ^ 2) +
          t * (∑ j ∈ T, q j * ((y 0 c + y 0 c + y j c) / 3) ^ 2) =
          ((9 * p0 ^ 2 - 18 * p0 + 7) / (9 * (1 - p0) * (3 - 5 * p0))) * ∑ i, p i * (y i c) ^ 2 := by
        intro c
        obtain ⟨_, hK1, hK2⟩ := iid_tail_coord_identities p (fun i => y i c) hp_sum (hcenter c) 0 (by linarith)
        rw [hK1, hK2]
        dsimp only [t, p0]
        have h1m_ne' : 1 - p 0 ≠ 0 := h1m_ne
        have h35' : 3 - 5 * p 0 ≠ 0 := ne_of_gt h35
        have h35r : 3 - p 0 * 5 ≠ 0 := by linarith
        field_simp [h1m_ne', h35', h35r]; ring
      rw [Finset.sum_congr rfl (fun c _ => hcoord c), ← Finset.mul_sum, hV_eq]
      have hrho : (9 * p0 ^ 2 - 18 * p0 + 7) / (9 * (1 - p0) * (3 - 5 * p0)) ≤ ((d : ℝ) - 2) / (3 * (d : ℝ)) := by
        have h830 : (9 * p0 ^ 2 - 18 * p0 + 7) / (9 * (1 - p0) * (3 - 5 * p0)) ≤ 8 / 30 := by
          have hden : 0 < 9 * (1 - p0) * (3 - 5 * p0) := by positivity
          rw [div_le_div_iff₀ hden (by norm_num)]
          have hsos : 8 * (9 * (1 - p0) * (3 - 5 * p0)) - (9 * p0 ^ 2 - 18 * p0 + 7) * 30 =
              90 * (p0 - 1 / 5) ^ 2 + 12 / 5 := by ring
          have : 0 ≤ 90 * (p0 - 1 / 5) ^ 2 + 12 / 5 := by positivity
          linarith
        have h10d : (8 / 30 : ℝ) ≤ ((d : ℝ) - 2) / (3 * (d : ℝ)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        linarith
      exact mul_le_mul_of_nonneg_right hrho hV_nn
    exact exists_fin3_of_weighted_triples y W trip hW_nn (by rw [hZ]; norm_num) havg
  · -- Case 2: 0 < 9 * p0^2 - 8 * p0 + 1, so 1 ≤ (d - 5) * p0^2 + 6 * p0; mix (1 - t) * (K = 0) + t * (K = 1)
    push_neg at hneg
    have hpoly_d : 1 ≤ ((d : ℝ) - 5) * p0 ^ 2 + 6 * p0 := hcond.resolve_left (not_le.mpr hneg)
    have hp0_small : p0 < 1 / 5 := by
      by_contra hge; push_neg at hge
      have : 9 * p0 ^ 2 - 8 * p0 + 1 = 9 * (p0 - 4 / 9) ^ 2 - 7 / 9 := by ring
      have hfac : 9 * p0 ^ 2 - 8 * p0 + 1 = -(1 / 5 - p0) * (9 * p0 - 31 / 5) - 6 / 25 := by ring
      have : 9 * p0 ^ 2 - 8 * p0 + 1 ≤ 0 := by nlinarith
      linarith
    have h15 : 0 < 1 - 5 * p0 := by linarith
    let t : ℝ := 3 * p0 * (1 - 3 * p0) / (1 - 5 * p0)
    have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (by linarith [hp 0]) (by linarith)) (le_of_lt h15)
    have ht1 : t ≤ 1 := by
      rw [div_le_one h15]; linarith
    let W : (Fin (d + 1) × Fin (d + 1) × Fin (d + 1)) ⊕ (Fin (d + 1) × Fin (d + 1)) → ℝ := fun o =>
      match o with
      | Sum.inl (j, k, l) => (1 - t) * q j * q k * q l
      | Sum.inr (j, k) => t * q j * q k
    let trip : (Fin (d + 1) × Fin (d + 1) × Fin (d + 1)) ⊕ (Fin (d + 1) × Fin (d + 1)) →
        Fin (d + 1) × Fin (d + 1) × Fin (d + 1) := fun o =>
      match o with
      | Sum.inl (j, k, l) => (j, k, l)
      | Sum.inr (j, k) => (0, j, k)
    have hW_nn : ∀ o, 0 ≤ W o := by
      intro o; rcases o with ⟨j, k, l⟩ | ⟨j, k⟩
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (hq_nn j)) (hq_nn k)) (hq_nn l)
      · exact mul_nonneg (mul_nonneg ht0 (hq_nn j)) (hq_nn k)
    have hZ : ∑ o, W o = 1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      dsimp only [W]
      have h1 : ∑ j : Fin (d + 1), ∑ x : Fin (d + 1) × Fin (d + 1), (1 - t) * q j * q x.1 * q x.2 = 1 - t := by
        have hstep : ∀ j : Fin (d + 1), ∑ x : Fin (d + 1) × Fin (d + 1), (1 - t) * q j * q x.1 * q x.2 = (1 - t) * q j := by
          intro j; rw [Fintype.sum_prod_type]
          have hinner : ∀ k : Fin (d + 1), ∑ l : Fin (d + 1), (1 - t) * q j * q k * q l = ((1 - t) * q j) * q k := fun k => by
            rw [← Finset.mul_sum, hq_univ, mul_one]
          rw [Finset.sum_congr rfl (fun k _ => hinner k), ← Finset.mul_sum, hq_univ, mul_one]
        rw [Finset.sum_congr rfl (fun j _ => hstep j), ← Finset.mul_sum, hq_univ, mul_one]
      have h2 : ∑ j : Fin (d + 1), ∑ k : Fin (d + 1), t * q j * q k = t := by
        have hinner : ∀ j : Fin (d + 1), ∑ k : Fin (d + 1), t * q j * q k = t * q j := fun j => by
          rw [← Finset.mul_sum, hq_univ, mul_one]
        rw [Finset.sum_congr rfl (fun j _ => hinner j), ← Finset.mul_sum, hq_univ, mul_one]
      linarith only [h1, h2]
    have havg : ∑ o, W o * normSq3 y (trip o).1 (trip o).2.1 (trip o).2.2 ≤
        (∑ o, W o) * ((((d : ℝ) - 2) / (3 * (d : ℝ))) * ∑ i, p i * normSq (y i)) := by
      rw [hZ, one_mul, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      dsimp only [W, trip, normSq3, normSq]
      have hL1 : ∑ j : Fin (d + 1), ∑ x : Fin (d + 1) × Fin (d + 1),
            (1 - t) * q j * q x.1 * q x.2 * ∑ c : Fin d, ((y j c + y x.1 c + y x.2 c) / 3) ^ 2 =
          ∑ c : Fin d, (1 - t) * ∑ j ∈ T, ∑ k ∈ T, ∑ l ∈ T, q j * q k * q l * ((y j c + y k c + y l c) / 3) ^ 2 := by
        have h1 : ∀ j : Fin (d + 1),
            ∑ x : Fin (d + 1) × Fin (d + 1),
              (1 - t) * q j * q x.1 * q x.2 * ∑ c : Fin d, ((y j c + y x.1 c + y x.2 c) / 3) ^ 2 =
            ∑ c : Fin d, ∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
              (1 - t) * q j * q k * q l * ((y j c + y k c + y l c) / 3) ^ 2 := fun j => by
          rw [Fintype.sum_prod_type]; simp_rw [Finset.mul_sum]
          rw [Finset.sum_congr rfl (fun k _ => Finset.sum_comm), Finset.sum_comm]
        rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        have h2 : ∀ j : Fin (d + 1),
            ∑ k : Fin (d + 1), ∑ l : Fin (d + 1), (1 - t) * q j * q k * q l * ((y j c + y k c + y l c) / 3) ^ 2 =
            if j ∈ T then (1 - t) * ∑ k ∈ T, ∑ l ∈ T, q j * q k * q l * ((y j c + y k c + y l c) / 3) ^ 2 else 0 := by
          intro j; by_cases hj : j ∈ T
          · rw [if_pos hj, Finset.mul_sum]
            have h3 : ∀ k : Fin (d + 1),
                ∑ l : Fin (d + 1), (1 - t) * q j * q k * q l * ((y j c + y k c + y l c) / 3) ^ 2 =
                if k ∈ T then (1 - t) * ∑ l ∈ T, q j * q k * q l * ((y j c + y k c + y l c) / 3) ^ 2 else 0 := by
              intro k; by_cases hk : k ∈ T
              · rw [if_pos hk, Finset.mul_sum]
                have h4 : ∀ l : Fin (d + 1), (1 - t) * q j * q k * q l * ((y j c + y k c + y l c) / 3) ^ 2 =
                    if l ∈ T then (1 - t) * (q j * q k * q l * ((y j c + y k c + y l c) / 3) ^ 2) else 0 := by
                  intro l; by_cases hl : l ∈ T
                  · rw [if_pos hl]; ring
                  · rw [if_neg hl]; dsimp only [q]; rw [if_neg hl]; ring
                rw [Finset.sum_congr rfl (fun l _ => h4 l), ← Finset.sum_filter, hfilt]
              · rw [if_neg hk]; exact Finset.sum_eq_zero (fun l _ => by dsimp only [q]; rw [if_neg hk]; ring)
            rw [Finset.sum_congr rfl (fun k _ => h3 k), ← Finset.sum_filter, hfilt]
          · rw [if_neg hj]
            exact Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ => by dsimp only [q]; rw [if_neg hj]; ring))
        rw [Finset.sum_congr rfl (fun j _ => h2 j), ← Finset.sum_filter, hfilt, ← Finset.mul_sum]
      have hL2 : ∑ j : Fin (d + 1), ∑ k : Fin (d + 1), t * q j * q k * ∑ c : Fin d, ((y 0 c + y j c + y k c) / 3) ^ 2 =
          ∑ c : Fin d, t * ∑ j ∈ T, ∑ k ∈ T, q j * q k * ((y 0 c + y j c + y k c) / 3) ^ 2 := by
        have h1 : ∀ j : Fin (d + 1), ∑ k : Fin (d + 1), t * q j * q k * ∑ c : Fin d, ((y 0 c + y j c + y k c) / 3) ^ 2 =
            ∑ c : Fin d, ∑ k : Fin (d + 1), t * q j * q k * ((y 0 c + y j c + y k c) / 3) ^ 2 := fun j => by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        have h2 : ∀ j : Fin (d + 1), ∑ k : Fin (d + 1), t * q j * q k * ((y 0 c + y j c + y k c) / 3) ^ 2 =
            if j ∈ T then t * ∑ k ∈ T, q j * q k * ((y 0 c + y j c + y k c) / 3) ^ 2 else 0 := by
          intro j; by_cases hj : j ∈ T
          · rw [if_pos hj, Finset.mul_sum]
            have h3 : ∀ k : Fin (d + 1), t * q j * q k * ((y 0 c + y j c + y k c) / 3) ^ 2 =
                if k ∈ T then t * (q j * q k * ((y 0 c + y j c + y k c) / 3) ^ 2) else 0 := by
              intro k; by_cases hk : k ∈ T
              · rw [if_pos hk]; ring
              · rw [if_neg hk]; dsimp only [q]; rw [if_neg hk]; ring
            rw [Finset.sum_congr rfl (fun k _ => h3 k), ← Finset.sum_filter, hfilt]
          · rw [if_neg hj]; exact Finset.sum_eq_zero (fun k _ => by dsimp only [q]; rw [if_neg hj]; ring)
        rw [Finset.sum_congr rfl (fun j _ => h2 j), ← Finset.sum_filter, hfilt, ← Finset.mul_sum]
      rw [hL1, hL2, ← Finset.sum_add_distrib]
      have hcoord : ∀ c : Fin d,
          (1 - t) * (∑ j ∈ T, ∑ k ∈ T, ∑ l ∈ T, q j * q k * q l * ((y j c + y k c + y l c) / 3) ^ 2) +
          t * (∑ j ∈ T, ∑ k ∈ T, q j * q k * ((y 0 c + y j c + y k c) / 3) ^ 2) =
          ((3 * p0 ^ 2 - 6 * p0 + 1) / (3 * (1 - p0) * (1 - 5 * p0))) * ∑ i, p i * (y i c) ^ 2 := by
        intro c
        obtain ⟨hK0, hK1, _⟩ := iid_tail_coord_identities p (fun i => y i c) hp_sum (hcenter c) 0 (by linarith)
        rw [hK0, hK1]
        dsimp only [t, p0]
        have h1m_ne' : 1 - p 0 ≠ 0 := h1m_ne
        have h15' : 1 - 5 * p 0 ≠ 0 := ne_of_gt h15
        have h15r : 1 - p 0 * 5 ≠ 0 := by linarith
        field_simp [h1m_ne', h15', h15r]; ring
      rw [Finset.sum_congr rfl (fun c _ => hcoord c), ← Finset.mul_sum, hV_eq]
      have hrho : (3 * p0 ^ 2 - 6 * p0 + 1) / (3 * (1 - p0) * (1 - 5 * p0)) ≤ ((d : ℝ) - 2) / (3 * (d : ℝ)) := by
        have hden : 0 < 3 * (1 - p0) * (1 - 5 * p0) := by positivity
        rw [div_le_div_iff₀ hden (by positivity)]
        have hid : ((d : ℝ) - 2) * (3 * (1 - p0) * (1 - 5 * p0)) - (3 * p0 ^ 2 - 6 * p0 + 1) * (3 * (d : ℝ)) =
            6 * (((d : ℝ) - 5) * p0 ^ 2 + 6 * p0 - 1) := by ring
        linarith only [hid, hpoly_d]
      exact mul_le_mul_of_nonneg_right hrho hV_nn
    exact exists_fin3_of_weighted_triples y W trip hW_nn (by rw [hZ]; norm_num) havg


/-! ### Wave 3A Part 2: Universal Cauchy-Schwarz (`sum_sq_div_ge`) & Lemma 8 (`M g = q̂`) Core -/

/-- Universal 1-line Titu's Lemma / Cauchy-Schwarz without `Real.sqrt`:
for `v i > 0` on a finset `S`, `(∑ u i)^2 / (∑ v i) ≤ ∑ (u i)^2 / v i`. -/
lemma sum_sq_div_ge {α : Type*} (S : Finset α) (u v : α → ℝ)
    (hv : ∀ i ∈ S, 0 < v i) (hV : 0 < ∑ i ∈ S, v i) :
    (∑ i ∈ S, u i) ^ 2 / (∑ i ∈ S, v i) ≤ ∑ i ∈ S, (u i) ^ 2 / v i := by
  let U : ℝ := ∑ i ∈ S, u i
  let V : ℝ := ∑ i ∈ S, v i
  have hnn : 0 ≤ ∑ i ∈ S, v i * (u i / v i - U / V) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (le_of_lt (hv i hi)) (sq_nonneg _))
  have hexp : ∑ i ∈ S, v i * (u i / v i - U / V) ^ 2 =
      (∑ i ∈ S, (u i) ^ 2 / v i) - U ^ 2 / V := by
    have hpt : ∀ i ∈ S, v i * (u i / v i - U / V) ^ 2 =
        (u i) ^ 2 / v i - 2 * (U / V) * u i + (U / V) ^ 2 * v i := by
      intro i hi; field_simp [ne_of_gt (hv i hi), ne_of_gt hV]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    change (∑ i ∈ S, (u i) ^ 2 / v i) - 2 * (U / V) * U + (U / V) ^ 2 * V =
      (∑ i ∈ S, (u i) ^ 2 / v i) - U ^ 2 / V
    field_simp [ne_of_gt hV]; ring
  linarith only [hnn, hexp]

/-- `q_min` for general `m = d + 1 ≥ 8`. -/
noncomputable def qMinM (m : ℕ) (x : ℝ) : ℝ :=
  ((m : ℝ) ^ 2 * x * (1 - 3 * x) + 4 * (m : ℝ) * x + 6 * x - 8) / (((m : ℝ) - 6) ^ 2 * (1 - x))

/-- Piecewise `q̃_m(x)` for general `m = d + 1 ≥ 8` (works uniformly for all `m ≥ 8` up to `∞`). -/
noncomputable def qtM (m : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 1 / (m : ℝ) then x / (1 - 6 * x) else max x (qMinM m x)

/-- Pair-marginal potential `Φ(x, q) = (x + 3 (1 - x) q) / (4 - 9 x)`. -/
noncomputable def phiVal (x q : ℝ) : ℝ :=
  (x + 3 * (1 - x) * q) / (4 - 9 * x)

lemma qtM_bounds {m : ℕ} (hm : 8 ≤ m) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    x ≤ qtM m x ∧ qtM m x ≤ x / (1 - 6 * x) := by
  have hm6 : (0 : ℝ) < (m : ℝ) - 6 := by
    have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h16 : 0 < 1 - 6 * x := by linarith
  have h1x : 0 < 1 - x := by linarith
  have h49 : 0 < 4 - 9 * x := by linarith
  unfold qtM; split_ifs with h
  · constructor
    · rw [le_div_iff₀ h16]; nlinarith
    · exact le_refl _
  · constructor
    · exact le_max_left _ _
    · refine max_le ?_ ?_
      · rw [le_div_iff₀ h16]; nlinarith
      · unfold qMinM
        have hid : x / (1 - 6 * x) -
            ((m : ℝ) ^ 2 * x * (1 - 3 * x) + 4 * (m : ℝ) * x + 6 * x - 8) / (((m : ℝ) - 6) ^ 2 * (1 - x)) =
            2 * (4 - 9 * x) * ((m : ℝ) * x - 1) ^ 2 / (((m : ℝ) - 6) ^ 2 * (1 - x) * (1 - 6 * x)) := by
          have h16r : 1 - x * 6 ≠ 0 := by linarith
          field_simp [ne_of_gt h16, h16r, ne_of_gt h1x, ne_of_gt hm6]; ring
        have hnn : 0 ≤ 2 * (4 - 9 * x) * ((m : ℝ) * x - 1) ^ 2 / (((m : ℝ) - 6) ^ 2 * (1 - x) * (1 - 6 * x)) := by
          positivity
        linarith only [hid, hnn]

lemma qtM_phi_ge {m : ℕ} (hm : 8 ≤ m) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    1 / ((m : ℝ) - 6) + (m : ℝ) ^ 2 / ((m : ℝ) - 6) ^ 2 * (x - 1 / (m : ℝ)) ≤ phiVal x (qtM m x) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm6 : (0 : ℝ) < (m : ℝ) - 6 := by
    have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h16 : 0 < 1 - 6 * x := by linarith
  have h1x : 0 < 1 - x := by linarith
  have h49 : 0 < 4 - 9 * x := by linarith
  have h49r : 4 - x * 9 ≠ 0 := by linarith
  have h16r : 1 - x * 6 ≠ 0 := by linarith
  unfold qtM phiVal; split_ifs with h
  · have hid : (x + 3 * (1 - x) * (x / (1 - 6 * x))) / (4 - 9 * x) -
        (1 / ((m : ℝ) - 6) + (m : ℝ) ^ 2 / ((m : ℝ) - 6) ^ 2 * (x - 1 / (m : ℝ))) =
        6 * ((m : ℝ) * x - 1) ^ 2 / (((m : ℝ) - 6) ^ 2 * (1 - 6 * x)) := by
      field_simp [ne_of_gt h49, h49r, ne_of_gt h16, h16r, ne_of_gt hm6, ne_of_gt hm_pos]; ring
    have hnn : 0 ≤ 6 * ((m : ℝ) * x - 1) ^ 2 / (((m : ℝ) - 6) ^ 2 * (1 - 6 * x)) := by positivity
    linarith only [hid, hnn]
  · have hmon : (x + 3 * (1 - x) * qMinM m x) / (4 - 9 * x) ≤ (x + 3 * (1 - x) * max x (qMinM m x)) / (4 - 9 * x) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt h49)
      have hle : qMinM m x ≤ max x (qMinM m x) := le_max_right _ _
      nlinarith
    have heq : (x + 3 * (1 - x) * qMinM m x) / (4 - 9 * x) =
        1 / ((m : ℝ) - 6) + (m : ℝ) ^ 2 / ((m : ℝ) - 6) ^ 2 * (x - 1 / (m : ℝ)) := by
      unfold qMinM
      field_simp [ne_of_gt h49, h49r, ne_of_gt h1x, ne_of_gt hm6, ne_of_gt hm_pos]; ring
    linarith only [hmon, heq]

lemma phiVal_self_sub {x : ℝ} (hx1 : x < 4 / 9) :
    phiVal x x - x = 6 * x ^ 2 / (4 - 9 * x) := by
  have h49 : 0 < 4 - 9 * x := by linarith
  have h49r : 4 - x * 9 ≠ 0 := by linarith
  unfold phiVal; field_simp [ne_of_gt h49, h49r]; ring

lemma phiVal_sub_nonneg {x q : ℝ} (hx1 : x < 4 / 9) (hcap : (1 - 6 * x) * q ≤ x) :
    0 ≤ phiVal x q - q := by
  have h49 : 0 < 4 - 9 * x := by linarith
  have h49r : 4 - x * 9 ≠ 0 := by linarith
  have hid : phiVal x q - q = (x - (1 - 6 * x) * q) / (4 - 9 * x) := by
    unfold phiVal; field_simp [ne_of_gt h49, h49r]; ring
  rw [hid]; exact div_nonneg (by linarith) (le_of_lt h49)

lemma qMinM_ge_self {m : ℕ} (hm8 : 8 ≤ m) (hm35 : m ≤ 35) {x : ℝ}
    (hx_lo : 1 / (m : ℝ) ≤ x) (hx_hi : x ≤ 1 / 6) :
    x ≤ qMinM m x := by
  have hm_r8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
  have hm_r35 : (m : ℝ) ≤ 35 := by exact_mod_cast hm35
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm6 : (0 : ℝ) < (m : ℝ) - 6 := by linarith
  have h1x : 0 < 1 - x := by linarith
  have hid : qMinM m x - x =
      2 * (-((m : ℝ) ^ 2 + 6 * (m : ℝ) - 18) * x ^ 2 + (8 * (m : ℝ) - 15) * x - 4) /
        (((m : ℝ) - 6) ^ 2 * (1 - x)) := by
    unfold qMinM; field_simp [ne_of_gt hm6, ne_of_gt h1x]; ring
  have hlead : 0 < (m : ℝ) ^ 2 + 6 * (m : ℝ) - 18 := by nlinarith
  have h_end1 : 0 ≤ -((m : ℝ) ^ 2 + 6 * (m : ℝ) - 18) * (1 / (m : ℝ)) ^ 2 + (8 * (m : ℝ) - 15) * (1 / (m : ℝ)) - 4 := by
    have h1 : -((m : ℝ) ^ 2 + 6 * (m : ℝ) - 18) * (1 / (m : ℝ)) ^ 2 + (8 * (m : ℝ) - 15) * (1 / (m : ℝ)) - 4 =
        3 * ((m : ℝ) - 1) * ((m : ℝ) - 6) / (m : ℝ) ^ 2 := by
      field_simp [ne_of_gt hm_pos]; ring
    rw [h1]
    have hm1 : 0 ≤ (m : ℝ) - 1 := by linarith
    positivity
  have h_end2 : 0 ≤ -((m : ℝ) ^ 2 + 6 * (m : ℝ) - 18) * (1 / 6 : ℝ) ^ 2 + (8 * (m : ℝ) - 15) * (1 / 6) - 4 := by
    have h2 : -((m : ℝ) ^ 2 + 6 * (m : ℝ) - 18) * (1 / 6 : ℝ) ^ 2 + (8 * (m : ℝ) - 15) * (1 / 6) - 4 =
        ((m : ℝ) - 6) * (36 - (m : ℝ)) / 36 := by ring
    rw [h2]
    have h36 : 0 ≤ 36 - (m : ℝ) := by linarith
    positivity
  have hgap : 0 < 1 / 6 - 1 / (m : ℝ) := by
    rw [sub_pos, div_lt_div_iff₀ hm_pos (by norm_num)]; linarith
  have hconc : -((m : ℝ) ^ 2 + 6 * (m : ℝ) - 18) * x ^ 2 + (8 * (m : ℝ) - 15) * x - 4 =
      ((1 / 6 - x) / (1 / 6 - 1 / (m : ℝ))) *
        (-((m : ℝ) ^ 2 + 6 * (m : ℝ) - 18) * (1 / (m : ℝ)) ^ 2 + (8 * (m : ℝ) - 15) * (1 / (m : ℝ)) - 4) +
      ((x - 1 / (m : ℝ)) / (1 / 6 - 1 / (m : ℝ))) *
        (-((m : ℝ) ^ 2 + 6 * (m : ℝ) - 18) * (1 / 6 : ℝ) ^ 2 + (8 * (m : ℝ) - 15) * (1 / 6) - 4) +
      ((m : ℝ) ^ 2 + 6 * (m : ℝ) - 18) * (x - 1 / (m : ℝ)) * (1 / 6 - x) := by
    have hm6_ne : (m : ℝ) - 6 ≠ 0 := ne_of_gt hm6
    have hgap_eq : 1 / 6 - 1 / (m : ℝ) = ((m : ℝ) - 6) / (6 * (m : ℝ)) := by field_simp [ne_of_gt hm_pos]
    rw [hgap_eq]; field_simp [hm6_ne, ne_of_gt hm_pos]; ring
  have hnum_nn : 0 ≤ -((m : ℝ) ^ 2 + 6 * (m : ℝ) - 18) * x ^ 2 + (8 * (m : ℝ) - 15) * x - 4 := by
    rw [hconc]
    have : 0 ≤ 1 / 6 - x := by linarith
    have : 0 ≤ x - 1 / (m : ℝ) := by linarith
    positivity
  have hnn : 0 ≤ qMinM m x - x := by rw [hid]; positivity
  linarith

lemma phiVal_qtM_sub_eq_small_m {m : ℕ} (hm8 : 8 ≤ m) (hm35 : m ≤ 35) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1 / 6) :
    phiVal x (qtM m x) - qtM m x = 2 * (max 0 ((m : ℝ) * x - 1)) ^ 2 / (((m : ℝ) - 6) ^ 2 * (1 - x)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm6 : (0 : ℝ) < (m : ℝ) - 6 := by
    have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
    linarith
  have h16 : 0 < 1 - 6 * x := by linarith
  have h1x : 0 < 1 - x := by linarith
  have h49 : 0 < 4 - 9 * x := by linarith
  have h49r : 4 - x * 9 ≠ 0 := by linarith
  have hsub_eq : ∀ q : ℝ, phiVal x q - q = (x - (1 - 6 * x) * q) / (4 - 9 * x) := fun q => by
    unfold phiVal; field_simp [ne_of_gt h49, h49r]; ring
  unfold qtM; split_ifs with h
  · have hmx : (m : ℝ) * x - 1 ≤ 0 := by
      have : x * (m : ℝ) ≤ 1 := (le_div_iff₀ hm_pos).mp h
      linarith
    rw [max_eq_left hmx, hsub_eq]
    have h0 : x - (1 - 6 * x) * (x / (1 - 6 * x)) = 0 := by
      rw [mul_div_cancel₀ x (ne_of_gt h16)]; ring
    rw [h0]; norm_num
  · push_neg at h
    have hmx : 0 ≤ (m : ℝ) * x - 1 := by
      have : 1 < x * (m : ℝ) := (div_lt_iff₀ hm_pos).mp h
      linarith
    have hqge := qMinM_ge_self hm8 hm35 (le_of_lt h) (le_of_lt hx1)
    rw [max_eq_right hmx, max_eq_right hqge, hsub_eq]
    unfold qMinM; field_simp [ne_of_gt h49, h49r, ne_of_gt h1x, ne_of_gt hm6]; ring

/-- SPD linear solver for Lemma 8: on active indices `A = {i // 0 < p i}`,
the symmetric positive-definite system `(M g)_i = p_i g_i + ∑_{k ≠ i} p_i p_k (g_i + g_k)/(1 - 2 p_i - 2 p_k) = qhat_i`
has a unique solution `g`, extended by `0` off `A`. -/
lemma lemma8_spd_solve {d : ℕ}
    (p qhat : Fin (d + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_lt : ∀ i, p i < 1 / 6)
    (hq_zero : ∀ i, p i = 0 → qhat i = 0) :
    ∃ g : Fin (d + 1) → ℝ,
      (∀ i, p i = 0 → g i = 0) ∧
      ∀ i, p i * g i + ∑ k ∈ Finset.univ.erase i, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k) = qhat i := by
  let A := {i : Fin (d + 1) // 0 < p i}
  let M : (A → ℝ) →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun g i =>
        p i.1 * g i + ∑ k ∈ Finset.univ.erase i, p i.1 * p k.1 * (g i + g k) / (1 - 2 * p i.1 - 2 * p k.1)
      map_add' := fun g1 g2 => by
        ext i; dsimp only [Pi.add_apply]
        have h1 : ∀ k ∈ Finset.univ.erase i,
            p i.1 * p k.1 * ((g1 i + g2 i) + (g1 k + g2 k)) / (1 - 2 * p i.1 - 2 * p k.1) =
            p i.1 * p k.1 * (g1 i + g1 k) / (1 - 2 * p i.1 - 2 * p k.1) +
            p i.1 * p k.1 * (g2 i + g2 k) / (1 - 2 * p i.1 - 2 * p k.1) := fun _ _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]; ring
      map_smul' := fun c g => by
        ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 : ∀ k ∈ Finset.univ.erase i,
            p i.1 * p k.1 * (c * g i + c * g k) / (1 - 2 * p i.1 - 2 * p k.1) =
            c * (p i.1 * p k.1 * (g i + g k) / (1 - 2 * p i.1 - 2 * p k.1)) := fun _ _ => by ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]; ring }
  have hM_inj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hqf : ∑ i : A, x i * M x i =
        (∑ i : A, p i.1 * (x i) ^ 2) +
        (1 / 2 : ℝ) * ∑ i : A, ∑ k : A,
          (if i ≠ k then p i.1 * p k.1 / (1 - 2 * p i.1 - 2 * p k.1) * (x i + x k) ^ 2 else 0) := by
      have h1 : ∀ i : A, x i * M x i = p i.1 * (x i) ^ 2 +
          ∑ k : A, (if i ≠ k then p i.1 * p k.1 / (1 - 2 * p i.1 - 2 * p k.1) * (x i * (x i + x k)) else 0) := by
        intro i; dsimp only [M, LinearMap.coe_mk, AddHom.coe_mk]
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · have hfilt : Finset.univ.filter (fun k : A => i ≠ k) = Finset.univ.erase i := by ext k; simp [ne_comm]
          rw [← Finset.sum_filter, hfilt]
          exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
      congr 1
      have hswap : (∑ i : A, ∑ k : A, if i ≠ k then p i.1 * p k.1 / (1 - 2 * p i.1 - 2 * p k.1) * (x i * (x i + x k)) else (0 : ℝ)) =
          ∑ i : A, ∑ k : A, if i ≠ k then p i.1 * p k.1 / (1 - 2 * p i.1 - 2 * p k.1) * (x k * (x i + x k)) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
        by_cases hik : i ≠ k
        · rw [if_pos hik, if_pos hik.symm]
          have hd_eq : 1 - 2 * p k.1 - 2 * p i.1 = 1 - 2 * p i.1 - 2 * p k.1 := by ring
          rw [hd_eq]; ring
        · have hik' : ¬ k ≠ i := fun h => hik h.symm
          rw [if_neg hik, if_neg hik']
      have hadd : (∑ i : A, ∑ k : A, if i ≠ k then p i.1 * p k.1 / (1 - 2 * p i.1 - 2 * p k.1) * (x i * (x i + x k)) else (0 : ℝ)) +
          (∑ i : A, ∑ k : A, if i ≠ k then p i.1 * p k.1 / (1 - 2 * p i.1 - 2 * p k.1) * (x k * (x i + x k)) else 0) =
          ∑ i : A, ∑ k : A, if i ≠ k then p i.1 * p k.1 / (1 - 2 * p i.1 - 2 * p k.1) * (x i + x k) ^ 2 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => by split_ifs <;> ring)
      linarith only [hswap, hadd]
    have hzero : ∑ i : A, x i * M x i = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have : M x i = 0 := congrFun hx i
      rw [this, mul_zero]
    have hdiag_nn : ∀ i : A, 0 ≤ p i.1 * (x i) ^ 2 := fun i => mul_nonneg (le_of_lt i.2) (sq_nonneg _)
    have hcross_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : A, ∑ k : A,
        (if i ≠ k then p i.1 * p k.1 / (1 - 2 * p i.1 - 2 * p k.1) * (x i + x k) ^ 2 else 0) := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => ?_)))
      split_ifs
      · have hd_pos : 0 < 1 - 2 * p i.1 - 2 * p k.1 := by linarith [hp_lt i.1, hp_lt k.1]
        have hi := i.2; have hk := k.2; positivity
      · exact le_refl 0
    have hsum_zero : ∑ i : A, p i.1 * (x i) ^ 2 = 0 := by
      have h1 : 0 ≤ ∑ i : A, p i.1 * (x i) ^ 2 := Finset.sum_nonneg (fun i _ => hdiag_nn i)
      linarith only [hqf, hzero, hcross_nn, h1]
    ext i
    have hi0 : p i.1 * (x i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hdiag_nn j)).mp hsum_zero i (Finset.mem_univ i)
    have hsq0 : (x i) ^ 2 = 0 := (mul_eq_zero.mp hi0).resolve_left (ne_of_gt i.2)
    exact sq_eq_zero_iff.mp hsq0
  have hM_surj : Function.Surjective M := LinearMap.injective_iff_surjective.mp hM_inj
  obtain ⟨gA, hgA⟩ := hM_surj (fun i : A => qhat i.1)
  let g : Fin (d + 1) → ℝ := fun i => if h : 0 < p i then gA ⟨i, h⟩ else 0
  refine ⟨g, fun i hi => by dsimp only [g]; rw [dif_neg (by linarith)], fun i => ?_⟩
  by_cases hpi : 0 < p i
  · have hgi : g i = gA ⟨i, hpi⟩ := by dsimp only [g]; rw [dif_pos hpi]
    have heq := congrFun hgA ⟨i, hpi⟩
    dsimp only [M, LinearMap.coe_mk, AddHom.coe_mk] at heq
    rw [hgi]
    have hsum_eq : ∑ k ∈ Finset.univ.erase i, p i * p k * (gA ⟨i, hpi⟩ + g k) / (1 - 2 * p i - 2 * p k) =
        ∑ k ∈ Finset.univ.erase (⟨i, hpi⟩ : A), p i * p k.1 * (gA ⟨i, hpi⟩ + gA k) / (1 - 2 * p i - 2 * p k.1) := by
      have hfilt_eq : ∑ k ∈ Finset.univ.erase i, p i * p k * (gA ⟨i, hpi⟩ + g k) / (1 - 2 * p i - 2 * p k) =
          ∑ k ∈ (Finset.univ.erase i).filter (fun k => 0 < p k),
            p i * p k * (gA ⟨i, hpi⟩ + g k) / (1 - 2 * p i - 2 * p k) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hnot => ?_)
        have hpk0 : p k = 0 := le_antisymm (not_lt.mp (fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩))) (hp k)
        rw [hpk0]; ring
      rw [hfilt_eq]; symm
      refine Finset.sum_nbij (fun k : A => k.1) ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h), Finset.mem_univ _⟩, k.2⟩
      · intro k1 _ k2 _ h; exact Subtype.ext h
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hke, hpk⟩
        exact ⟨⟨k, hpk⟩, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hke).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
      · intro k _; dsimp only [g]; rw [dif_pos k.2]
    linarith only [heq, hsum_eq]
  · have hpi0 : p i = 0 := le_antisymm (not_lt.mp hpi) (hp i)
    rw [hq_zero i hpi0, hpi0, zero_mul, zero_add]
    exact Finset.sum_eq_zero (fun k _ => by ring)


/-! ### Wave 3A Part 3: Lemma 8 Pair-Marginal Bridge, `λ` Selection, and Eq 1 / Eq 2 Contradiction Core -/

/-- Given `qhat`, `g` solving `M g = qhat` with `g_i + g_j ≥ 0` on all active pairs `i ≠ j`,
construct `W3` and conclude the exact regular-simplex ratio `(d - 2) / (3 d)` via `pair_marginal_general_identity`. -/
lemma lemma8_from_g_pair_nonneg {d : ℕ} (hd : 7 ≤ d)
    (p : Fin (d + 1) → ℝ) (y : Fin (d + 1) → Fin d → ℝ)
    (qhat g : Fin (d + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (hcenter : ∀ c, ∑ i, p i * y i c = 0)
    (hp_lt : ∀ i, p i < 1 / 6)
    (hq_cap : ∀ i, (1 - 6 * p i) * qhat i ≤ p i)
    (hPhi_sum : ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) - 6) ≤ ∑ i, phiVal (p i) (qhat i))
    (hMg : ∀ i, p i * g i + ∑ k ∈ Finset.univ.erase i, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k) = qhat i)
    (hg_pair : ∀ i j, 0 < p i → 0 < p j → i ≠ j → 0 ≤ g i + g j) :
    ∃ J : Fin 3 → Fin (d + 1),
      normSq (fun c => (∑ t : Fin 3, y (J t) c) / 3) ≤
        (((d : ℝ) - 2) / (3 * (d : ℝ))) * ∑ i, p i * normSq (y i) := by
  let W3 : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℝ := fun i j k =>
    p i * p j * p k *
      ((g i + g j) / (1 - 2 * p i - 2 * p j) +
       (g i + g k) / (1 - 2 * p i - 2 * p k) +
       (g j + g k) / (1 - 2 * p j - 2 * p k))
  have hsym12 : ∀ i j k, W3 j i k = W3 i j k := fun i j k => by
    dsimp only [W3]
    have h1 : 1 - 2 * p j - 2 * p i = 1 - 2 * p i - 2 * p j := by ring
    rw [h1]; ring
  have hsym23 : ∀ i j k, W3 i k j = W3 i j k := fun i j k => by
    dsimp only [W3]
    have h1 : 1 - 2 * p k - 2 * p j = 1 - 2 * p j - 2 * p k := by ring
    rw [h1]; ring
  have hW3_nn : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 ≤ W3 i j k := by
    intro i j k hij hik hjk
    dsimp only [W3]
    by_cases hpi : 0 < p i
    · by_cases hpj : 0 < p j
      · by_cases hpk : 0 < p k
        · have hd1 : 0 < 1 - 2 * p i - 2 * p j := by linarith [hp_lt i, hp_lt j]
          have hd2 : 0 < 1 - 2 * p i - 2 * p k := by linarith [hp_lt i, hp_lt k]
          have hd3 : 0 < 1 - 2 * p j - 2 * p k := by linarith [hp_lt j, hp_lt k]
          have h1 := hg_pair i j hpi hpj hij
          have h2 := hg_pair i k hpi hpk hik
          have h3 := hg_pair j k hpj hpk hjk
          positivity
        · have hpk0 : p k = 0 := le_antisymm (not_lt.mp hpk) (hp k)
          rw [hpk0]; norm_num
      · have hpj0 : p j = 0 := le_antisymm (not_lt.mp hpj) (hp j)
        rw [hpj0]; norm_num
    · have hpi0 : p i = 0 := le_antisymm (not_lt.mp hpi) (hp i)
      rw [hpi0]; norm_num
  have hW3_pm : ∀ i j, i ≠ j → ∑ k ∈ (Finset.univ.erase i).erase j, W3 i j k = qhat i * p j + qhat j * p i := by
    intro i j hij
    let E := (Finset.univ.erase i).erase j
    have hE_p : ∑ k ∈ E, p k = 1 - p i - p j := by
      have h1 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase (Finset.univ.erase i) p
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      linarith only [h1, h2, hp_sum]
    have hE_i : ∑ k ∈ E, p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k) =
        qhat i - p i * g i - p i * p j * (g i + g j) / (1 - 2 * p i - 2 * p j) := by
      have h2 := Finset.add_sum_erase (Finset.univ.erase i)
        (fun k => p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k))
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      have hM := hMg i
      linarith only [h2, hM]
    have hE_j : ∑ k ∈ E, p j * p k * (g j + g k) / (1 - 2 * p j - 2 * p k) =
        qhat j - p j * g j - p i * p j * (g i + g j) / (1 - 2 * p i - 2 * p j) := by
      have hE_swap : E = (Finset.univ.erase j).erase i := by
        ext k; simp only [E, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      rw [hE_swap]
      have h2 := Finset.add_sum_erase (Finset.univ.erase j)
        (fun k => p j * p k * (g j + g k) / (1 - 2 * p j - 2 * p k))
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      have hM := hMg j
      have hsym : p j * p i * (g j + g i) / (1 - 2 * p j - 2 * p i) =
          p i * p j * (g i + g j) / (1 - 2 * p i - 2 * p j) := by
        have : 1 - 2 * p j - 2 * p i = 1 - 2 * p i - 2 * p j := by ring
        rw [this]; ring
      linarith only [h2, hM, hsym]
    have hsplit : ∀ k ∈ E, W3 i j k =
        (p i * p j * (g i + g j) / (1 - 2 * p i - 2 * p j)) * p k +
        p j * (p i * p k * (g i + g k) / (1 - 2 * p i - 2 * p k)) +
        p i * (p j * p k * (g j + g k) / (1 - 2 * p j - 2 * p k)) := fun _ _ => by dsimp only [W3]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hE_p, hE_i, hE_j]
    have hdij : 1 - 2 * p i - 2 * p j ≠ 0 := by linarith [hp_lt i, hp_lt j]
    have hdijr : 1 - p i * 2 - p j * 2 ≠ 0 := by linarith [hp_lt i, hp_lt j]
    field_simp [hdij, hdijr]; ring
  exact pair_marginal_general_identity (by omega) p y qhat W3 hp hp_sum hcenter
    (fun i => by linarith [hp_lt i]) hq_cap hsym12 hsym23 hW3_nn hW3_pm hPhi_sum


end MathStudio.PS1D_ColumnN3_Exact
