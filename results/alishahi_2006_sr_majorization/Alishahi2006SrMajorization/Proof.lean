module

public import Alishahi2006SrMajorization.Defs
import Alishahi2006SrMajorization.Arrowhead
import Alishahi2006SrMajorization.Compound
import Alishahi2006SrMajorization.Majorization
import Alishahi2006SrMajorization.Stability
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Alishahi2006SrMajorization

private lemma prodBern_snoc_map_castSucc {n : ℕ} (alpha : Fin n → ℝ) (c : ℝ)
    (B : Finset (Fin n)) :
    prodBern (Fin.snoc alpha c) (B.map Fin.castSuccEmb) = (1 - c) * prodBern alpha B := by
  have hnot : Fin.last n ∉ Bᶜ.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun y _ => Fin.castSucc_ne_last y
  unfold prodBern
  rw [compl_map_castSucc, Finset.prod_map, Finset.prod_insert hnot, Finset.prod_map]
  simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma prodBern_snoc_insert_last {n : ℕ} (alpha : Fin n → ℝ) (c : ℝ)
    (B : Finset (Fin n)) :
    prodBern (Fin.snoc alpha c) (insert (Fin.last n) (B.map Fin.castSuccEmb)) =
      c * prodBern alpha B := by
  have hnot : Fin.last n ∉ B.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun y _ => Fin.castSucc_ne_last y
  unfold prodBern
  rw [compl_insert_last_map_castSucc, Finset.prod_insert hnot, Finset.prod_map, Finset.prod_map]
  simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma splitLevelEquiv_inl_val {n k : ℕ}
    {A : {A : Finset (Fin (n + 1)) // A.card = k}}
    {B : {B : Finset (Fin n) // B.card = k}}
    (h : splitLevelEquiv n k A = Sum.inl B) :
    A.1 = B.1.map Fin.castSuccEmb := by
  have hsymm := (splitLevelEquiv n k).symm_apply_apply A
  rw [h] at hsymm
  exact (congrArg Subtype.val hsymm).symm

private lemma splitLevelEquiv_inr_val {n k : ℕ}
    {A : {A : Finset (Fin (n + 1)) // A.card = k}}
    {B : {B : Finset (Fin n) // B.card + 1 = k}}
    (h : splitLevelEquiv n k A = Sum.inr B) :
    A.1 = insert (Fin.last n) (B.1.map Fin.castSuccEmb) := by
  have hsymm := (splitLevelEquiv n k).symm_apply_apply A
  rw [h] at hsymm
  exact (congrArg Subtype.val hsymm).symm

theorem alishahi_2006_sr_exists_roots_impl {n : ℕ} (p : Finset (Fin n) → ℝ)
    (hp : IsStronglyRayleigh p) :
    ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) ∧
      diagKernelPoly p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) :=
  alishahi_2006_sr_exists_roots_aux p hp

theorem alishahi_2006_sr_levelwise_majorization_impl {n : ℕ} (p : Finset (Fin n) → ℝ)
    (hp : IsStronglyRayleigh p) (lam : Fin n → ℝ)
    (hlam : diagKernelPoly p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) (k : ℕ) :
    Majorizes
      (fun A : {A : Finset (Fin n) // A.card = k} =>
        (∏ i ∈ A.1, lam i) * (∏ i ∈ A.1ᶜ, (1 - lam i)))
      (fun A : {A : Finset (Fin n) // A.card = k} => p A.1) := by
  revert p lam k
  induction n with
  | zero =>
    intro p hp lam _ k
    have hp_empty : p ∅ = 1 := by
      have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext A
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Finset.eq_empty_of_isEmpty A
      have hsum := hp.2.1
      rw [huniv, Finset.sum_singleton] at hsum
      exact hsum
    refine (Majorizes.refl (fun A : {A : Finset (Fin 0) // A.card = k} => p A.1)).congr
      (fun A => ?_) (fun _ => rfl)
    have hA : A.1 = ∅ := Finset.eq_empty_of_isEmpty A.1
    have hAc : A.1ᶜ = ∅ := Finset.eq_empty_of_isEmpty A.1ᶜ
    rw [hAc, hA, hp_empty]
    simp
  | succ n ih =>
    intro p hp lam hlam k
    let m : ℝ := marginalLast p
    have hm_bounds : 0 ≤ m ∧ m ≤ 1 := marginalLast_bounds hp.1 hp.2.1
    rcases eq_or_lt_of_le hm_bounds.1 with hm0_eq | hm0_pos
    · -- Boundary case `m = 0`: last coordinate is deterministically `0`.
      have hm0 : marginalLast p = 0 := hm0_eq.symm
      have hp0 : IsStronglyRayleigh (cond0 p) := isStronglyRayleigh_cond0 hp (by linarith)
      obtain ⟨alpha, _, halpha⟩ := alishahi_2006_sr_exists_roots_aux (cond0 p) hp0
      let lam' : Fin (n + 1) → ℝ := Fin.snoc alpha 0
      have hlam'_eq : diagKernelPoly p =
          ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (lam' i)) := by
        rw [diagKernelPoly_eq_X_mul_cond0 hp.1 hm0, halpha, Fin.prod_univ_castSucc]
        simp [lam', mul_comm]
      have hp_inr_zero : ∀ B : Finset (Fin n),
          p (insert (Fin.last n) (B.map Fin.castSuccEmb)) = 0 := by
        have hsum : ∑ B : Finset (Fin n),
            p (insert (Fin.last n) (B.map Fin.castSuccEmb)) = 0 := by
          rw [sum_insert_last_eq, hm0]
        intro B
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun B _ => hp.1 _)).mp hsum B (Finset.mem_univ B)
      have hih0 : Majorizes
          (fun B : {B : Finset (Fin n) // B.card = k} => prodBern alpha B.1)
          (fun B : {B : Finset (Fin n) // B.card = k} => cond0 p B.1) :=
        ih (cond0 p) hp0 alpha halpha k
      have htriv : Majorizes
          (fun _ : {B : Finset (Fin n) // B.card + 1 = k} => (0 : ℝ))
          (fun _ : {B : Finset (Fin n) // B.card + 1 = k} => (0 : ℝ)) :=
        Majorizes.refl _
      have hmaj_lam' : Majorizes
          (fun A : {A : Finset (Fin (n + 1)) // A.card = k} => prodBern lam' A.1)
          (fun A : {A : Finset (Fin (n + 1)) // A.card = k} => p A.1) := by
        refine ((hih0.sum_elim htriv).congr_equiv
          (splitLevelEquiv n k) (splitLevelEquiv n k)).congr (fun A => ?_) (fun A => ?_)
        · simp only [Function.comp_apply]
          cases hs : splitLevelEquiv n k A with
          | inl B =>
            simp only [Sum.elim_inl]
            rw [splitLevelEquiv_inl_val hs, prodBern_snoc_map_castSucc]
            ring
          | inr B =>
            simp only [Sum.elim_inr]
            rw [splitLevelEquiv_inr_val hs, prodBern_snoc_insert_last]
            ring
        · simp only [Function.comp_apply]
          cases hs : splitLevelEquiv n k A with
          | inl B =>
            simp only [Sum.elim_inl, cond0, hm0, sub_zero, div_one]
            rw [splitLevelEquiv_inl_val hs]
          | inr B =>
            simp only [Sum.elim_inr]
            rw [splitLevelEquiv_inr_val hs, hp_inr_zero B.1]
      exact hmaj_lam'.congr_prodBern_level_roots (hlam'_eq.symm.trans hlam)
    · rcases eq_or_lt_of_le hm_bounds.2 with hm1 | hm1_lt
      · -- Boundary case `m = 1`: last coordinate is deterministically `1`.
        have hm1_eq : marginalLast p = 1 := hm1
        have hp1 : IsStronglyRayleigh (cond1 p) := isStronglyRayleigh_cond1 hp hm0_pos
        obtain ⟨beta, _, hbeta⟩ := alishahi_2006_sr_exists_roots_aux (cond1 p) hp1
        let lam' : Fin (n + 1) → ℝ := Fin.snoc beta 1
        have hlam'_eq : diagKernelPoly p =
            ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (lam' i)) := by
          rw [diagKernelPoly_eq_X_sub_one_mul_cond1 hp.1 hp.2.1 hm1_eq, hbeta, Fin.prod_univ_castSucc]
          simp [lam', mul_comm]
        have hp_inl_zero : ∀ B : Finset (Fin n), p (B.map Fin.castSuccEmb) = 0 := by
          have hsum : ∑ B : Finset (Fin n), p (B.map Fin.castSuccEmb) = 0 := by
            rw [sum_cond0_num hp.2.1, hm1_eq, sub_self]
          intro B
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun B _ => hp.1 _)).mp hsum B (Finset.mem_univ B)
        have hih1_inr : Majorizes
            (fun B : {B : Finset (Fin n) // B.card + 1 = k} => prodBern beta B.1)
            (fun B : {B : Finset (Fin n) // B.card + 1 = k} => cond1 p B.1) := by
          cases k with
          | zero =>
            refine ⟨Finset.sum_congr rfl fun B _ => (Nat.succ_ne_zero _ B.2).elim,
              fun S => ⟨S, rfl, le_of_eq (Finset.sum_congr rfl fun B _ =>
                (Nat.succ_ne_zero _ B.2).elim)⟩⟩
          | succ k' =>
            let e : {B : Finset (Fin n) // B.card + 1 = k' + 1} ≃
                {B : Finset (Fin n) // B.card = k'} :=
              { toFun := fun B => ⟨B.1, Nat.succ.inj B.2⟩
                invFun := fun B => ⟨B.1, congrArg Nat.succ B.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact (ih (cond1 p) hp1 beta hbeta k').congr_equiv e e
        have htriv : Majorizes
            (fun _ : {B : Finset (Fin n) // B.card = k} => (0 : ℝ))
            (fun _ : {B : Finset (Fin n) // B.card = k} => (0 : ℝ)) :=
          Majorizes.refl _
        have hmaj_lam' : Majorizes
            (fun A : {A : Finset (Fin (n + 1)) // A.card = k} => prodBern lam' A.1)
            (fun A : {A : Finset (Fin (n + 1)) // A.card = k} => p A.1) := by
          refine ((htriv.sum_elim hih1_inr).congr_equiv
            (splitLevelEquiv n k) (splitLevelEquiv n k)).congr (fun A => ?_) (fun A => ?_)
          · simp only [Function.comp_apply]
            cases hs : splitLevelEquiv n k A with
            | inl B =>
              simp only [Sum.elim_inl]
              rw [splitLevelEquiv_inl_val hs, prodBern_snoc_map_castSucc]
              ring
            | inr B =>
              simp only [Sum.elim_inr]
              rw [splitLevelEquiv_inr_val hs, prodBern_snoc_insert_last]
              ring
          · simp only [Function.comp_apply]
            cases hs : splitLevelEquiv n k A with
            | inl B =>
              simp only [Sum.elim_inl]
              rw [splitLevelEquiv_inl_val hs, hp_inl_zero B.1]
            | inr B =>
              simp only [Sum.elim_inr, cond1, hm1_eq, div_one]
              rw [splitLevelEquiv_inr_val hs]
        exact hmaj_lam'.congr_prodBern_level_roots (hlam'_eq.symm.trans hlam)
      · -- Interior case `0 < m < 1`: Arrowhead realization (Lemma 2) + Compound pinching (Lemma 3).
        have hp0 : IsStronglyRayleigh (cond0 p) := isStronglyRayleigh_cond0 hp hm1_lt
        have hp1 : IsStronglyRayleigh (cond1 p) := isStronglyRayleigh_cond1 hp hm0_pos
        obtain ⟨alpha, _, halpha⟩ := alishahi_2006_sr_exists_roots_aux (cond0 p) hp0
        obtain ⟨beta, _, hbeta⟩ := alishahi_2006_sr_exists_roots_aux (cond1 p) hp1
        have hstab : ∀ t z : ℂ, 0 < t.im → 0 < z.im →
            z * Polynomial.aeval t
              (Polynomial.C (1 - m) * diagKernelPoly (cond0 p) +
                Polynomial.C m * diagKernelPoly (cond1 p)) -
              Polynomial.aeval t (Polynomial.C m * diagKernelPoly (cond1 p)) ≠ 0 := by
          intro t z ht hz
          have heq :
              z * Polynomial.aeval t
                (Polynomial.C (1 - m) * diagKernelPoly (cond0 p) +
                  Polynomial.C m * diagKernelPoly (cond1 p)) -
                Polynomial.aeval t (Polynomial.C m * diagKernelPoly (cond1 p)) =
              kernelPoly p (Fin.snoc (fun _ : Fin n => t) z) := by
            rw [kernelPoly_snoc_diag hm0_pos hm1_lt t z, map_add]
            dsimp [m]
            ring
          rw [heq]
          refine kernelPoly_ne_zero hp fun i => ?_
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa using hz
          · simpa using ht
        obtain ⟨γ, u, hK_char_raw, hK0_char_raw, hK1_char_raw⟩ :=
          exists_arrowhead_realization hm0_pos hm1_lt
            (diagKernelPoly_monic hp0.2.1) (diagKernelPoly_natDegree hp0.2.1)
            (diagKernelPoly_monic hp1.2.1) (diagKernelPoly_natDegree hp1.2.1) hstab
        have hdiag_herm : (Matrix.diagonal γ).IsHermitian := by
          ext i j
          simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial, eq_comm]
          split_ifs with h
          · rw [h]
          · rfl
        have hK_char : (blockMatrix (Matrix.diagonal γ) u m).charpoly =
            ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (lam i)) := by
          rw [hK_char_raw, ← diagKernelPoly_split hm0_pos hm1_lt, hlam]
        have hK0_char : (Matrix.diagonal γ + (1 - m)⁻¹ • Matrix.vecMulVec u u).charpoly =
            ∏ i : Fin n, (Polynomial.X - Polynomial.C (alpha i)) := by
          rw [hK0_char_raw, halpha]
        have hK1_char : (Matrix.diagonal γ - m⁻¹ • Matrix.vecMulVec u u).charpoly =
            ∏ i : Fin n, (Polynomial.X - Polynomial.C (beta i)) := by
          rw [hK1_char_raw, hbeta]
        have hlam_bounds : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 :=
          roots_in_unit_interval_of_diagKernelPoly_eq hp.1 hp.2.1 hlam
        have hmaj_step : Majorizes
            (fun A : {A : Finset (Fin (n + 1)) // A.card = k} => prodBern lam A.1)
            (Sum.elim
              (fun B : {B : Finset (Fin n) // B.card = k} => (1 - m) * prodBern alpha B.1)
              (fun B : {B : Finset (Fin n) // B.card + 1 = k} => m * prodBern beta B.1) ∘
              splitLevelEquiv n k) :=
          compound_block_majorization hdiag_herm u hm0_pos hm1_lt hlam_bounds
            hK_char hK0_char hK1_char k
        have hih0_scaled : Majorizes
            (fun B : {B : Finset (Fin n) // B.card = k} => (1 - m) * prodBern alpha B.1)
            (fun B : {B : Finset (Fin n) // B.card = k} => (1 - m) * cond0 p B.1) :=
          (ih (cond0 p) hp0 alpha halpha k).smul_nonneg (by linarith)
        have hih1_inr : Majorizes
            (fun B : {B : Finset (Fin n) // B.card + 1 = k} => prodBern beta B.1)
            (fun B : {B : Finset (Fin n) // B.card + 1 = k} => cond1 p B.1) := by
          cases k with
          | zero =>
            refine ⟨Finset.sum_congr rfl fun B _ => (Nat.succ_ne_zero _ B.2).elim,
              fun S => ⟨S, rfl, le_of_eq (Finset.sum_congr rfl fun B _ =>
                (Nat.succ_ne_zero _ B.2).elim)⟩⟩
          | succ k' =>
            let e : {B : Finset (Fin n) // B.card + 1 = k' + 1} ≃
                {B : Finset (Fin n) // B.card = k'} :=
              { toFun := fun B => ⟨B.1, Nat.succ.inj B.2⟩
                invFun := fun B => ⟨B.1, congrArg Nat.succ B.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact (ih (cond1 p) hp1 beta hbeta k').congr_equiv e e
        have hih1_scaled : Majorizes
            (fun B : {B : Finset (Fin n) // B.card + 1 = k} => m * prodBern beta B.1)
            (fun B : {B : Finset (Fin n) // B.card + 1 = k} => m * cond1 p B.1) :=
          hih1_inr.smul_nonneg hm0_pos.le
        have hmaj_ind : Majorizes
            (Sum.elim
              (fun B : {B : Finset (Fin n) // B.card = k} => (1 - m) * prodBern alpha B.1)
              (fun B : {B : Finset (Fin n) // B.card + 1 = k} => m * prodBern beta B.1) ∘
              splitLevelEquiv n k)
            (fun A : {A : Finset (Fin (n + 1)) // A.card = k} => p A.1) := by
          refine ((hih0_scaled.sum_elim hih1_scaled).congr_equiv
            (splitLevelEquiv n k) (splitLevelEquiv n k)).congr (fun _ => rfl) (fun A => ?_)
          simp only [Function.comp_apply]
          cases hs : splitLevelEquiv n k A with
          | inl B =>
            simp only [Sum.elim_inl, cond0]
            rw [splitLevelEquiv_inl_val hs]
            exact mul_div_cancel₀ _ (by linarith)
          | inr B =>
            simp only [Sum.elim_inr, cond1]
            rw [splitLevelEquiv_inr_val hs]
            exact mul_div_cancel₀ _ hm0_pos.ne'
        exact hmaj_step.trans hmaj_ind

theorem alishahi_2006_sr_majorization_impl {n : ℕ} (p : Finset (Fin n) → ℝ)
    (hp : IsStronglyRayleigh p) (lam : Fin n → ℝ)
    (hlam : diagKernelPoly p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) :
    Majorizes (fun A : Finset (Fin n) => (∏ i ∈ A, lam i) * (∏ i ∈ Aᶜ, (1 - lam i))) p := by
  let e : Finset (Fin n) ≃ (k : Fin (n + 1)) × {A : Finset (Fin n) // A.card = k.1} :=
    { toFun := fun A =>
        ⟨⟨A.card, Nat.lt_succ_of_le (A.card_le_univ.trans_eq (Fintype.card_fin n))⟩, ⟨A, rfl⟩⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := fun x => by
        rcases x with ⟨⟨k, hk⟩, ⟨A, hA⟩⟩
        dsimp only at hA ⊢
        subst hA
        rfl }
  have hsig : Majorizes
      (fun x : (k : Fin (n + 1)) × {A : Finset (Fin n) // A.card = k.1} =>
        (∏ i ∈ x.2.1, lam i) * (∏ i ∈ x.2.1ᶜ, (1 - lam i)))
      (fun x : (k : Fin (n + 1)) × {A : Finset (Fin n) // A.card = k.1} => p x.2.1) :=
    Majorizes.sigma fun k : Fin (n + 1) =>
      alishahi_2006_sr_levelwise_majorization_impl p hp lam hlam k.1
  exact hsig.congr_equiv e e

end Alishahi2006SrMajorization
