module

public import BipartiteMstPnc.Defs
public import BipartiteMstPnc.RankDefs
public import BipartiteMstPnc.WeightDefs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import BipartiteMstPnc.TwoRowDefs
public import BipartiteMstPnc.PercolationDefs
public import BipartiteMstPnc.RectDefs
import BipartiteMstPnc.RectSpecialize
import BipartiteMstPnc.RectVertex
import BipartiteMstPnc.PercValue
import BipartiteMstPnc.PercLower
import BipartiteMstPnc.TwoRowLaw
import BipartiteMstPnc.WeightDraw
import BipartiteMstPnc.RankEvaluate
import BipartiteMstPnc.RankSymmetry
import BipartiteMstPnc.RankCount
import BipartiteMstPnc.RankTerminal
import BipartiteMstPnc.Proof
import BipartiteMstPnc.Finite.Pinned

@[expose] public section

open Real MeasureTheory Set
open scoped BigOperators

namespace BipartiteMST

theorem theorem1 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let hm1 : 1 ≤ m := Nat.le_of_succ_le hm
    let hn1 : 1 ≤ n := Nat.le_of_succ_le hn
    let S0 := initState m n hm1 hn1
    (m : ℝ) ^ 2 * expectedPhiL S0 + (n : ℝ) ^ 2 * expectedPhiR S0 =
      2 * ((m : ℝ) + n) ^ 2 * ((m : ℝ) + n - 1) -
        2 * (m : ℝ) * n * ((m : ℝ) + n) * expectedLength S0 -
        2 * expectedSkewedImb S0 :=
  BipartiteMSTProof.theorem1 m n hm hn

theorem theorem1_balanced (n : ℕ) (hn : 2 ≤ n) :
    let hn1 : 1 ≤ n := Nat.le_of_succ_le hn
    let S0 := initState n n hn1 hn1
    expectedPhi S0 =
      8 * (2 * (n : ℝ) - 1) - 4 * (n : ℝ) * expectedLength S0 - 2 * expectedBalImb S0 ∧
    (expectedPhi S0 + 2 * (2 * (n : ℝ) - 1)) / (2 * (n : ℝ)) =
      10 * (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) - 2 * expectedLength S0 -
        expectedBalImb S0 / (n : ℝ) :=
  BipartiteMSTProof.theorem1_balanced n hn

theorem theorem2 (n : ℕ) (hn : 2 ≤ n) :
    let j0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn⟩
    let j1 : Fin n := ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hn⟩
    let p0K := probK2n (fun ω : OmegaK2n n => inK2nMST ω true j0)
    let pRK := probK2n (fun ω : OmegaK2n n => inK2nMST ω true j0 ∧ inK2nMST ω false j0)
    let pLK := probK2n (fun ω : OmegaK2n n => inK2nMST ω true j0 ∧ inK2nMST ω true j1)
    let pDK := probK2n (fun ω : OmegaK2n n => inK2nMST ω true j0 ∧ inK2nMST ω false j1)
    p0K = ((n : ℝ) + 1) / (2 * n) ∧
    pRK = 1 / (n : ℝ) ∧ pRK = p0K ^ 2 - ((n : ℝ) - 1) ^ 2 / (4 * (n : ℝ) ^ 2) ∧ pRK < p0K ^ 2 ∧
    pLK = ((n : ℝ) + 2) / (4 * n) ∧ pLK = p0K ^ 2 - 1 / (4 * (n : ℝ) ^ 2) ∧ pLK < p0K ^ 2 ∧
    pDK = ((n : ℝ) + 2) / (4 * n) ∧ pDK = p0K ^ 2 - 1 / (4 * (n : ℝ) ^ 2) ∧
      pDK < p0K ^ 2 :=
  BipartiteMSTProof.theorem2 n hn

theorem theorem3_percSum_bounds {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (S : BipState m m) :
    (∀ i : Fin S.k,
      0 ≤ ((S.a i : ℝ) - S.b i) * (q ^ S.b i - q ^ S.a i) *
        ∏ j ∈ Finset.univ.erase i, pi q (S.a j) (S.b j)) ∧
    ((∃ i : Fin S.k, S.a i ≠ S.b i) → 0 < percSum q S) ∧
    (N1 S : ℝ) * (1 - q) * q ^ (m - 1) ≤ percSum q S :=
  BipartiteMSTProof.theorem3_percSum_bounds hm hq0 hq1 S

theorem theorem3_integral_and_bound (n : ℕ) (hn : 2 ≤ n) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-t)) * Real.exp (-(2 * (n : ℝ) - 2) * t)) =
      1 / (2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1)) ∧
    4 - 2 / (n : ℝ) -
      2 * (n : ℝ) * ((n : ℝ) - 1) *
        (∫ t : ℝ in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-t)) * Real.exp (-(2 * (n : ℝ) - 2) * t)) =
      4 - 2 / (n : ℝ) - (n : ℝ) / (2 * (n : ℝ) - 1) :=
  BipartiteMSTProof.theorem3_integral_and_bound n hn

theorem theorem4_disjoint_pnc_n2 : pDisj 2 < (p0 2 2) ^ 2 :=
  BipartiteMSTProof.theorem4_disjoint_pnc_n2

theorem theorem4_adjacent_pnc (n : ℕ) (hn : 2 ≤ n) :
    pAdj n < (p0 n n) ^ 2 :=
  BipartiteMSTProof.theorem4_adjacent_pnc n hn

theorem theorem4_disjoint_pnc_ge17 (n : ℕ) (hn : 17 ≤ n) :
    pDisj n < (p0 n n) ^ 2 :=
  BipartiteMSTProof.theorem4_disjoint_pnc_ge17 n hn

theorem theorem4_pnc_ge17 (n : ℕ) (hn : 17 ≤ n) :
    pAdj n < (p0 n n) ^ 2 ∧ pDisj n < (p0 n n) ^ 2 :=
  BipartiteMSTProof.theorem4_pnc_ge17 n hn

theorem theorem4_disjoint_pnc_3_16 (n : ℕ) (hl : 3 ≤ n) (hu : n ≤ 16) :
    pDisj n < (p0 n n) ^ 2 :=
  MstDisjoint.pinned_disjoint n hl hu

theorem theorem4_pnc (n : ℕ) (hn : 2 ≤ n) :
    pAdj n < (p0 n n) ^ 2 ∧ pDisj n < (p0 n n) ^ 2 := by
  refine ⟨theorem4_adjacent_pnc n hn, ?_⟩
  by_cases h : n = 2
  · subst n
    exact theorem4_disjoint_pnc_n2
  by_cases hi : 17 ≤ n
  · exact theorem4_disjoint_pnc_ge17 n hi
  exact theorem4_disjoint_pnc_3_16 n (by omega) (by omega)

theorem theorem4_kruskal (n : ℕ) (hn : 2 ≤ n) (e f : Fin n × Fin n) (h : e ≠ f) :
    kruskalMarg n e = p0 n n ∧ kruskalMarg n f = p0 n n ∧
    kruskalJoint n e f = (if e.1 = f.1 ∨ e.2 = f.2 then pAdj n else pDisj n) ∧
    kruskalJoint n e f < kruskalMarg n e * kruskalMarg n f := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨ht,hd⟩ := RankMST.terminal n hn'
  obtain ⟨he,hf,hj⟩ := RankMST.identify n hn ht hd (RankMST.phi_avg n hn')
    RankMST.marg_eq RankMST.joint_eq e f h
  refine ⟨he,hf,hj,?_⟩
  rw [he, hf, hj, ← pow_two]
  split
  · exact (theorem4_pnc n hn).1
  · exact (theorem4_pnc n hn).2

theorem theorem4_iid_mst (n : ℕ) (hn : 2 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NoAtoms μ] (e f : Fin n × Fin n) (hne : e ≠ f) :
    let law := Measure.pi (fun _ : Fin n × Fin n => μ)
    let p := fun g => law.real {w | ∃ T, isMinimumTree w T ∧ g ∈ T}
    (∀ᵐ w ∂law, ∃! T, isMinimumTree w T) ∧
    p e = (2 * (n : ℝ) - 1) / (n : ℝ) ^ 2 ∧
    p f = (2 * (n : ℝ) - 1) / (n : ℝ) ^ 2 ∧
    law.real {w | ∃ T, isMinimumTree w T ∧ e ∈ T ∧ f ∈ T} < p e * p f := by
  have h₁ : 1 ≤ n := by omega
  let ν := Measure.pi (fun _ : Fin n × Fin n => μ)
  have marg (g : Fin n × Fin n) :
      (∀ᵐ w ∂ν, ∃! T, isMinimumTree w T) ∧
      ν.real {w | ∃ T, isMinimumTree w T ∧ g ∈ T} = kruskalMarg n g :=
    RankMST.iid_draw h₁ μ (fun T => g ∈ T) (fun x => x g)
      (fun x hx => by rw [RankMST.binary_value hx g]; congr 1)
  have joint : ν.real {w | ∃ T, isMinimumTree w T ∧ e ∈ T ∧ f ∈ T} = kruskalJoint n e f := by
    refine (RankMST.iid_draw h₁ μ (fun T => e ∈ T ∧ f ∈ T) (fun x => x e * x f) ?_).2
    intro x hx
    rw [RankMST.binary_value hx e, RankMST.binary_value hx f]
    by_cases a : e ∈ RankMST.chosen x <;> simp [a]
  obtain ⟨he,hf,_,hj⟩ := theorem4_kruskal n hn e f hne
  have formula : p0 n n = (2 * (n : ℝ) - 1) / (n : ℝ) ^ 2 := by rw [p0, two_mul, pow_two]
  exact ⟨(marg e).1, (marg e).2.trans (he.trans formula), (marg f).2.trans (hf.trans formula),
    joint.trans_lt (hj.trans_eq (congrArg₂ (· * ·) (marg e).2.symm (marg f).2.symm))⟩

theorem theorem2_iid_sampling (n : ℕ) (hn : 2 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NoAtoms μ] :
    let law := Measure.pi (fun _ : Bool × Fin n => μ)
    (∀ ω : Fin n × (Fin n → Bool),
      law.real {w | twoRowCell ω w} = 1 / ((n : ℝ) * 2 ^ n)) ∧
    (∀ᵐ w ∂law, ∃! ω : Fin n × (Fin n → Bool), twoRowCell ω w) ∧
    ∀ w ω, twoRowCell (n := n) ω w →
      (∃! T, isMinimumTree w T) ∧
      ∀ T, isMinimumTree w T → ∀ b j, (b, j) ∈ T ↔ ω.1 = j ∨ ω.2 j = b := by
  exact twoRowLaw n hn μ

open scoped Classical

theorem theorem3_conditioning (m : ℕ) (hm : 1 ≤ m) (x : Fin m)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    let q := 1 - p
    let D := ∑ w : Option (Fin m) × Option (Fin m) → Bool, edgeMass p w *
      ((if linked w (.inl none) (.inr none) then (1 : ℝ) else 0) -
       (if linked w (.inl none) (.inl (some x)) then (1 : ℝ) else 0))
    let a := fun C : Finset (Fin m ⊕ Fin m) =>
      (Finset.univ.filter fun i : Fin m => Sum.inl i ∈ C).card
    let b := fun C : Finset (Fin m ⊕ Fin m) =>
      (Finset.univ.filter fun j : Fin m => Sum.inr j ∈ C).card
    D = q / (2 * (m : ℝ)) * ∑ H : Fin m × Fin m → Bool, edgeMass p H *
      ∑ C ∈ coreParts H, ((a C : ℝ) - b C) * (q ^ b C - q ^ a C) *
        ∏ F ∈ (coreParts H).erase C, (q ^ a F + q ^ b F - q ^ (a F + b F)) ∧
    p * q ^ (2 * m) ≤ D ∧ 0 < D := by
  have eq := CorePerc.value hm p x
  have bound := (CorePerc.lower m hm p hp hp').trans_eq eq.symm
  exact ⟨eq, bound, (mul_pos hp (pow_pos (sub_pos.mpr hp') (2 * m))).trans_le bound⟩

theorem theorem1_iid_moments (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    let A := Option (Fin m)
    let B := Option (Fin n)
    let r := (m : ℝ) + 1
    let s := (n : ℝ) + 1
    let law := Measure.pi (fun _ : A × B => μ)
    let d := fun (T : Finset (A × B)) (v : A ⊕ B) =>
      ((T.filter fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v).card : ℝ)
    let Φ := fun T => r^2 * ∑ i, d T (.inl i) * (d T (.inl i) - 1) +
      s^2 * ∑ j, d T (.inr j) * (d T (.inr j) - 1)
    let flow := fun (f : (A × B → Bool) → ℝ) (t : ℝ) =>
      ∑ w, (∏ e, if w e then 1 - Real.exp (-t) else Real.exp (-t)) * f w
    let K := fun w : A × B → Bool => ((rectParts w).card : ℝ) - 1
    let W := fun w : A × B → Bool => ∑ C ∈ rectParts w,
      (s * (Finset.univ.filter fun i : A => Sum.inl i ∈ C).card -
       r * (Finset.univ.filter fun j : B => Sum.inr j ∈ C).card) ^ 2
    let L := ∫ t in Set.Ioi (0 : ℝ), flow K t
    let I := ∫ t in Set.Ioi (0 : ℝ), flow W t
    (∀ᵐ w ∂law, ∃! T, isMinimumTree w T) ∧
    IntegrableOn (flow K) (Set.Ioi 0) ∧ IntegrableOn (flow W) (Set.Ioi 0) ∧
    (∑ T, law.real {w | isMinimumTree w T} * Φ T) =
      2 * (r+s)^2 * (r+s-1) - 2*r*s*(r+s)*L - 2*I ∧
    ((∀ t : ℝ, 0 ≤ t → μ.real (Set.Iic t) = 1 - Real.exp (-t)) →
      (∫⁻ w, ∑ T, if isMinimumTree w T then ∑ e ∈ T, ENNReal.ofReal (w e)
        else 0 ∂law) = ENNReal.ofReal L) ∧
    (m = n → I / s^2 ≤ 4 - 2/s - s/(2*s-1) ∧ (n = 1 → I / s^2 = 7/3)) := by
  obtain ⟨hu,hk,hw,he,hl⟩ := Rect.moments (A := Option (Fin m)) (B := Option (Fin n)) μ
  unfold Rect.value at he hl
  unfold Rect.phi at he
  simp only [Rect.W_eq, Rect.deg_eq, Rect.flow_eq, Fintype.card_option, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one] at hk hw he hl
  refine ⟨hu,hk,hw,he,hl,?_⟩
  intro h
  subst m
  have hb := Rect.balanced_bound n hn
  unfold Rect.value at hb
  simp only [Rect.W_eq, Rect.flow_eq] at hb
  exact hb

end BipartiteMST
