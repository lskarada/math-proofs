module

public import RechtReAMGM.Part3_Deg5Cert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public section
open Matrix BigOperators Finset
open scoped ComplexOrder

namespace RechtReAMGM

/-! ## 1. Pure-Kernel Constant-Matrix PSD & Noncommutative IE Evaluators -/

/-- Lift `checkPointDD` on a constant integer matrix `M` directly to `Matrix.PosSemidef`. -/
def matConstPoly {d : ℕ} (M : Fin d → Fin d → NP) : Fin d → Fin d → List NP :=
  fun i j => [M i j]

lemma posSemidef_of_checkPointDD {d : ℕ} (C M : Fin d → Fin d → NP)
    (hcheck : checkPointDD d C (matConstPoly M) 0 = true) :
    (Matrix.of fun i j : Fin d => npVal (M i j)).PosSemidef := by
  have hcheck' := hcheck
  unfold checkPointDD at hcheck'
  simp only [Bool.and_eq_true] at hcheck'
  have hsym := checkSymPoly_spec hcheck'.1.2 0
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    have hij := hsym j i
    simp only [matConstPoly, evalPolyNP, zero_mul, add_zero] at hij
    exact hij
  · intro x
    let Q : Fin d → Matrix (Fin 1) (Fin 1) ℝ := fun i => Matrix.of fun _ _ => x i
    have hnn := qForm_poly_congruence_point_nonneg (H := (1 : Matrix (Fin 1) (Fin 1) ℝ))
      Matrix.PosSemidef.one Q C (matConstPoly M) 0 hcheck (fun _ => 1)
    have hq : ∀ i j : Fin d, qForm ((Q i)ᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q j) (fun _ => 1) =
        x i * x j := by
      intro i j
      unfold qForm Q
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hsum_eq :
        (star x ⬝ᵥ ((Matrix.of fun i j => npVal (M i j)) *ᵥ x)) =
        ∑ i : Fin d, ∑ j : Fin d, evalPolyNP (matConstPoly M i j) (0 : ℝ) *
          qForm ((Q i)ᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q j) (fun _ => 1) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum,
        hq, matConstPoly, evalPolyNP, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_eq]
    simpa using hnn

/-- Pure-kernel difference matrix `(diagScale • I - ∑ r, A r)`. -/
def diffMatNP {n d : ℕ} (diagScale : Nat) (A : Fin n → Fin d → Fin d → NP) :
    Fin d → Fin d → NP :=
  fun i j =>
    npSub (if Nat.beq i.1 j.1 then (diagScale, 0) else (0, 0))
          (foldFin n (fun r acc => npAdd (A r i j) acc) (0, 0))

lemma diffMatNP_eval {n d : ℕ} (diagScale : Nat) (A : Fin n → Fin d → Fin d → NP) :
    (Matrix.of fun i j : Fin d => npVal (diffMatNP diagScale A i j)) =
      (diagScale : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      ∑ r : Fin n, Matrix.of (fun i j => npVal (A r i j)) := by
  ext i j
  simp only [diffMatNP, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.sum_apply, smul_eq_mul, npVal_sub, foldFin_npAdd_eval]
  have hz : npVal (0, 0) = 0 := by unfold npVal; simp
  rw [hz, add_zero]
  by_cases hij : i = j
  · subst hij
    simp only [Nat.beq_refl, ↓reduceIte, mul_one, npVal, Nat.cast_zero, sub_zero]
  · have hbeq : Nat.beq i.1 j.1 = false := by
      cases hb : Nat.beq i.1 j.1 with
      | false => rfl
      | true => exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hb)) hij
    simp only [hij, hbeq, Bool.false_eq_true, ↓reduceIte, mul_zero, npVal, Nat.cast_zero, sub_zero]

/-- Pure-kernel all-subsets list for `Fin n` (each subset is `Nodup`). -/
def allSubsets : (n : ℕ) → List (List (Fin n))
  | 0 => [[]]
  | n + 1 =>
      let prev := allSubsets n
      prev.map (List.map Fin.castSucc) ++
      prev.map (fun s => Fin.last n :: s.map Fin.castSucc)

lemma allSubsets_nodup_mem : ∀ (n : ℕ) (s : List (Fin n)), s ∈ allSubsets n → s.Nodup := by
  intro n
  induction n with
  | zero =>
    intro s hs; simp only [allSubsets, List.mem_singleton] at hs; subst hs; exact List.nodup_nil
  | succ n ih =>
    intro s hs
    simp only [allSubsets, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact (ih t ht).map (Fin.castSucc_injective n)
    · refine List.nodup_cons.mpr ⟨?_, (ih t ht).map (Fin.castSucc_injective n)⟩
      simp only [List.mem_map, not_exists, not_and]
      intro a _ heq
      exact Fin.castSucc_ne_last a heq

lemma sum_finset_eq_allSubsets : ∀ (n : ℕ) (f : Finset (Fin n) → ℝ),
    (∑ U : Finset (Fin n), f U) = ((allSubsets n).map fun s => f s.toFinset).sum := by
  intro n
  induction n with
  | zero =>
    intro f
    have huniq : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext U
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty U
    rw [huniq, Finset.sum_singleton]
    simp [allSubsets]
  | succ n ih =>
    intro f
    let e0 : Finset (Fin n) ↪ Finset (Fin (n + 1)) :=
      ⟨fun U => U.map Fin.castSuccEmb, fun U1 U2 h => Finset.map_injective Fin.castSuccEmb h⟩
    let e1 : Finset (Fin n) ↪ Finset (Fin (n + 1)) :=
      ⟨fun U => insert (Fin.last n) (U.map Fin.castSuccEmb), by
        intro U1 U2 h
        have hnot : ∀ U : Finset (Fin n), Fin.last n ∉ U.map Fin.castSuccEmb := by
          intro U hmem
          simp only [Finset.mem_map, Fin.castSuccEmb_apply] at hmem
          obtain ⟨a, _, ha⟩ := hmem
          exact Fin.castSucc_ne_last a ha
        have heq := congrArg (fun S => S.erase (Fin.last n)) h
        simp only [Finset.erase_insert (hnot U1), Finset.erase_insert (hnot U2)] at heq
        exact Finset.map_injective Fin.castSuccEmb heq⟩
    have he0 : ∀ V : Finset (Fin n), e0 V = V.map Fin.castSuccEmb := fun _ => rfl
    have he1 : ∀ V : Finset (Fin n), e1 V = insert (Fin.last n) (V.map Fin.castSuccEmb) := fun _ => rfl
    have hdisj : Disjoint (univ.map e0) (univ.map e1) := by
      rw [Finset.disjoint_left]
      intro U hU0 hU1
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hU0 hU1
      obtain ⟨V0, rfl⟩ := hU0
      obtain ⟨V1, hV1⟩ := hU1
      have hlast : Fin.last n ∈ e0 V0 := by
        rw [← hV1, he1]; exact Finset.mem_insert_self _ _
      rw [he0] at hlast
      simp only [Finset.mem_map, Fin.castSuccEmb_apply] at hlast
      obtain ⟨a, _, ha⟩ := hlast
      exact Fin.castSucc_ne_last a ha
    have hunion : (univ : Finset (Finset (Fin (n + 1)))) = univ.map e0 ∪ univ.map e1 := by
      ext U
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
      let V : Finset (Fin n) := univ.filter (fun a => a.castSucc ∈ U)
      by_cases hlast : Fin.last n ∈ U
      · right; refine ⟨V, ?_⟩
        rw [he1]
        ext x
        refine Fin.lastCases ?_ (fun a => ?_) x
        · simp [hlast]
        · simp [V, Fin.castSucc_ne_last]
      · left; refine ⟨V, ?_⟩
        rw [he0]
        ext x
        refine Fin.lastCases ?_ (fun a => ?_) x
        · simp only [Finset.mem_map, Fin.castSuccEmb_apply, hlast, iff_false, not_exists, not_and]
          intro a _ ha; exact Fin.castSucc_ne_last a ha
        · simp [V]
    rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    rw [ih (fun U => f (e0 U)), ih (fun U => f (e1 U))]
    simp only [allSubsets, List.map_append, List.sum_append, List.map_map]
    congr 1
    · congr 1
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_apply, he0]
      congr 1; ext x
      simp [List.mem_toFinset]
    · congr 1
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_apply, he1]
      congr 1; ext x
      simp [List.mem_toFinset]

/-- Pure-kernel integer matrix-vector multiplication, iterated power, and dot product. -/
def matVecNP (d : ℕ) (B : Fin d → Fin d → NP) (w : Fin d → NP) : Fin d → NP :=
  fun i => foldFin d (fun j acc => npAdd (npMul (B i j) (w j)) acc) (0, 0)

def matPowVecNP (d : ℕ) (B : Fin d → Fin d → NP) : ℕ → (Fin d → NP) → (Fin d → NP)
  | 0, w => w
  | m + 1, w => matVecNP d B (matPowVecNP d B m w)

def dotNP (d : ℕ) (u w : Fin d → NP) : NP :=
  foldFin d (fun i acc => npAdd (npMul (u i) (w i)) acc) (0, 0)

def sumSubsetMatNP {n d : ℕ} (A : Fin n → Fin d → Fin d → NP) (s : List (Fin n)) :
    Fin d → Fin d → NP :=
  fun i j => s.foldl (fun acc r => npAdd acc (A r i j)) (0, 0)

def ieCoeffNP (n m k : ℕ) : NP :=
  if Nat.ble 1 k && Nat.ble k m then
    let ch := Nat.choose (n - k) (m - k)
    if Nat.beq ((m - k) % 2) 0 then (ch, 0) else (0, ch)
  else (0, 0)

/-- Pure-kernel Noncommutative IE evaluator for `qForm (distinctWordSum m A) v`. -/
def ieQFormNP (n m d : ℕ) (A : Fin n → Fin d → Fin d → NP) (v : Fin d → NP) : NP :=
  (allSubsets n).foldl (fun acc s =>
    let c := ieCoeffNP n m s.length
    if npEq c (0, 0) then acc
    else
      let B := sumSubsetMatNP A s
      let q := dotNP d v (matPowVecNP d B m v)
      npAdd acc (npMul c q)) (0, 0)

lemma npVal_matVecNP {d : ℕ} (B : Fin d → Fin d → NP) (w : Fin d → NP) (i : Fin d) :
    npVal (matVecNP d B w i) =
      ((Matrix.of fun r s => npVal (B r s)) *ᵥ (fun j => npVal (w j))) i := by
  unfold matVecNP
  rw [foldFin_npAdd_eval]
  have hz : npVal (0, 0) = 0 := by unfold npVal; simp
  rw [hz, add_zero]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => npVal_mul _ _

lemma npVal_matPowVecNP {d : ℕ} (B : Fin d → Fin d → NP) (m : ℕ) (w : Fin d → NP) (i : Fin d) :
    npVal (matPowVecNP d B m w i) =
      (((Matrix.of fun r s => npVal (B r s)) ^ m) *ᵥ (fun j => npVal (w j))) i := by
  induction m generalizing i with
  | zero => simp [matPowVecNP]
  | succ m ih =>
    simp only [matPowVecNP]
    rw [npVal_matVecNP]
    have hfun : (fun j => npVal (matPowVecNP d B m w j)) =
        ((Matrix.of fun r s => npVal (B r s)) ^ m) *ᵥ (fun j => npVal (w j)) := funext ih
    rw [hfun, Matrix.mulVec_mulVec, ← pow_succ']

lemma npVal_dotNP {d : ℕ} (u w : Fin d → NP) :
    npVal (dotNP d u w) = (fun i => npVal (u i)) ⬝ᵥ (fun i => npVal (w i)) := by
  unfold dotNP
  rw [foldFin_npAdd_eval]
  have hz : npVal (0, 0) = 0 := by unfold npVal; simp
  rw [hz, add_zero]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => npVal_mul _ _

lemma npVal_sumSubsetMatNP {n d : ℕ} (A : Fin n → Fin d → Fin d → NP)
    (s : List (Fin n)) (hs : s.Nodup) :
    (Matrix.of fun i j => npVal (sumSubsetMatNP A s i j)) =
      ∑ r ∈ s.toFinset, Matrix.of (fun i j => npVal (A r i j)) := by
  ext i j
  simp only [sumSubsetMatNP, Matrix.of_apply, Matrix.sum_apply]
  have hfold : ∀ (l : List (Fin n)) (acc : NP),
      npVal (l.foldl (fun a r => npAdd a (A r i j)) acc) =
      npVal acc + (l.map fun r => npVal (A r i j)).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons r rs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, npVal_add]; ring
  rw [hfold]
  have hz : npVal (0, 0) = 0 := by unfold npVal; simp
  rw [hz, zero_add, ← List.sum_toFinset _ hs]

lemma npVal_ieCoeffNP (n m k : ℕ) :
    npVal (ieCoeffNP n m k) =
      if 1 ≤ k ∧ k ≤ m then ((-1 : ℝ) ^ (m - k) * (Nat.choose (n - k) (m - k) : ℝ)) else 0 := by
  unfold ieCoeffNP
  by_cases hkm : 1 ≤ k ∧ k ≤ m
  · have hb1 : Nat.ble 1 k = true := Nat.ble_eq_true_of_le hkm.1
    have hb2 : Nat.ble k m = true := Nat.ble_eq_true_of_le hkm.2
    simp only [hkm.1, hkm.2, and_self, hb1, hb2, Bool.and_self, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one (m - k) with heven | hodd
    · simp only [heven, Nat.beq_refl, ↓reduceIte, npVal, Nat.cast_zero, sub_zero]
      have hpow : (-1 : ℝ) ^ (m - k) = 1 :=
        Even.neg_one_pow (Nat.even_iff.mpr heven)
      rw [hpow, one_mul]
    · have hneq : Nat.beq ((m - k) % 2) 0 = false := by rw [hodd]; rfl
      simp only [hneq, Bool.false_eq_true, ↓reduceIte, npVal, Nat.cast_zero, zero_sub]
      have hpow : (-1 : ℝ) ^ (m - k) = -1 :=
        Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
      rw [hpow]; ring
  · have hbf : (Nat.ble 1 k && Nat.ble k m) = false := by
      cases hb1 : Nat.ble 1 k with
      | false => simp
      | true =>
        cases hb2 : Nat.ble k m with
        | false => simp
        | true => exact absurd ⟨Nat.le_of_ble_eq_true hb1, Nat.le_of_ble_eq_true hb2⟩ hkm
    simp only [hkm, hbf, Bool.false_eq_true, ↓reduceIte, npVal, Nat.cast_zero, sub_zero]

lemma npVal_ieQFormNP {n m d : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (A : Fin n → Fin d → Fin d → NP) (v : Fin d → NP) :
    npVal (ieQFormNP n m d A v) =
      qForm (distinctWordSum m (fun r => Matrix.of fun i j => npVal (A r i j)))
        (fun i => npVal (v i)) := by
  let A_r : Fin n → Matrix (Fin d) (Fin d) ℝ := fun r => Matrix.of fun i j => npVal (A r i j)
  let v_r : Fin d → ℝ := fun i => npVal (v i)
  -- Step 1: Evaluate `ieQFormNP` as a `List.sum` over `allSubsets n`
  have hfold : ∀ (l : List (List (Fin n))) (acc : NP),
      (∀ s ∈ l, s.Nodup) →
      npVal (l.foldl (fun a s =>
        let c := ieCoeffNP n m s.length
        if npEq c (0, 0) then a
        else npAdd a (npMul c (dotNP d v (matPowVecNP d (sumSubsetMatNP A s) m v)))) acc) =
      npVal acc + (l.map fun s =>
        (if 1 ≤ s.toFinset.card ∧ s.toFinset.card ≤ m then
          ((-1 : ℝ) ^ (m - s.toFinset.card) * (Nat.choose (n - s.toFinset.card) (m - s.toFinset.card) : ℝ))
         else 0) * qForm ((∑ r ∈ s.toFinset, A_r r) ^ m) v_r).sum := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons s ss ih =>
      intro acc hnd
      have hs_nd : s.Nodup := hnd s (List.mem_cons_self ..)
      have hss_nd : ∀ t ∈ ss, t.Nodup := fun t ht => hnd t (List.mem_cons_of_mem s ht)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hcard : s.toFinset.card = s.length := List.toFinset_card_of_nodup hs_nd
      have hc_eval : npVal (ieCoeffNP n m s.length) =
          if 1 ≤ s.toFinset.card ∧ s.toFinset.card ≤ m then
            ((-1 : ℝ) ^ (m - s.toFinset.card) * (Nat.choose (n - s.toFinset.card) (m - s.toFinset.card) : ℝ))
          else 0 := by rw [hcard, npVal_ieCoeffNP]
      by_cases hc0 : npEq (ieCoeffNP n m s.length) (0, 0) = true
      · simp only [hc0, ↓reduceIte]
        rw [ih acc hss_nd]
        have hzero : npVal (ieCoeffNP n m s.length) = 0 := by
          have := npVal_eq hc0; simpa [npVal] using this
        rw [← hc_eval, hzero, zero_mul, zero_add]
      · have hcf : npEq (ieCoeffNP n m s.length) (0, 0) = false := Bool.eq_false_iff.mpr hc0
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        rw [ih _ hss_nd, npVal_add, npVal_mul, hc_eval, npVal_dotNP]
        have hpow_eq : (fun i => npVal (matPowVecNP d (sumSubsetMatNP A s) m v i)) =
            ((∑ r ∈ s.toFinset, A_r r) ^ m) *ᵥ v_r := by
          funext i
          rw [npVal_matPowVecNP, npVal_sumSubsetMatNP A s hs_nd]
        rw [hpow_eq]
        have hqf : v_r ⬝ᵥ (((∑ r ∈ s.toFinset, A_r r) ^ m) *ᵥ v_r) =
            qForm ((∑ r ∈ s.toFinset, A_r r) ^ m) v_r := by
          unfold qForm; simp [RCLike.re_to_real]
        rw [hqf]; ring
  unfold ieQFormNP
  rw [hfold (allSubsets n) (0, 0) (allSubsets_nodup_mem n)]
  have hz : npVal (0, 0) = 0 := by unfold npVal; simp
  rw [hz, zero_add]
  rw [← sum_finset_eq_allSubsets n (fun U =>
    (if 1 ≤ U.card ∧ U.card ≤ m then
      ((-1 : ℝ) ^ (m - U.card) * (Nat.choose (n - U.card) (m - U.card) : ℝ))
     else 0) * qForm ((∑ r ∈ U, A_r r) ^ m) v_r)]
  -- Step 2: Collapse `∑ U : Finset (Fin n)` to `distinctWordSum_eq_ie`
  rw [distinctWordSum_eq_ie hm1 hmn A_r, qForm_sum]
  have hterm_k : ∀ k ∈ Finset.Icc 1 m,
      qForm (((-1 : ℤ) ^ (m - k) * (Nat.choose (n - k) (m - k) : ℤ)) •
        ∑ U ∈ Finset.powersetCard k (univ : Finset (Fin n)), (∑ r ∈ U, A_r r) ^ m) v_r =
      ∑ U ∈ Finset.powersetCard k (univ : Finset (Fin n)),
        ((-1 : ℝ) ^ (m - k) * (Nat.choose (n - k) (m - k) : ℝ)) * qForm ((∑ r ∈ U, A_r r) ^ m) v_r := by
    intro k _
    have hsmul : ∀ (z : ℤ) (M : Matrix (Fin d) (Fin d) ℝ),
        z • M = ((z : ℝ) : ℝ) • M := fun z M => by
      ext i j; simp [zsmul_eq_mul]
    have hq_smul := qForm_smul_real (𝕜 := ℝ)
      (((-1 : ℤ) ^ (m - k) * (Nat.choose (n - k) (m - k) : ℤ) : ℤ) : ℝ)
      (∑ U ∈ Finset.powersetCard k (univ : Finset (Fin n)), (∑ r ∈ U, A_r r) ^ m) v_r
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hq_smul
    rw [hsmul, hq_smul, qForm_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    push_cast; rfl
  rw [Finset.sum_congr rfl hterm_k]
  -- Match `∑ U : Finset (Fin n)` with `∑ k ∈ Icc 1 m, ∑ U ∈ powersetCard k univ`
  have hgroup :
      (∑ k ∈ Finset.Icc 1 m, ∑ U ∈ Finset.powersetCard k (univ : Finset (Fin n)),
        ((-1 : ℝ) ^ (m - k) * (Nat.choose (n - k) (m - k) : ℝ)) * qForm ((∑ r ∈ U, A_r r) ^ m) v_r) =
      ∑ k ∈ Finset.Icc 1 m, ∑ U : Finset (Fin n),
        if U.card = k then
          ((-1 : ℝ) ^ (m - U.card) * (Nat.choose (n - U.card) (m - U.card) : ℝ)) *
            qForm ((∑ r ∈ U, A_r r) ^ m) v_r
        else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun U hU => ?_
    · ext U; simp [Finset.mem_powersetCard]
    · have hUk : U.card = k := (Finset.mem_filter.mp hU).2
      rw [hUk]
  rw [hgroup, Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hU : 1 ≤ U.card ∧ U.card ≤ m
  · simp only [hU.1, hU.2, and_self, ↓reduceIte]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_Icc.mpr hU]
  · simp only [hU, ↓reduceIte, zero_mul]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hne : U.card ≠ k := fun heq => hU (heq ▸ Finset.mem_Icc.mp hk)
    simp [hne]

/-- Pure-kernel master theorem for scaled real counterexamples (lower or upper!). -/
lemma ce_lower_of_checks {n m d : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (denEff : ℕ) (hden : 0 < denEff)
    (A : Fin n → Fin d → Fin d → NP) (v : Fin d → NP)
    (CA : Fin n → Fin d → Fin d → NP) (Cdiff : Fin d → Fin d → NP)
    (hCA : ∀ r : Fin n, checkPointDD d (CA r) (matConstPoly (A r)) 0 = true)
    (hCdiff : checkPointDD d Cdiff (matConstPoly (diffMatNP (n * denEff) A)) 0 = true)
    (hstrict : npLt (ieQFormNP n m d A v)
      (npNeg (npMul (Nat.descFactorial n m * denEff ^ m, 0) (dotNP d v v))) = true) :
    ∃ (A' : Fin n → Matrix (Fin d) (Fin d) ℝ) (v' : Fin d → ℝ),
      (∀ i, (A' i).PosSemidef) ∧
      ((n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - ∑ i, A' i).PosSemidef ∧
      qForm (distinctWordSum m A') v' < -(Nat.descFactorial n m : ℝ) * qForm 1 v' := by
  let A_int : Fin n → Matrix (Fin d) (Fin d) ℝ := fun r => Matrix.of fun i j => npVal (A r i j)
  let invD : ℝ := ((denEff : ℝ))⁻¹
  have hden_pos : (0 : ℝ) < (denEff : ℝ) := Nat.cast_pos.mpr hden
  have hinv_nn : 0 ≤ invD := inv_nonneg.mpr (le_of_lt hden_pos)
  let A' : Fin n → Matrix (Fin d) (Fin d) ℝ := fun r => invD • A_int r
  let v' : Fin d → ℝ := fun i => npVal (v i)
  refine ⟨A', v', ?_, ?_, ?_⟩
  · intro r
    exact posSemidef_smul_nonneg (posSemidef_of_checkPointDD (CA r) (A r) (hCA r)) hinv_nn
  · have hdiff_psd := posSemidef_of_checkPointDD Cdiff (diffMatNP (n * denEff) A) hCdiff
    rw [diffMatNP_eval] at hdiff_psd
    have hBeq : (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - ∑ r, A' r =
        invD • (((n * denEff : ℕ) : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - ∑ r, A_int r) := by
      rw [smul_sub, smul_smul, Finset.smul_sum]
      push_cast
      have h1 : invD * ((n : ℝ) * (denEff : ℝ)) = (n : ℝ) := by
        dsimp only [invD]; field_simp [ne_of_gt hden_pos]
      rw [h1]
    rw [hBeq]
    exact posSemidef_smul_nonneg hdiff_psd hinv_nn
  · have hlt := npVal_lt hstrict
    rw [npVal_ieQFormNP hm1 hmn A v, npVal_neg, npVal_mul, npVal_dotNP] at hlt
    have hscale_dw : distinctWordSum m A' = (invD ^ m) • distinctWordSum m A_int := by
      unfold distinctWordSum
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hprod : ∀ (k : ℕ) (f : Fin k → Matrix (Fin d) (Fin d) ℝ),
          (List.ofFn fun i => invD • f i).prod = (invD ^ k) • (List.ofFn f).prod := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro f
          rw [List.ofFn_succ, List.prod_cons, ih (fun i => f i.succ),
            List.ofFn_succ, List.prod_cons, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']
      exact hprod m (fun k => A_int (σ k))
    have hq1 : qForm (1 : Matrix (Fin d) (Fin d) ℝ) v' = v' ⬝ᵥ v' := by
      unfold qForm; simp [RCLike.re_to_real]
    have hpow_pos : (0 : ℝ) < (denEff : ℝ) ^ m := pow_pos hden_pos m
    have hq_smul : qForm (invD ^ m • distinctWordSum m A_int) v' =
        invD ^ m * qForm (distinctWordSum m A_int) v' :=
      qForm_smul_real (𝕜 := ℝ) (invD ^ m) (distinctWordSum m A_int) v'
    rw [hscale_dw, hq_smul, hq1]
    have hlt' : qForm (distinctWordSum m A_int) v' <
        -((Nat.descFactorial n m : ℝ) * (denEff : ℝ) ^ m * (v' ⬝ᵥ v')) := by
      simpa [npVal, Nat.cast_mul, Nat.cast_pow, A_int, v'] using hlt
    have hmul := mul_lt_mul_of_pos_left hlt' (inv_pos.mpr hpow_pos)
    have hinv_pow : ((denEff : ℝ) ^ m)⁻¹ = invD ^ m := by
      dsimp only [invD]; rw [inv_pow]
    rw [hinv_pow] at hmul
    have hrhs_simp : invD ^ m * -((Nat.descFactorial n m : ℝ) * (denEff : ℝ) ^ m * (v' ⬝ᵥ v')) =
        -(Nat.descFactorial n m : ℝ) * (v' ⬝ᵥ v') := by
      rw [← hinv_pow]; field_simp [ne_of_gt hpow_pos]
    linarith

lemma ce_upper_of_checks {n m d : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (denEff : ℕ) (hden : 0 < denEff)
    (A : Fin n → Fin d → Fin d → NP) (v : Fin d → NP)
    (CA : Fin n → Fin d → Fin d → NP) (Cdiff : Fin d → Fin d → NP)
    (hCA : ∀ r : Fin n, checkPointDD d (CA r) (matConstPoly (A r)) 0 = true)
    (hCdiff : checkPointDD d Cdiff (matConstPoly (diffMatNP (n * denEff) A)) 0 = true)
    (hstrict : npLt (npMul (Nat.descFactorial n m * denEff ^ m, 0) (dotNP d v v))
      (ieQFormNP n m d A v) = true) :
    ∃ (A' : Fin n → Matrix (Fin d) (Fin d) ℝ) (v' : Fin d → ℝ),
      (∀ i, (A' i).PosSemidef) ∧
      ((n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - ∑ i, A' i).PosSemidef ∧
      (Nat.descFactorial n m : ℝ) * qForm 1 v' < qForm (distinctWordSum m A') v' := by
  let A_int : Fin n → Matrix (Fin d) (Fin d) ℝ := fun r => Matrix.of fun i j => npVal (A r i j)
  let invD : ℝ := ((denEff : ℝ))⁻¹
  have hden_pos : (0 : ℝ) < (denEff : ℝ) := Nat.cast_pos.mpr hden
  have hinv_nn : 0 ≤ invD := inv_nonneg.mpr (le_of_lt hden_pos)
  let A' : Fin n → Matrix (Fin d) (Fin d) ℝ := fun r => invD • A_int r
  let v' : Fin d → ℝ := fun i => npVal (v i)
  refine ⟨A', v', ?_, ?_, ?_⟩
  · intro r
    exact posSemidef_smul_nonneg (posSemidef_of_checkPointDD (CA r) (A r) (hCA r)) hinv_nn
  · have hdiff_psd := posSemidef_of_checkPointDD Cdiff (diffMatNP (n * denEff) A) hCdiff
    rw [diffMatNP_eval] at hdiff_psd
    have hBeq : (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - ∑ r, A' r =
        invD • (((n * denEff : ℕ) : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - ∑ r, A_int r) := by
      rw [smul_sub, smul_smul, Finset.smul_sum]
      push_cast
      have h1 : invD * ((n : ℝ) * (denEff : ℝ)) = (n : ℝ) := by
        dsimp only [invD]; field_simp [ne_of_gt hden_pos]
      rw [h1]
    rw [hBeq]
    exact posSemidef_smul_nonneg hdiff_psd hinv_nn
  · have hlt := npVal_lt hstrict
    rw [npVal_ieQFormNP hm1 hmn A v, npVal_mul, npVal_dotNP] at hlt
    have hscale_dw : distinctWordSum m A' = (invD ^ m) • distinctWordSum m A_int := by
      unfold distinctWordSum
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hprod : ∀ (k : ℕ) (f : Fin k → Matrix (Fin d) (Fin d) ℝ),
          (List.ofFn fun i => invD • f i).prod = (invD ^ k) • (List.ofFn f).prod := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro f
          rw [List.ofFn_succ, List.prod_cons, ih (fun i => f i.succ),
            List.ofFn_succ, List.prod_cons, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']
      exact hprod m (fun k => A_int (σ k))
    have hq1 : qForm (1 : Matrix (Fin d) (Fin d) ℝ) v' = v' ⬝ᵥ v' := by
      unfold qForm; simp [RCLike.re_to_real]
    have hpow_pos : (0 : ℝ) < (denEff : ℝ) ^ m := pow_pos hden_pos m
    have hq_smul : qForm (invD ^ m • distinctWordSum m A_int) v' =
        invD ^ m * qForm (distinctWordSum m A_int) v' :=
      qForm_smul_real (𝕜 := ℝ) (invD ^ m) (distinctWordSum m A_int) v'
    rw [hscale_dw, hq_smul, hq1]
    have hlt' : (Nat.descFactorial n m : ℝ) * (denEff : ℝ) ^ m * (v' ⬝ᵥ v') <
        qForm (distinctWordSum m A_int) v' := by
      simpa [npVal, Nat.cast_mul, Nat.cast_pow, A_int, v'] using hlt
    have hmul := mul_lt_mul_of_pos_left hlt' (inv_pos.mpr hpow_pos)
    have hinv_pow : ((denEff : ℝ) ^ m)⁻¹ = invD ^ m := by
      dsimp only [invD]; rw [inv_pow]
    rw [hinv_pow] at hmul
    have hlhs_simp : invD ^ m * ((Nat.descFactorial n m : ℝ) * (denEff : ℝ) ^ m * (v' ⬝ᵥ v')) =
        (Nat.descFactorial n m : ℝ) * (v' ⬝ᵥ v') := by
      rw [← hinv_pow]; field_simp [ne_of_gt hpow_pos]
    linarith

/-! ## 2. Exact Counterexample Witnesses & Theorems 2b, 3a, 3b -/

/-! ### Counterexample `ce55`: (5, 5) lower 3×3 -/
private def ce55_A0 : Fin 3 → Fin 3 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (1967, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (0, 132)
  | ⟨0, _⟩, ⟨2, _⟩ => (0, 130)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 132)
  | ⟨1, _⟩, ⟨1, _⟩ => (255, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (0, 368)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 130)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 368)
  | ⟨2, _⟩, ⟨2, _⟩ => (593, 0)
  | _, _ => (0, 0)
private def ce55_C0 : Fin 3 → Fin 3 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (3, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (7, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (7, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (64, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (42, 0)
  | _, _ => (0, 0)
private def ce55_A1 : Fin 3 → Fin 3 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (246, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (532, 0)
  | ⟨0, _⟩, ⟨2, _⟩ => (377, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (532, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (1502, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (398, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (377, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (398, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (1108, 0)
  | _, _ => (0, 0)
private def ce55_C1 : Fin 3 → Fin 3 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (6, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 11)
  | ⟨1, _⟩, ⟨1, _⟩ => (5, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 64)
  | ⟨2, _⟩, ⟨1, _⟩ => (19, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (16, 0)
  | _, _ => (0, 0)
private def ce55_A2 : Fin 3 → Fin 3 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (1179, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (0, 313)
  | ⟨0, _⟩, ⟨2, _⟩ => (770, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 313)
  | ⟨1, _⟩, ⟨1, _⟩ => (442, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (316, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (770, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (316, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (1265, 0)
  | _, _ => (0, 0)
private def ce55_C2 : Fin 3 → Fin 3 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (4, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (2, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (6, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 46)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 64)
  | ⟨2, _⟩, ⟨2, _⟩ => (44, 0)
  | _, _ => (0, 0)
private def ce55_A3 : Fin 3 → Fin 3 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (1100, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (610, 0)
  | ⟨0, _⟩, ⟨2, _⟩ => (0, 578)
  | ⟨1, _⟩, ⟨0, _⟩ => (610, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (1345, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (0, 110)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 578)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 110)
  | ⟨2, _⟩, ⟨2, _⟩ => (351, 0)
  | _, _ => (0, 0)
private def ce55_C3 : Fin 3 → Fin 3 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (3, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 2)
  | ⟨1, _⟩, ⟨1, _⟩ => (4, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (41, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 13)
  | ⟨2, _⟩, ⟨2, _⟩ => (64, 0)
  | _, _ => (0, 0)
private def ce55_A4 : Fin 3 → Fin 3 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (518, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (0, 698)
  | ⟨0, _⟩, ⟨2, _⟩ => (0, 439)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 698)
  | ⟨1, _⟩, ⟨1, _⟩ => (1467, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (0, 236)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 439)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 236)
  | ⟨2, _⟩, ⟨2, _⟩ => (1693, 0)
  | _, _ => (0, 0)
private def ce55_C4 : Fin 3 → Fin 3 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (4, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (6, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (4, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (64, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (34, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (22, 0)
  | _, _ => (0, 0)
private def ce55_A : Fin 5 → Fin 3 → Fin 3 → NP
  | ⟨0, _⟩ => ce55_A0
  | ⟨1, _⟩ => ce55_A1
  | ⟨2, _⟩ => ce55_A2
  | ⟨3, _⟩ => ce55_A3
  | ⟨4, _⟩ => ce55_A4
private def ce55_CA : Fin 5 → Fin 3 → Fin 3 → NP
  | ⟨0, _⟩ => ce55_C0
  | ⟨1, _⟩ => ce55_C1
  | ⟨2, _⟩ => ce55_C2
  | ⟨3, _⟩ => ce55_C3
  | ⟨4, _⟩ => ce55_C4
private def ce55_Cdiff : Fin 3 → Fin 3 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (60, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 6)
  | ⟨1, _⟩, ⟨1, _⟩ => (64, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (60, 0)
  | _, _ => (0, 0)
private def ce55_v : Fin 3 → NP
  | ⟨0, _⟩ => (0, 851)
  | ⟨1, _⟩ => (0, 453)
  | ⟨2, _⟩ => (0, 265)
private theorem ce55_hCA : allFin 5 (fun r => checkPointDD 3 (ce55_CA r) (matConstPoly (ce55_A r)) 0) = true := rfl
private theorem ce55_hCdiff : checkPointDD 3 ce55_Cdiff (matConstPoly (diffMatNP (5 * 1004) ce55_A)) 0 = true := rfl
set_option maxRecDepth 4096 in
private theorem ce55_hstrict : npLt (ieQFormNP 5 5 3 ce55_A ce55_v) (npNeg (npMul (Nat.descFactorial 5 5 * 1004 ^ 5, 0) (dotNP 3 ce55_v ce55_v))) = true := rfl
theorem recht_re_deg5_n5_counterexample :
    ∃ (A : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ),
      (∀ i, (A i).PosSemidef) ∧
      ((5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - ∑ i, A i).PosSemidef ∧
      qForm (distinctWordSum 5 A) v < -(Nat.descFactorial 5 5 : ℝ) * qForm 1 v :=
  ce_lower_of_checks (by omega) (by omega) 1004 (by omega) ce55_A ce55_v ce55_CA ce55_Cdiff
    (allFin_iff.mp ce55_hCA) ce55_hCdiff ce55_hstrict

/-! ### Counterexample `ce76`: (7, 6) lower 6×6 -/
private def ce76_A0 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (301, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (398, 0)
  | ⟨0, _⟩, ⟨2, _⟩ => (0, 59)
  | ⟨0, _⟩, ⟨4, _⟩ => (0, 275)
  | ⟨0, _⟩, ⟨5, _⟩ => (24, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (398, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (1916, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (0, 25)
  | ⟨1, _⟩, ⟨3, _⟩ => (275, 0)
  | ⟨1, _⟩, ⟨5, _⟩ => (488, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 59)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 25)
  | ⟨2, _⟩, ⟨2, _⟩ => (251, 0)
  | ⟨2, _⟩, ⟨3, _⟩ => (0, 24)
  | ⟨2, _⟩, ⟨4, _⟩ => (0, 488)
  | ⟨3, _⟩, ⟨1, _⟩ => (275, 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (0, 24)
  | ⟨3, _⟩, ⟨3, _⟩ => (301, 0)
  | ⟨3, _⟩, ⟨4, _⟩ => (398, 0)
  | ⟨3, _⟩, ⟨5, _⟩ => (0, 59)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 275)
  | ⟨4, _⟩, ⟨2, _⟩ => (0, 488)
  | ⟨4, _⟩, ⟨3, _⟩ => (398, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (1916, 0)
  | ⟨4, _⟩, ⟨5, _⟩ => (0, 25)
  | ⟨5, _⟩, ⟨0, _⟩ => (24, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (488, 0)
  | ⟨5, _⟩, ⟨3, _⟩ => (0, 59)
  | ⟨5, _⟩, ⟨4, _⟩ => (0, 25)
  | ⟨5, _⟩, ⟨5, _⟩ => (251, 0)
  | _, _ => (0, 0)
private def ce76_C0 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (7, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 5)
  | ⟨1, _⟩, ⟨1, _⟩ => (3, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (2, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (8, 0)
  | ⟨3, _⟩, ⟨0, _⟩ => (2, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (0, 2)
  | ⟨3, _⟩, ⟨2, _⟩ => (1, 0)
  | ⟨3, _⟩, ⟨3, _⟩ => (8, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (44, 0)
  | ⟨4, _⟩, ⟨1, _⟩ => (0, 4)
  | ⟨4, _⟩, ⟨2, _⟩ => (63, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (0, 29)
  | ⟨4, _⟩, ⟨4, _⟩ => (29, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (29, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 29)
  | ⟨5, _⟩, ⟨3, _⟩ => (44, 0)
  | ⟨5, _⟩, ⟨4, _⟩ => (0, 4)
  | ⟨5, _⟩, ⟨5, _⟩ => (64, 0)
  | _, _ => (0, 0)
private def ce76_A1 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (1015, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (0, 911)
  | ⟨0, _⟩, ⟨2, _⟩ => (0, 296)
  | ⟨0, _⟩, ⟨4, _⟩ => (0, 63)
  | ⟨0, _⟩, ⟨5, _⟩ => (186, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 911)
  | ⟨1, _⟩, ⟨1, _⟩ => (1089, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (433, 0)
  | ⟨1, _⟩, ⟨3, _⟩ => (63, 0)
  | ⟨1, _⟩, ⟨5, _⟩ => (310, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 296)
  | ⟨2, _⟩, ⟨1, _⟩ => (433, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (1178, 0)
  | ⟨2, _⟩, ⟨3, _⟩ => (0, 186)
  | ⟨2, _⟩, ⟨4, _⟩ => (0, 310)
  | ⟨3, _⟩, ⟨1, _⟩ => (63, 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (0, 186)
  | ⟨3, _⟩, ⟨3, _⟩ => (1015, 0)
  | ⟨3, _⟩, ⟨4, _⟩ => (0, 911)
  | ⟨3, _⟩, ⟨5, _⟩ => (0, 296)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 63)
  | ⟨4, _⟩, ⟨2, _⟩ => (0, 310)
  | ⟨4, _⟩, ⟨3, _⟩ => (0, 911)
  | ⟨4, _⟩, ⟨4, _⟩ => (1089, 0)
  | ⟨4, _⟩, ⟨5, _⟩ => (433, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (186, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (310, 0)
  | ⟨5, _⟩, ⟨3, _⟩ => (0, 296)
  | ⟨5, _⟩, ⟨4, _⟩ => (433, 0)
  | ⟨5, _⟩, ⟨5, _⟩ => (1178, 0)
  | _, _ => (0, 0)
private def ce76_C1 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (5, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (8, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (9, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 1)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 3)
  | ⟨2, _⟩, ⟨2, _⟩ => (5, 0)
  | ⟨3, _⟩, ⟨0, _⟩ => (0, 1)
  | ⟨3, _⟩, ⟨1, _⟩ => (0, 2)
  | ⟨3, _⟩, ⟨2, _⟩ => (1, 0)
  | ⟨3, _⟩, ⟨3, _⟩ => (5, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 6)
  | ⟨4, _⟩, ⟨1, _⟩ => (0, 22)
  | ⟨4, _⟩, ⟨2, _⟩ => (33, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (64, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (63, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 63)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 62)
  | ⟨5, _⟩, ⟨3, _⟩ => (0, 7)
  | ⟨5, _⟩, ⟨4, _⟩ => (0, 22)
  | ⟨5, _⟩, ⟨5, _⟩ => (34, 0)
  | _, _ => (0, 0)
private def ce76_A2 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (993, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (751, 0)
  | ⟨0, _⟩, ⟨2, _⟩ => (336, 0)
  | ⟨0, _⟩, ⟨4, _⟩ => (90, 0)
  | ⟨0, _⟩, ⟨5, _⟩ => (95, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (751, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (813, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (685, 0)
  | ⟨1, _⟩, ⟨3, _⟩ => (0, 90)
  | ⟨1, _⟩, ⟨5, _⟩ => (79, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (336, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (685, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (893, 0)
  | ⟨2, _⟩, ⟨3, _⟩ => (0, 95)
  | ⟨2, _⟩, ⟨4, _⟩ => (0, 79)
  | ⟨3, _⟩, ⟨1, _⟩ => (0, 90)
  | ⟨3, _⟩, ⟨2, _⟩ => (0, 95)
  | ⟨3, _⟩, ⟨3, _⟩ => (993, 0)
  | ⟨3, _⟩, ⟨4, _⟩ => (751, 0)
  | ⟨3, _⟩, ⟨5, _⟩ => (336, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (90, 0)
  | ⟨4, _⟩, ⟨2, _⟩ => (0, 79)
  | ⟨4, _⟩, ⟨3, _⟩ => (751, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (813, 0)
  | ⟨4, _⟩, ⟨5, _⟩ => (685, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (95, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (79, 0)
  | ⟨5, _⟩, ⟨3, _⟩ => (336, 0)
  | ⟨5, _⟩, ⟨4, _⟩ => (685, 0)
  | ⟨5, _⟩, ⟨5, _⟩ => (893, 0)
  | _, _ => (0, 0)
private def ce76_C2 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (4, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 6)
  | ⟨1, _⟩, ⟨1, _⟩ => (8, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (26, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 46)
  | ⟨2, _⟩, ⟨2, _⟩ => (26, 0)
  | ⟨3, _⟩, ⟨0, _⟩ => (0, 14)
  | ⟨3, _⟩, ⟨1, _⟩ => (24, 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (0, 13)
  | ⟨3, _⟩, ⟨3, _⟩ => (4, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (20, 0)
  | ⟨4, _⟩, ⟨1, _⟩ => (0, 37)
  | ⟨4, _⟩, ⟨2, _⟩ => (21, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (0, 9)
  | ⟨4, _⟩, ⟨4, _⟩ => (10, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (7, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 6)
  | ⟨5, _⟩, ⟨3, _⟩ => (36, 0)
  | ⟨5, _⟩, ⟨4, _⟩ => (0, 64)
  | ⟨5, _⟩, ⟨5, _⟩ => (36, 0)
  | _, _ => (0, 0)
private def ce76_A3 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (1255, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (0, 53)
  | ⟨0, _⟩, ⟨2, _⟩ => (0, 88)
  | ⟨0, _⟩, ⟨4, _⟩ => (0, 719)
  | ⟨0, _⟩, ⟨5, _⟩ => (0, 202)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 53)
  | ⟨1, _⟩, ⟨1, _⟩ => (492, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (93, 0)
  | ⟨1, _⟩, ⟨3, _⟩ => (719, 0)
  | ⟨1, _⟩, ⟨5, _⟩ => (0, 404)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 88)
  | ⟨2, _⟩, ⟨1, _⟩ => (93, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (1804, 0)
  | ⟨2, _⟩, ⟨3, _⟩ => (202, 0)
  | ⟨2, _⟩, ⟨4, _⟩ => (404, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (719, 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (202, 0)
  | ⟨3, _⟩, ⟨3, _⟩ => (1255, 0)
  | ⟨3, _⟩, ⟨4, _⟩ => (0, 53)
  | ⟨3, _⟩, ⟨5, _⟩ => (0, 88)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 719)
  | ⟨4, _⟩, ⟨2, _⟩ => (404, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (0, 53)
  | ⟨4, _⟩, ⟨4, _⟩ => (492, 0)
  | ⟨4, _⟩, ⟨5, _⟩ => (93, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 202)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 404)
  | ⟨5, _⟩, ⟨3, _⟩ => (0, 88)
  | ⟨5, _⟩, ⟨4, _⟩ => (93, 0)
  | ⟨5, _⟩, ⟨5, _⟩ => (1804, 0)
  | _, _ => (0, 0)
private def ce76_C3 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (3, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (5, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (3, 0)
  | ⟨3, _⟩, ⟨0, _⟩ => (0, 1)
  | ⟨3, _⟩, ⟨1, _⟩ => (0, 12)
  | ⟨3, _⟩, ⟨3, _⟩ => (8, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (36, 0)
  | ⟨4, _⟩, ⟨1, _⟩ => (0, 4)
  | ⟨4, _⟩, ⟨2, _⟩ => (0, 13)
  | ⟨4, _⟩, ⟨3, _⟩ => (7, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (64, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (7, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (63, 0)
  | ⟨5, _⟩, ⟨3, _⟩ => (0, 35)
  | ⟨5, _⟩, ⟨4, _⟩ => (5, 0)
  | ⟨5, _⟩, ⟨5, _⟩ => (13, 0)
  | _, _ => (0, 0)
private def ce76_A4 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (1042, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (0, 135)
  | ⟨0, _⟩, ⟨2, _⟩ => (385, 0)
  | ⟨0, _⟩, ⟨4, _⟩ => (895, 0)
  | ⟨0, _⟩, ⟨5, _⟩ => (160, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 135)
  | ⟨1, _⟩, ⟨1, _⟩ => (855, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (106, 0)
  | ⟨1, _⟩, ⟨3, _⟩ => (0, 895)
  | ⟨1, _⟩, ⟨5, _⟩ => (0, 543)
  | ⟨2, _⟩, ⟨0, _⟩ => (385, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (106, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (726, 0)
  | ⟨2, _⟩, ⟨3, _⟩ => (0, 160)
  | ⟨2, _⟩, ⟨4, _⟩ => (543, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (0, 895)
  | ⟨3, _⟩, ⟨2, _⟩ => (0, 160)
  | ⟨3, _⟩, ⟨3, _⟩ => (1042, 0)
  | ⟨3, _⟩, ⟨4, _⟩ => (0, 135)
  | ⟨3, _⟩, ⟨5, _⟩ => (385, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (895, 0)
  | ⟨4, _⟩, ⟨2, _⟩ => (543, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (0, 135)
  | ⟨4, _⟩, ⟨4, _⟩ => (855, 0)
  | ⟨4, _⟩, ⟨5, _⟩ => (106, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (160, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 543)
  | ⟨5, _⟩, ⟨3, _⟩ => (385, 0)
  | ⟨5, _⟩, ⟨4, _⟩ => (106, 0)
  | ⟨5, _⟩, ⟨5, _⟩ => (726, 0)
  | _, _ => (0, 0)
private def ce76_C4 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (3, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (4, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 2)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩, ⟨2, _⟩ => (4, 0)
  | ⟨3, _⟩, ⟨0, _⟩ => (2, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (12, 0)
  | ⟨3, _⟩, ⟨3, _⟩ => (11, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 46)
  | ⟨4, _⟩, ⟨1, _⟩ => (6, 0)
  | ⟨4, _⟩, ⟨2, _⟩ => (0, 22)
  | ⟨4, _⟩, ⟨3, _⟩ => (10, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (64, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (10, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (63, 0)
  | ⟨5, _⟩, ⟨3, _⟩ => (45, 0)
  | ⟨5, _⟩, ⟨4, _⟩ => (0, 6)
  | ⟨5, _⟩, ⟨5, _⟩ => (23, 0)
  | _, _ => (0, 0)
private def ce76_A5 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (575, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (0, 85)
  | ⟨0, _⟩, ⟨2, _⟩ => (0, 41)
  | ⟨0, _⟩, ⟨4, _⟩ => (0, 45)
  | ⟨0, _⟩, ⟨5, _⟩ => (0, 202)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 85)
  | ⟨1, _⟩, ⟨1, _⟩ => (1445, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (0, 806)
  | ⟨1, _⟩, ⟨3, _⟩ => (45, 0)
  | ⟨1, _⟩, ⟨5, _⟩ => (0, 504)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 41)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 806)
  | ⟨2, _⟩, ⟨2, _⟩ => (755, 0)
  | ⟨2, _⟩, ⟨3, _⟩ => (202, 0)
  | ⟨2, _⟩, ⟨4, _⟩ => (504, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (45, 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (202, 0)
  | ⟨3, _⟩, ⟨3, _⟩ => (575, 0)
  | ⟨3, _⟩, ⟨4, _⟩ => (0, 85)
  | ⟨3, _⟩, ⟨5, _⟩ => (0, 41)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 45)
  | ⟨4, _⟩, ⟨2, _⟩ => (504, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (0, 85)
  | ⟨4, _⟩, ⟨4, _⟩ => (1445, 0)
  | ⟨4, _⟩, ⟨5, _⟩ => (0, 806)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 202)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 504)
  | ⟨5, _⟩, ⟨3, _⟩ => (0, 41)
  | ⟨5, _⟩, ⟨4, _⟩ => (0, 806)
  | ⟨5, _⟩, ⟨5, _⟩ => (755, 0)
  | _, _ => (0, 0)
private def ce76_C5 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (6, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (4, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (1, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (4, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (8, 0)
  | ⟨3, _⟩, ⟨0, _⟩ => (0, 1)
  | ⟨3, _⟩, ⟨1, _⟩ => (0, 3)
  | ⟨3, _⟩, ⟨2, _⟩ => (0, 5)
  | ⟨3, _⟩, ⟨3, _⟩ => (7, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 8)
  | ⟨4, _⟩, ⟨1, _⟩ => (0, 37)
  | ⟨4, _⟩, ⟨2, _⟩ => (0, 63)
  | ⟨4, _⟩, ⟨3, _⟩ => (29, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (24, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (29, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (24, 0)
  | ⟨5, _⟩, ⟨3, _⟩ => (8, 0)
  | ⟨5, _⟩, ⟨4, _⟩ => (37, 0)
  | ⟨5, _⟩, ⟨5, _⟩ => (64, 0)
  | _, _ => (0, 0)
private def ce76_A6 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (1833, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (36, 0)
  | ⟨0, _⟩, ⟨2, _⟩ => (0, 237)
  | ⟨0, _⟩, ⟨4, _⟩ => (117, 0)
  | ⟨0, _⟩, ⟨5, _⟩ => (0, 62)
  | ⟨1, _⟩, ⟨0, _⟩ => (36, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (405, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (0, 486)
  | ⟨1, _⟩, ⟨3, _⟩ => (0, 117)
  | ⟨1, _⟩, ⟨5, _⟩ => (573, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 237)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 486)
  | ⟨2, _⟩, ⟨2, _⟩ => (1407, 0)
  | ⟨2, _⟩, ⟨3, _⟩ => (62, 0)
  | ⟨2, _⟩, ⟨4, _⟩ => (0, 573)
  | ⟨3, _⟩, ⟨1, _⟩ => (0, 117)
  | ⟨3, _⟩, ⟨2, _⟩ => (62, 0)
  | ⟨3, _⟩, ⟨3, _⟩ => (1833, 0)
  | ⟨3, _⟩, ⟨4, _⟩ => (36, 0)
  | ⟨3, _⟩, ⟨5, _⟩ => (0, 237)
  | ⟨4, _⟩, ⟨0, _⟩ => (117, 0)
  | ⟨4, _⟩, ⟨2, _⟩ => (0, 573)
  | ⟨4, _⟩, ⟨3, _⟩ => (36, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (405, 0)
  | ⟨4, _⟩, ⟨5, _⟩ => (0, 486)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 62)
  | ⟨5, _⟩, ⟨1, _⟩ => (573, 0)
  | ⟨5, _⟩, ⟨3, _⟩ => (0, 237)
  | ⟨5, _⟩, ⟨4, _⟩ => (0, 486)
  | ⟨5, _⟩, ⟨5, _⟩ => (1407, 0)
  | _, _ => (0, 0)
private def ce76_C6 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (4, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (8, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (1, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (7, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (6, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (2, 0)
  | ⟨3, _⟩, ⟨3, _⟩ => (4, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (1, 0)
  | ⟨4, _⟩, ⟨1, _⟩ => (54, 0)
  | ⟨4, _⟩, ⟨2, _⟩ => (45, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (1, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (64, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 1)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 64)
  | ⟨5, _⟩, ⟨3, _⟩ => (1, 0)
  | ⟨5, _⟩, ⟨4, _⟩ => (54, 0)
  | ⟨5, _⟩, ⟨5, _⟩ => (45, 0)
  | _, _ => (0, 0)
private def ce76_A : Fin 7 → Fin 6 → Fin 6 → NP
  | ⟨0, _⟩ => ce76_A0
  | ⟨1, _⟩ => ce76_A1
  | ⟨2, _⟩ => ce76_A2
  | ⟨3, _⟩ => ce76_A3
  | ⟨4, _⟩ => ce76_A4
  | ⟨5, _⟩ => ce76_A5
  | ⟨6, _⟩ => ce76_A6
private def ce76_CA : Fin 7 → Fin 6 → Fin 6 → NP
  | ⟨0, _⟩ => ce76_C0
  | ⟨1, _⟩ => ce76_C1
  | ⟨2, _⟩ => ce76_C2
  | ⟨3, _⟩ => ce76_C3
  | ⟨4, _⟩ => ce76_C4
  | ⟨5, _⟩ => ce76_C5
  | ⟨6, _⟩ => ce76_C6
private def ce76_Cdiff : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (61, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (5, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (64, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (61, 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (4, 0)
  | ⟨3, _⟩, ⟨3, _⟩ => (61, 0)
  | ⟨4, _⟩, ⟨2, _⟩ => (5, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (5, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (64, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 5)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 5)
  | ⟨5, _⟩, ⟨5, _⟩ => (62, 0)
  | _, _ => (0, 0)
private def ce76_v : Fin 6 → NP
  | ⟨0, _⟩ => (236, 0)
  | ⟨1, _⟩ => (745, 0)
  | ⟨2, _⟩ => (217, 0)
  | ⟨3, _⟩ => (0, 103)
  | ⟨4, _⟩ => (575, 0)
  | ⟨5, _⟩ => (0, 34)
set_option maxRecDepth 4096 in
private theorem ce76_hCA : allFin 7 (fun r => checkPointDD 6 (ce76_CA r) (matConstPoly (ce76_A r)) 0) = true := rfl
set_option maxRecDepth 4096 in
private theorem ce76_hCdiff : checkPointDD 6 ce76_Cdiff (matConstPoly (diffMatNP (7 * 1004) ce76_A)) 0 = true := rfl
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
private theorem ce76_hstrict : npLt (ieQFormNP 7 6 6 ce76_A ce76_v) (npNeg (npMul (Nat.descFactorial 7 6 * 1004 ^ 6, 0) (dotNP 6 ce76_v ce76_v))) = true := rfl
theorem recht_re_deg6_n7_counterexample :
    ∃ (A : Fin 7 → Matrix (Fin 6) (Fin 6) ℝ) (v : Fin 6 → ℝ),
      (∀ i, (A i).PosSemidef) ∧
      ((7 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - ∑ i, A i).PosSemidef ∧
      qForm (distinctWordSum 6 A) v < -(Nat.descFactorial 7 6 : ℝ) * qForm 1 v :=
  ce_lower_of_checks (by omega) (by omega) 1004 (by omega) ce76_A ce76_v ce76_CA ce76_Cdiff
    (allFin_iff.mp ce76_hCA) ce76_hCdiff ce76_hstrict

/-! ### Counterexample `ce66u`: (6, 6) upper 6×6 -/
private def ce66u_A0 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (20957, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (1614, 0)
  | ⟨0, _⟩, ⟨2, _⟩ => (4698, 0)
  | ⟨0, _⟩, ⟨4, _⟩ => (0, 10436)
  | ⟨0, _⟩, ⟨5, _⟩ => (9926, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (1614, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (5324, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (0, 4582)
  | ⟨1, _⟩, ⟨3, _⟩ => (10436, 0)
  | ⟨1, _⟩, ⟨5, _⟩ => (3104, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (4698, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 4582)
  | ⟨2, _⟩, ⟨2, _⟩ => (5757, 0)
  | ⟨2, _⟩, ⟨3, _⟩ => (0, 9926)
  | ⟨2, _⟩, ⟨4, _⟩ => (0, 3104)
  | ⟨3, _⟩, ⟨1, _⟩ => (10436, 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (0, 9926)
  | ⟨3, _⟩, ⟨3, _⟩ => (20957, 0)
  | ⟨3, _⟩, ⟨4, _⟩ => (1614, 0)
  | ⟨3, _⟩, ⟨5, _⟩ => (4698, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 10436)
  | ⟨4, _⟩, ⟨2, _⟩ => (0, 3104)
  | ⟨4, _⟩, ⟨3, _⟩ => (1614, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (5324, 0)
  | ⟨4, _⟩, ⟨5, _⟩ => (0, 4582)
  | ⟨5, _⟩, ⟨0, _⟩ => (9926, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (3104, 0)
  | ⟨5, _⟩, ⟨3, _⟩ => (4698, 0)
  | ⟨5, _⟩, ⟨4, _⟩ => (0, 4582)
  | ⟨5, _⟩, ⟨5, _⟩ => (5757, 0)
  | _, _ => (0, 0)
private def ce66u_C0 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (3, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (5, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 62)
  | ⟨2, _⟩, ⟨1, _⟩ => (199, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (209, 0)
  | ⟨3, _⟩, ⟨0, _⟩ => (0, 23)
  | ⟨3, _⟩, ⟨1, _⟩ => (0, 135)
  | ⟨3, _⟩, ⟨2, _⟩ => (148, 0)
  | ⟨3, _⟩, ⟨3, _⟩ => (137, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (110, 0)
  | ⟨4, _⟩, ⟨1, _⟩ => (3, 0)
  | ⟨4, _⟩, ⟨2, _⟩ => (8, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (0, 15)
  | ⟨4, _⟩, ⟨4, _⟩ => (225, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 79)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 7)
  | ⟨5, _⟩, ⟨3, _⟩ => (0, 60)
  | ⟨5, _⟩, ⟨4, _⟩ => (85, 0)
  | ⟨5, _⟩, ⟨5, _⟩ => (256, 0)
  | _, _ => (0, 0)
private def ce66u_A1 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (13140, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (0, 6867)
  | ⟨0, _⟩, ⟨2, _⟩ => (0, 10970)
  | ⟨0, _⟩, ⟨4, _⟩ => (2062, 0)
  | ⟨0, _⟩, ⟨5, _⟩ => (5581, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 6867)
  | ⟨1, _⟩, ⟨1, _⟩ => (3915, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (6610, 0)
  | ⟨1, _⟩, ⟨3, _⟩ => (0, 2062)
  | ⟨1, _⟩, ⟨5, _⟩ => (0, 1195)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 10970)
  | ⟨2, _⟩, ⟨1, _⟩ => (6610, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (11533, 0)
  | ⟨2, _⟩, ⟨3, _⟩ => (0, 5581)
  | ⟨2, _⟩, ⟨4, _⟩ => (1195, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (0, 2062)
  | ⟨3, _⟩, ⟨2, _⟩ => (0, 5581)
  | ⟨3, _⟩, ⟨3, _⟩ => (13140, 0)
  | ⟨3, _⟩, ⟨4, _⟩ => (0, 6867)
  | ⟨3, _⟩, ⟨5, _⟩ => (0, 10970)
  | ⟨4, _⟩, ⟨0, _⟩ => (2062, 0)
  | ⟨4, _⟩, ⟨2, _⟩ => (1195, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (0, 6867)
  | ⟨4, _⟩, ⟨4, _⟩ => (3915, 0)
  | ⟨4, _⟩, ⟨5, _⟩ => (6610, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (5581, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 1195)
  | ⟨5, _⟩, ⟨3, _⟩ => (0, 10970)
  | ⟨5, _⟩, ⟨4, _⟩ => (6610, 0)
  | ⟨5, _⟩, ⟨5, _⟩ => (11533, 0)
  | _, _ => (0, 0)
private def ce66u_C1 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (2, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (6, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (11, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 27)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 128)
  | ⟨2, _⟩, ⟨2, _⟩ => (48, 0)
  | ⟨3, _⟩, ⟨0, _⟩ => (83, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (12, 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (92, 0)
  | ⟨3, _⟩, ⟨3, _⟩ => (41, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 15)
  | ⟨4, _⟩, ⟨1, _⟩ => (0, 3)
  | ⟨4, _⟩, ⟨2, _⟩ => (6, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (65, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (120, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 40)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 7)
  | ⟨5, _⟩, ⟨3, _⟩ => (61, 0)
  | ⟨5, _⟩, ⟨4, _⟩ => (0, 48)
  | ⟨5, _⟩, ⟨5, _⟩ => (104, 0)
  | _, _ => (0, 0)
private def ce66u_A2 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (3180, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (0, 5471)
  | ⟨0, _⟩, ⟨2, _⟩ => (5511, 0)
  | ⟨0, _⟩, ⟨4, _⟩ => (2761, 0)
  | ⟨0, _⟩, ⟨5, _⟩ => (0, 3600)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 5471)
  | ⟨1, _⟩, ⟨1, _⟩ => (11817, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (0, 12613)
  | ⟨1, _⟩, ⟨3, _⟩ => (0, 2761)
  | ⟨1, _⟩, ⟨5, _⟩ => (1410, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (5511, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 12613)
  | ⟨2, _⟩, ⟨2, _⟩ => (13634, 0)
  | ⟨2, _⟩, ⟨3, _⟩ => (3600, 0)
  | ⟨2, _⟩, ⟨4, _⟩ => (0, 1410)
  | ⟨3, _⟩, ⟨1, _⟩ => (0, 2761)
  | ⟨3, _⟩, ⟨2, _⟩ => (3600, 0)
  | ⟨3, _⟩, ⟨3, _⟩ => (3180, 0)
  | ⟨3, _⟩, ⟨4, _⟩ => (0, 5471)
  | ⟨3, _⟩, ⟨5, _⟩ => (5511, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (2761, 0)
  | ⟨4, _⟩, ⟨2, _⟩ => (0, 1410)
  | ⟨4, _⟩, ⟨3, _⟩ => (0, 5471)
  | ⟨4, _⟩, ⟨4, _⟩ => (11817, 0)
  | ⟨4, _⟩, ⟨5, _⟩ => (0, 12613)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 3600)
  | ⟨5, _⟩, ⟨1, _⟩ => (1410, 0)
  | ⟨5, _⟩, ⟨3, _⟩ => (5511, 0)
  | ⟨5, _⟩, ⟨4, _⟩ => (0, 12613)
  | ⟨5, _⟩, ⟨5, _⟩ => (13634, 0)
  | _, _ => (0, 0)
private def ce66u_C2 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (4, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (7, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (4, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (49, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (126, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (97, 0)
  | ⟨3, _⟩, ⟨0, _⟩ => (128, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (1, 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (0, 73)
  | ⟨3, _⟩, ⟨3, _⟩ => (84, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 80)
  | ⟨4, _⟩, ⟨1, _⟩ => (29, 0)
  | ⟨4, _⟩, ⟨2, _⟩ => (35, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (123, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (80, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (14, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 22)
  | ⟨5, _⟩, ⟨3, _⟩ => (0, 59)
  | ⟨5, _⟩, ⟨4, _⟩ => (104, 0)
  | ⟨5, _⟩, ⟨5, _⟩ => (126, 0)
  | _, _ => (0, 0)
private def ce66u_A3 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (5448, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (7863, 0)
  | ⟨0, _⟩, ⟨2, _⟩ => (0, 2975)
  | ⟨0, _⟩, ⟨4, _⟩ => (6661, 0)
  | ⟨0, _⟩, ⟨5, _⟩ => (3915, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (7863, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (19503, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (493, 0)
  | ⟨1, _⟩, ⟨3, _⟩ => (0, 6661)
  | ⟨1, _⟩, ⟨5, _⟩ => (9290, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 2975)
  | ⟨2, _⟩, ⟨1, _⟩ => (493, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (4440, 0)
  | ⟨2, _⟩, ⟨3, _⟩ => (0, 3915)
  | ⟨2, _⟩, ⟨4, _⟩ => (0, 9290)
  | ⟨3, _⟩, ⟨1, _⟩ => (0, 6661)
  | ⟨3, _⟩, ⟨2, _⟩ => (0, 3915)
  | ⟨3, _⟩, ⟨3, _⟩ => (5448, 0)
  | ⟨3, _⟩, ⟨4, _⟩ => (7863, 0)
  | ⟨3, _⟩, ⟨5, _⟩ => (0, 2975)
  | ⟨4, _⟩, ⟨0, _⟩ => (6661, 0)
  | ⟨4, _⟩, ⟨2, _⟩ => (0, 9290)
  | ⟨4, _⟩, ⟨3, _⟩ => (7863, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (19503, 0)
  | ⟨4, _⟩, ⟨5, _⟩ => (493, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (3915, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (9290, 0)
  | ⟨5, _⟩, ⟨3, _⟩ => (0, 2975)
  | ⟨5, _⟩, ⟨4, _⟩ => (493, 0)
  | ⟨5, _⟩, ⟨5, _⟩ => (4440, 0)
  | _, _ => (0, 0)
private def ce66u_C3 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (2, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 3)
  | ⟨1, _⟩, ⟨1, _⟩ => (2, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (96, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 41)
  | ⟨2, _⟩, ⟨2, _⟩ => (69, 0)
  | ⟨3, _⟩, ⟨0, _⟩ => (6, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (30, 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (90, 0)
  | ⟨3, _⟩, ⟨3, _⟩ => (101, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 36)
  | ⟨4, _⟩, ⟨1, _⟩ => (0, 1)
  | ⟨4, _⟩, ⟨2, _⟩ => (60, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (0, 40)
  | ⟨4, _⟩, ⟨4, _⟩ => (57, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 52)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 27)
  | ⟨5, _⟩, ⟨3, _⟩ => (39, 0)
  | ⟨5, _⟩, ⟨4, _⟩ => (0, 1)
  | ⟨5, _⟩, ⟨5, _⟩ => (128, 0)
  | _, _ => (0, 0)
private def ce66u_A4 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (16232, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (438, 0)
  | ⟨0, _⟩, ⟨2, _⟩ => (501, 0)
  | ⟨0, _⟩, ⟨4, _⟩ => (0, 4676)
  | ⟨0, _⟩, ⟨5, _⟩ => (0, 15304)
  | ⟨1, _⟩, ⟨0, _⟩ => (438, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (1361, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (4423, 0)
  | ⟨1, _⟩, ⟨3, _⟩ => (4676, 0)
  | ⟨1, _⟩, ⟨5, _⟩ => (0, 268)
  | ⟨2, _⟩, ⟨0, _⟩ => (501, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (4423, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (14448, 0)
  | ⟨2, _⟩, ⟨3, _⟩ => (15304, 0)
  | ⟨2, _⟩, ⟨4, _⟩ => (268, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (4676, 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (15304, 0)
  | ⟨3, _⟩, ⟨3, _⟩ => (16232, 0)
  | ⟨3, _⟩, ⟨4, _⟩ => (438, 0)
  | ⟨3, _⟩, ⟨5, _⟩ => (501, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 4676)
  | ⟨4, _⟩, ⟨2, _⟩ => (268, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (438, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (1361, 0)
  | ⟨4, _⟩, ⟨5, _⟩ => (4423, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 15304)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 268)
  | ⟨5, _⟩, ⟨3, _⟩ => (501, 0)
  | ⟨5, _⟩, ⟨4, _⟩ => (4423, 0)
  | ⟨5, _⟩, ⟨5, _⟩ => (14448, 0)
  | _, _ => (0, 0)
private def ce66u_C4 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (3, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (10, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (4, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 256)
  | ⟨2, _⟩, ⟨2, _⟩ => (78, 0)
  | ⟨3, _⟩, ⟨0, _⟩ => (6, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (0, 25)
  | ⟨3, _⟩, ⟨2, _⟩ => (0, 187)
  | ⟨3, _⟩, ⟨3, _⟩ => (183, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (72, 0)
  | ⟨4, _⟩, ⟨1, _⟩ => (0, 19)
  | ⟨4, _⟩, ⟨2, _⟩ => (51, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (0, 49)
  | ⟨4, _⟩, ⟨4, _⟩ => (253, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (176, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 61)
  | ⟨5, _⟩, ⟨3, _⟩ => (13, 0)
  | ⟨5, _⟩, ⟨4, _⟩ => (0, 79)
  | ⟨5, _⟩, ⟨5, _⟩ => (209, 0)
  | _, _ => (0, 0)
private def ce66u_A5 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (1055, 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (2424, 0)
  | ⟨0, _⟩, ⟨2, _⟩ => (3235, 0)
  | ⟨0, _⟩, ⟨4, _⟩ => (3628, 0)
  | ⟨0, _⟩, ⟨5, _⟩ => (0, 517)
  | ⟨1, _⟩, ⟨0, _⟩ => (2424, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (18090, 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (5667, 0)
  | ⟨1, _⟩, ⟨3, _⟩ => (0, 3628)
  | ⟨1, _⟩, ⟨5, _⟩ => (0, 12342)
  | ⟨2, _⟩, ⟨0, _⟩ => (3235, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (5667, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (10199, 0)
  | ⟨2, _⟩, ⟨3, _⟩ => (517, 0)
  | ⟨2, _⟩, ⟨4, _⟩ => (12342, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (0, 3628)
  | ⟨3, _⟩, ⟨2, _⟩ => (517, 0)
  | ⟨3, _⟩, ⟨3, _⟩ => (1055, 0)
  | ⟨3, _⟩, ⟨4, _⟩ => (2424, 0)
  | ⟨3, _⟩, ⟨5, _⟩ => (3235, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (3628, 0)
  | ⟨4, _⟩, ⟨2, _⟩ => (12342, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (2424, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (18090, 0)
  | ⟨4, _⟩, ⟨5, _⟩ => (5667, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 517)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 12342)
  | ⟨5, _⟩, ⟨3, _⟩ => (3235, 0)
  | ⟨5, _⟩, ⟨4, _⟩ => (5667, 0)
  | ⟨5, _⟩, ⟨5, _⟩ => (10199, 0)
  | _, _ => (0, 0)
private def ce66u_C5 : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (6, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 4)
  | ⟨1, _⟩, ⟨1, _⟩ => (2, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 128)
  | ⟨2, _⟩, ⟨1, _⟩ => (5, 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (38, 0)
  | ⟨3, _⟩, ⟨0, _⟩ => (0, 9)
  | ⟨3, _⟩, ⟨1, _⟩ => (33, 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (0, 22)
  | ⟨3, _⟩, ⟨3, _⟩ => (124, 0)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 23)
  | ⟨4, _⟩, ⟨1, _⟩ => (29, 0)
  | ⟨4, _⟩, ⟨2, _⟩ => (0, 107)
  | ⟨4, _⟩, ⟨3, _⟩ => (0, 38)
  | ⟨4, _⟩, ⟨4, _⟩ => (83, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 11)
  | ⟨5, _⟩, ⟨1, _⟩ => (77, 0)
  | ⟨5, _⟩, ⟨3, _⟩ => (0, 19)
  | ⟨5, _⟩, ⟨4, _⟩ => (0, 31)
  | ⟨5, _⟩, ⟨5, _⟩ => (116, 0)
  | _, _ => (0, 0)
private def ce66u_A : Fin 6 → Fin 6 → Fin 6 → NP
  | ⟨0, _⟩ => ce66u_A0
  | ⟨1, _⟩ => ce66u_A1
  | ⟨2, _⟩ => ce66u_A2
  | ⟨3, _⟩ => ce66u_A3
  | ⟨4, _⟩ => ce66u_A4
  | ⟨5, _⟩ => ce66u_A5
private def ce66u_CA : Fin 6 → Fin 6 → Fin 6 → NP
  | ⟨0, _⟩ => ce66u_C0
  | ⟨1, _⟩ => ce66u_C1
  | ⟨2, _⟩ => ce66u_C2
  | ⟨3, _⟩ => ce66u_C3
  | ⟨4, _⟩ => ce66u_C4
  | ⟨5, _⟩ => ce66u_C5
private def ce66u_Cdiff : Fin 6 → Fin 6 → NP
  | ⟨0, _⟩, ⟨0, _⟩ => (64, 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (5, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (59, 0)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 1)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 9)
  | ⟨2, _⟩, ⟨2, _⟩ => (62, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (1, 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (0, 5)
  | ⟨3, _⟩, ⟨3, _⟩ => (64, 0)
  | ⟨4, _⟩, ⟨1, _⟩ => (0, 1)
  | ⟨4, _⟩, ⟨2, _⟩ => (4, 0)
  | ⟨4, _⟩, ⟨3, _⟩ => (5, 0)
  | ⟨4, _⟩, ⟨4, _⟩ => (59, 0)
  | ⟨5, _⟩, ⟨0, _⟩ => (5, 0)
  | ⟨5, _⟩, ⟨1, _⟩ => (0, 4)
  | ⟨5, _⟩, ⟨3, _⟩ => (0, 1)
  | ⟨5, _⟩, ⟨4, _⟩ => (0, 9)
  | ⟨5, _⟩, ⟨5, _⟩ => (62, 0)
  | _, _ => (0, 0)
private def ce66u_v : Fin 6 → NP
  | ⟨0, _⟩ => (867, 0)
  | ⟨1, _⟩ => (133, 0)
  | ⟨2, _⟩ => (241, 0)
  | ⟨3, _⟩ => (0, 0)
  | ⟨4, _⟩ => (0, 374)
  | ⟨5, _⟩ => (0, 178)
set_option maxRecDepth 4096 in
private theorem ce66u_hCA : allFin 6 (fun r => checkPointDD 6 (ce66u_CA r) (matConstPoly (ce66u_A r)) 0) = true := rfl
set_option maxRecDepth 4096 in
private theorem ce66u_hCdiff : checkPointDD 6 ce66u_Cdiff (matConstPoly (diffMatNP (6 * 10004) ce66u_A)) 0 = true := rfl
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
private theorem ce66u_hstrict : npLt (npMul (Nat.descFactorial 6 6 * 10004 ^ 6, 0) (dotNP 6 ce66u_v ce66u_v)) (ieQFormNP 6 6 6 ce66u_A ce66u_v) = true := rfl
theorem recht_re_deg6_n6_upper_counterexample :
    ∃ (A : Fin 6 → Matrix (Fin 6) (Fin 6) ℝ) (v : Fin 6 → ℝ),
      (∀ i, (A i).PosSemidef) ∧
      ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - ∑ i, A i).PosSemidef ∧
      (Nat.descFactorial 6 6 : ℝ) * qForm 1 v < qForm (distinctWordSum 6 A) v :=
  ce_upper_of_checks (by omega) (by omega) 10004 (by omega) ce66u_A ce66u_v ce66u_CA ce66u_Cdiff
    (allFin_iff.mp ce66u_hCA) ce66u_hCdiff ce66u_hstrict

end RechtReAMGM
