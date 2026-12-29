module

public import RechtReAMGM.Part1_WordAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
open Matrix BigOperators Finset
open scoped ComplexOrder

namespace RechtReAMGM

/-! ## 1. Open-Index Monomial Algebra (`evalOpenMon`) -/

/-- Matrix monomial with `p` open indices `o : Fin p → Fin n` and `e` summed extra free indices. -/
noncomputable def evalOpenMon {d n : ℕ} {𝕜 : Type*} [Ring 𝕜] (p e : ℕ)
    (w : List (Fin p ⊕ Fin e)) (X : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (o : Fin p → Fin n) : Matrix (Fin d) (Fin d) 𝕜 :=
  ∑ g : Fin e → Fin n, (w.map (Sum.elim (fun i => X (o i)) (fun j => X (g j)))).prod

lemma evalOpenMon_conjTranspose {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (p e : ℕ) (w : List (Fin p ⊕ Fin e)) (o : Fin p → Fin n) :
    (evalOpenMon p e w X o)ᴴ = evalOpenMon p e w.reverse X o := by
  unfold evalOpenMon
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [list_prod_conjTranspose, ← List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  cases x with
  | inl i => exact (hX (o i)).eq
  | inr j => exact (hX (g j)).eq

lemma evalOpenMon_mul {d n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (p e1 e2 : ℕ) (w1 : List (Fin p ⊕ Fin e1)) (w2 : List (Fin p ⊕ Fin e2))
    (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) (o : Fin p → Fin n) :
    evalOpenMon p e1 w1 X o * evalOpenMon p e2 w2 X o =
      evalOpenMon p (e1 + e2)
        (w1.map (Sum.map id (Fin.castAdd e2)) ++ w2.map (Sum.map id (Fin.natAdd e1))) X o := by
  unfold evalOpenMon
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let e : (Fin e1 → Fin n) × (Fin e2 → Fin n) ≃ (Fin (e1 + e2) → Fin n) :=
    { toFun := fun ⟨g1, g2⟩ => Fin.append g1 g2
      invFun := fun g => (fun i => g (Fin.castAdd e2 i), fun j => g (Fin.natAdd e1 j))
      left_inv := fun ⟨g1, g2⟩ => by
        ext i <;> simp [Fin.append]
      right_inv := fun g => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append] }
  rw [← Fintype.sum_prod_type (f := fun pq : (Fin e1 → Fin n) × (Fin e2 → Fin n) =>
    (w1.map (Sum.elim (fun i => X (o i)) (fun j => X (pq.1 j)))).prod *
    (w2.map (Sum.elim (fun i => X (o i)) (fun j => X (pq.2 j)))).prod)]
  refine Fintype.sum_equiv e _ _ fun ⟨g1, g2⟩ => ?_
  rw [List.map_append, List.prod_append, List.map_map, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left fun x _ => ?_
    cases x <;> simp [e, Fin.append]
  · congr 1
    refine List.map_congr_left fun x _ => ?_
    cases x <;> simp [e, Fin.append]

lemma evalOpenMon_subst {d n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (p p' e : ℕ) (subst : Fin p → Fin p') (w : List (Fin p ⊕ Fin e))
    (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) (o : Fin p' → Fin n) :
    evalOpenMon p e w X (o ∘ subst) = evalOpenMon p' e (w.map (Sum.map subst id)) X o := by
  unfold evalOpenMon
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  cases x <;> rfl

lemma sum_evalOpenMon {d n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (p e : ℕ) (w : List (Fin p ⊕ Fin e)) (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) :
    (∑ o : Fin p → Fin n, evalOpenMon p e w X o) =
      freeSum (w.map (Sum.elim (Fin.castAdd e) (Fin.natAdd p))) X := by
  unfold evalOpenMon freeSum
  let eqv : (Fin p → Fin n) × (Fin e → Fin n) ≃ (Fin (p + e) → Fin n) :=
    { toFun := fun ⟨o, g⟩ => Fin.append o g
      invFun := fun f => (fun i => f (Fin.castAdd e i), fun j => f (Fin.natAdd p j))
      left_inv := fun ⟨o, g⟩ => by ext i <;> simp [Fin.append]
      right_inv := fun f => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append] }
  rw [← Fintype.sum_prod_type (f := fun og : (Fin p → Fin n) × (Fin e → Fin n) =>
    (w.map (Sum.elim (fun i => X (og.1 i)) (fun j => X (og.2 j)))).prod)]
  refine Fintype.sum_equiv eqv _ _ fun ⟨o, g⟩ => ?_
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  cases x <;> simp [eqv, Fin.append]

/-- Combined word for `∑ o, (M1(o ∘ subst))ᴴ * M2(o ∘ subst) * M3(o ∘ subst)`. -/
def openMonProd3Word (p p' : ℕ) (subst : Fin p → Fin p')
    (e1 : ℕ) (w1 : List (Fin p ⊕ Fin e1))
    (e2 : ℕ) (w2 : List (Fin p ⊕ Fin e2))
    (e3 : ℕ) (w3 : List (Fin p ⊕ Fin e3)) : List (Fin (p' + (e1 + e2 + e3))) :=
  let w1' := w1.reverse.map (Sum.map subst id)
  let w2' := w2.map (Sum.map subst id)
  let w3' := w3.map (Sum.map subst id)
  let w12 := w1'.map (Sum.map id (Fin.castAdd e2)) ++ w2'.map (Sum.map id (Fin.natAdd e1))
  let w123 := w12.map (Sum.map id (Fin.castAdd e3)) ++ w3'.map (Sum.map id (Fin.natAdd (e1 + e2)))
  w123.map (Sum.elim (Fin.castAdd (e1 + e2 + e3)) (Fin.natAdd p'))

lemma sum_qForm_openMon3 {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (p p' : ℕ) (subst : Fin p → Fin p')
    (e1 : ℕ) (w1 : List (Fin p ⊕ Fin e1))
    (e2 : ℕ) (w2 : List (Fin p ⊕ Fin e2))
    (e3 : ℕ) (w3 : List (Fin p ⊕ Fin e3))
    (v : Fin d → 𝕜) :
    (∑ o : Fin p' → Fin n,
      qForm ((evalOpenMon p e1 w1 X (o ∘ subst))ᴴ *
             evalOpenMon p e2 w2 X (o ∘ subst) *
             evalOpenMon p e3 w3 X (o ∘ subst)) v) =
    qF (openMonProd3Word p p' subst e1 w1 e2 w2 e3 w3) X v := by
  rw [← qForm_sum]
  unfold qF openMonProd3Word
  congr 1
  calc
    (∑ o : Fin p' → Fin n,
        (evalOpenMon p e1 w1 X (o ∘ subst))ᴴ *
        evalOpenMon p e2 w2 X (o ∘ subst) *
        evalOpenMon p e3 w3 X (o ∘ subst))
      = ∑ o : Fin p' → Fin n,
          evalOpenMon p' e1 (w1.reverse.map (Sum.map subst id)) X o *
          evalOpenMon p' e2 (w2.map (Sum.map subst id)) X o *
          evalOpenMon p' e3 (w3.map (Sum.map subst id)) X o := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [evalOpenMon_conjTranspose hX, evalOpenMon_subst, evalOpenMon_subst, evalOpenMon_subst]
    _ = ∑ o : Fin p' → Fin n,
          evalOpenMon p' (e1 + e2 + e3)
            (((w1.reverse.map (Sum.map subst id)).map (Sum.map id (Fin.castAdd e2)) ++
              (w2.map (Sum.map subst id)).map (Sum.map id (Fin.natAdd e1))).map
                (Sum.map id (Fin.castAdd e3)) ++
             (w3.map (Sum.map subst id)).map (Sum.map id (Fin.natAdd (e1 + e2)))) X o := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [evalOpenMon_mul, evalOpenMon_mul]
    _ = _ := sum_evalOpenMon _ _ _ X

/-! ## 2. Universal 51-Word Canonicalizer (`basisWords51`, `reduceWord51`) -/

/-- Exact 51 reversal-canonical words of length `0..5` (Bell(0..5) = 76 modulo reversal). -/
def basisWords51 : Fin 51 → (k : ℕ) × List (Fin k)
  | ⟨0, _⟩  => ⟨0, []⟩
  | ⟨1, _⟩  => ⟨1, [0]⟩
  | ⟨2, _⟩  => ⟨1, [0, 0]⟩
  | ⟨3, _⟩  => ⟨2, [0, 1]⟩
  | ⟨4, _⟩  => ⟨1, [0, 0, 0]⟩
  | ⟨5, _⟩  => ⟨2, [0, 0, 1]⟩
  | ⟨6, _⟩  => ⟨2, [0, 1, 0]⟩
  | ⟨7, _⟩  => ⟨3, [0, 1, 2]⟩
  | ⟨8, _⟩  => ⟨1, [0, 0, 0, 0]⟩
  | ⟨9, _⟩  => ⟨2, [0, 0, 0, 1]⟩
  | ⟨10, _⟩ => ⟨2, [0, 0, 1, 0]⟩
  | ⟨11, _⟩ => ⟨2, [0, 0, 1, 1]⟩
  | ⟨12, _⟩ => ⟨2, [0, 1, 0, 1]⟩
  | ⟨13, _⟩ => ⟨2, [0, 1, 1, 0]⟩
  | ⟨14, _⟩ => ⟨3, [0, 0, 1, 2]⟩
  | ⟨15, _⟩ => ⟨3, [0, 1, 0, 2]⟩
  | ⟨16, _⟩ => ⟨3, [0, 1, 1, 2]⟩
  | ⟨17, _⟩ => ⟨3, [0, 1, 2, 0]⟩
  | ⟨18, _⟩ => ⟨4, [0, 1, 2, 3]⟩
  | ⟨19, _⟩ => ⟨1, [0, 0, 0, 0, 0]⟩
  | ⟨20, _⟩ => ⟨2, [0, 0, 0, 0, 1]⟩
  | ⟨21, _⟩ => ⟨2, [0, 0, 0, 1, 0]⟩
  | ⟨22, _⟩ => ⟨2, [0, 0, 0, 1, 1]⟩
  | ⟨23, _⟩ => ⟨2, [0, 0, 1, 0, 0]⟩
  | ⟨24, _⟩ => ⟨2, [0, 0, 1, 0, 1]⟩
  | ⟨25, _⟩ => ⟨2, [0, 0, 1, 1, 0]⟩
  | ⟨26, _⟩ => ⟨2, [0, 1, 0, 0, 1]⟩
  | ⟨27, _⟩ => ⟨2, [0, 1, 0, 1, 0]⟩
  | ⟨28, _⟩ => ⟨2, [0, 1, 1, 1, 0]⟩
  | ⟨29, _⟩ => ⟨3, [0, 0, 0, 1, 2]⟩
  | ⟨30, _⟩ => ⟨3, [0, 0, 1, 0, 2]⟩
  | ⟨31, _⟩ => ⟨3, [0, 0, 1, 1, 2]⟩
  | ⟨32, _⟩ => ⟨3, [0, 0, 1, 2, 0]⟩
  | ⟨33, _⟩ => ⟨3, [0, 0, 1, 2, 1]⟩
  | ⟨34, _⟩ => ⟨3, [0, 0, 1, 2, 2]⟩
  | ⟨35, _⟩ => ⟨3, [0, 1, 0, 0, 2]⟩
  | ⟨36, _⟩ => ⟨3, [0, 1, 0, 1, 2]⟩
  | ⟨37, _⟩ => ⟨3, [0, 1, 0, 2, 0]⟩
  | ⟨38, _⟩ => ⟨3, [0, 1, 0, 2, 1]⟩
  | ⟨39, _⟩ => ⟨3, [0, 1, 1, 0, 2]⟩
  | ⟨40, _⟩ => ⟨3, [0, 1, 1, 1, 2]⟩
  | ⟨41, _⟩ => ⟨3, [0, 1, 1, 2, 0]⟩
  | ⟨42, _⟩ => ⟨3, [0, 1, 2, 0, 1]⟩
  | ⟨43, _⟩ => ⟨3, [0, 1, 2, 1, 0]⟩
  | ⟨44, _⟩ => ⟨4, [0, 0, 1, 2, 3]⟩
  | ⟨45, _⟩ => ⟨4, [0, 1, 0, 2, 3]⟩
  | ⟨46, _⟩ => ⟨4, [0, 1, 1, 2, 3]⟩
  | ⟨47, _⟩ => ⟨4, [0, 1, 2, 0, 3]⟩
  | ⟨48, _⟩ => ⟨4, [0, 1, 2, 1, 3]⟩
  | ⟨49, _⟩ => ⟨4, [0, 1, 2, 3, 0]⟩
  | _       => ⟨5, [0, 1, 2, 3, 4]⟩

noncomputable def basisQF {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) (idx : Fin 51) : ℝ :=
  qF (basisWords51 idx).2 X v

/-- Pure-kernel membership test on `List (Fin k)` via `Nat.beq`. -/
def finMem {k : ℕ} (a : Fin k) : List (Fin k) → Bool
  | [] => false
  | x :: xs => Nat.beq a.1 x.1 || finMem a xs

lemma finMem_eq_true {k : ℕ} (a : Fin k) (w : List (Fin k)) :
    finMem a w = true ↔ a ∈ w := by
  induction w with
  | nil => simp [finMem]
  | cons x xs ih =>
    simp only [finMem, Bool.or_eq_true, List.mem_cons, ih]
    constructor
    · rintro (h | h)
      · exact Or.inl (Fin.ext (Nat.eq_of_beq_eq_true h))
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl (Nat.beq_refl _)
      · exact Or.inr h

def findFin : (k : ℕ) → (Fin k → Bool) → Option (Fin k)
  | 0, _ => none
  | k + 1, p =>
      if p (Fin.last k) then some (Fin.last k)
      else (findFin k (fun i => p i.castSucc)).map Fin.castSucc

lemma findFin_some {k : ℕ} {p : Fin k → Bool} {a : Fin k} (h : findFin k p = some a) :
    p a = true := by
  induction k with
  | zero => cases h
  | succ k ih =>
    unfold findFin at h
    split at h
    · cases h; assumption
    · cases hf : findFin k (fun i => p i.castSucc) with
      | none => rw [hf] at h; cases h
      | some b =>
        rw [hf] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact ih hf

lemma findFin_none {k : ℕ} {p : Fin k → Bool} (h : findFin k p = none) :
    ∀ i : Fin k, p i = false := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    unfold findFin at h
    split at h
    · cases h
    · rename_i hlast
      have hlast' : p (Fin.last k) = false := Bool.eq_false_iff.mpr hlast
      have hrec : findFin k (fun i => p i.castSucc) = none := by
        cases hf : findFin k (fun i => p i.castSucc) with
        | none => rfl
        | some b => rw [hf] at h; cases h
      intro i
      exact Fin.lastCases hlast' (fun j => ih hrec j) i

/-- Swap `a` and `b` on `Fin k` (pure computable via `Nat.beq`). -/
def finSwap {k : ℕ} (a b x : Fin k) : Fin k :=
  if Nat.beq x.1 a.1 then b else if Nat.beq x.1 b.1 then a else x

lemma finSwap_eq_equivSwap {k : ℕ} (a b x : Fin k) :
    finSwap a b x = Equiv.swap a b x := by
  unfold finSwap
  rw [Equiv.swap_apply_def]
  by_cases hxa : x = a
  · subst hxa; simp [Nat.beq_refl]
  · have h1 : Nat.beq x.1 a.1 = false := by
      cases hb : Nat.beq x.1 a.1 with
      | false => rfl
      | true => exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hb)) hxa
    by_cases hxb : x = b
    · subst hxb; simp [h1, hxa, Nat.beq_refl]
    · have h2 : Nat.beq x.1 b.1 = false := by
        cases hb : Nat.beq x.1 b.1 with
        | false => rfl
        | true => exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hb)) hxb
      simp [h1, h2, hxa, hxb]

/-- Lower `Fin (k + 1)` to `Fin k` (mapping `Fin.last k` to `0` if `k > 0`, never called on `Fin.last k`). -/
def lowerFin {k : ℕ} (x : Fin (k + 1)) : Option (Fin k) :=
  if h : x.1 < k then some ⟨x.1, h⟩ else none

def lowerWord {k : ℕ} : List (Fin (k + 1)) → Option (List (Fin k))
  | [] => some []
  | x :: xs =>
      match lowerFin x, lowerWord xs with
      | some y, some ys => some (y :: ys)
      | _, _ => none

lemma lowerWord_some_map {k : ℕ} {w : List (Fin (k + 1))} {w' : List (Fin k)}
    (h : lowerWord w = some w') : w = w'.map Fin.castSucc := by
  induction w generalizing w' with
  | nil => cases h; rfl
  | cons x xs ih =>
    unfold lowerWord at h
    cases hx : lowerFin x with
    | none => rw [hx] at h; cases h
    | some y =>
      cases hxs : lowerWord xs with
      | none => rw [hx, hxs] at h; cases h
      | some ys =>
        rw [hx, hxs] at h
        cases h
        simp only [List.map_cons]
        congr 1
        · unfold lowerFin at hx
          split at hx
          · cases hx; rfl
          · cases hx
        · exact ih hxs

lemma lowerWord_of_not_mem_last {k : ℕ} (w : List (Fin (k + 1))) (h : Fin.last k ∉ w) :
    ∃ w' : List (Fin k), lowerWord w = some w' := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    have hx_ne : x ≠ Fin.last k := fun heq => h (heq ▸ List.mem_cons_self ..)
    have hx_lt : x.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.2) (fun heq => hx_ne (Fin.ext heq))
    have ⟨ys, hys⟩ := ih (fun hmem => h (List.mem_cons_of_mem x hmem))
    refine ⟨⟨x.1, hx_lt⟩ :: ys, ?_⟩
    simp [lowerWord, lowerFin, hx_lt, hys]

/-- Structural recursion on `k` dropping all unused index variables (returning `(unused, ⟨k', w'⟩)`). -/
def dropUnused : (k : ℕ) → List (Fin k) → Nat × ((k' : ℕ) × List (Fin k'))
  | 0, w => (0, ⟨0, w⟩)
  | k + 1, w =>
      match findFin (k + 1) (fun a => !(finMem a w)) with
      | none => (0, ⟨k + 1, w⟩)
      | some a =>
          let wSwapped := w.map (finSwap a (Fin.last k))
          match lowerWord wSwapped with
          | some w' =>
              let res := dropUnused k w'
              (res.1 + 1, res.2)
          | none => (0, ⟨k + 1, w⟩)

lemma qF_dropUnused {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜) :
    ∀ (k : ℕ) (w : List (Fin k)),
      qF w X v = (n : ℝ) ^ (dropUnused k w).1 * qF (dropUnused k w).2.2 X v ∧
      (∀ a : Fin (dropUnused k w).2.1, a ∈ (dropUnused k w).2.2) := by
  intro k
  induction k with
  | zero =>
    intro w
    refine ⟨by simp [dropUnused], fun a => Fin.elim0 a⟩
  | succ k ih =>
    intro w
    cases hf : findFin (k + 1) (fun a => !(finMem a w)) with
    | none =>
      have hdu : dropUnused (k + 1) w = (0, ⟨k + 1, w⟩) := by simp [dropUnused, hf]
      rw [hdu]
      refine ⟨by simp, fun a => ?_⟩
      have hfa := findFin_none hf a
      simp only [Bool.not_eq_false'] at hfa
      exact (finMem_eq_true a w).mp hfa
    | some a =>
      have ha_not : a ∉ w := by
        have hfa := findFin_some hf
        simp only [Bool.not_eq_true'] at hfa
        intro hmem
        have := (finMem_eq_true a w).mpr hmem
        rw [hfa] at this; cases this
      have hlast_not : Fin.last k ∉ w.map (finSwap a (Fin.last k)) := by
        simp only [List.mem_map, not_exists, not_and]
        intro x hx heq
        rw [finSwap_eq_equivSwap] at heq
        have hxa : x = a := (Equiv.swap a (Fin.last k)).injective (by
          rw [heq, Equiv.swap_apply_left])
        exact ha_not (hxa ▸ hx)
      obtain ⟨w', hw'⟩ := lowerWord_of_not_mem_last (w.map (finSwap a (Fin.last k))) hlast_not
      have hdu : dropUnused (k + 1) w = ((dropUnused k w').1 + 1, (dropUnused k w').2) := by
        simp [dropUnused, hf, hw']
      rw [hdu]
      have hw_cast : w.map (finSwap a (Fin.last k)) = w'.map Fin.castSucc :=
        lowerWord_some_map hw'
      have hq1 : qF w X v = qF (w'.map Fin.castSucc) X v := by
        rw [← hw_cast]
        have heq_map : w.map (finSwap a (Fin.last k)) = w.map (Equiv.swap a (Fin.last k)) :=
          List.map_congr_left fun x _ => finSwap_eq_equivSwap a (Fin.last k) x
        rw [heq_map]
        exact (qF_comp_equiv (Equiv.swap a (Fin.last k)) w X v).symm
      have hq2 : qF (w'.map Fin.castSucc) X v = (n : ℝ) * qF w' X v := qF_castSucc w' X v
      obtain ⟨ih_q, ih_mem⟩ := ih w'
      refine ⟨?_, ih_mem⟩
      rw [hq1, hq2, ih_q, pow_succ]
      ring

/-- First-appearance deduplicated list of elements in `w`. -/
def firstAppAux {k : ℕ} (seen : List (Fin k)) : List (Fin k) → List (Fin k)
  | [] => seen.reverse
  | x :: xs => if finMem x seen then firstAppAux seen xs else firstAppAux (x :: seen) xs

def firstApp {k : ℕ} (w : List (Fin k)) : List (Fin k) := firstAppAux [] w

def indexOfFin {k : ℕ} (a : Fin k) : List (Fin k) → Nat
  | [] => 0
  | x :: xs => if Nat.beq a.1 x.1 then 0 else (indexOfFin a xs) + 1

/-- Check `ord : List (Fin k)` has length `k` and every `Fin k` appears in `ord`, then relabel `w`. -/
def relabelByFirstApp {k : ℕ} (w : List (Fin k)) : List (Fin k) :=
  let ord := firstApp w
  if _h : ord.length = k then
    w.map fun a =>
      let idx := indexOfFin a ord
      if hlt : idx < k then ⟨idx, hlt⟩ else a
  else w

lemma firstAppAux_nodup_mem {k : ℕ} (seen w : List (Fin k)) (hnd : seen.Nodup) :
    (firstAppAux seen w).Nodup ∧ ∀ a, a ∈ firstAppAux seen w ↔ a ∈ seen ∨ a ∈ w := by
  induction w generalizing seen with
  | nil =>
    simp [firstAppAux, hnd]
  | cons x xs ih =>
    unfold firstAppAux
    by_cases hx : finMem x seen = true
    · simp only [hx, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih seen hnd
      refine ⟨h1, fun a => ?_⟩
      rw [h2]
      have hx_mem : x ∈ seen := (finMem_eq_true x seen).mp hx
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem x h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inl hx_mem
          · exact Or.inr h'
    · have hxf : finMem x seen = false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      have hx_not : x ∉ seen := fun hm => hx ((finMem_eq_true x seen).mpr hm)
      obtain ⟨h1, h2⟩ := ih (x :: seen) (List.nodup_cons.mpr ⟨hx_not, hnd⟩)
      refine ⟨h1, fun a => ?_⟩
      rw [h2]
      simp only [List.mem_cons]
      tauto

lemma indexOfFin_lt_and_get {k : ℕ} (a : Fin k) (l : List (Fin k)) (hm : a ∈ l) :
    ∃ hlt : indexOfFin a l < l.length, l[indexOfFin a l]'hlt = a := by
  induction l with
  | nil => cases hm
  | cons x xs ih =>
    unfold indexOfFin
    by_cases hax : a = x
    · subst hax
      simp [Nat.beq_refl]
    · have hbeq : Nat.beq a.1 x.1 = false := by
        cases hb : Nat.beq a.1 x.1 with
        | false => rfl
        | true => exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hb)) hax
      have hxs : a ∈ xs := (List.mem_cons.mp hm).resolve_left hax
      obtain ⟨hlt, hget⟩ := ih hxs
      refine ⟨by simp [hbeq, hlt], ?_⟩
      simp [hbeq, hget]

lemma qF_relabelByFirstApp {d n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜)
    (w : List (Fin k)) (hall : ∀ a : Fin k, a ∈ w) :
    qF (relabelByFirstApp w) X v = qF w X v := by
  unfold relabelByFirstApp
  obtain ⟨hnd0, hmem⟩ := firstAppAux_nodup_mem [] w List.nodup_nil
  have hnd : (firstApp w).Nodup := hnd0
  have hmem_all : ∀ a : Fin k, a ∈ firstApp w := fun a => (hmem a).mpr (Or.inr (hall a))
  have hlen : (firstApp w).length = k := by
    have hcard : (firstApp w).toFinset.card = k := by
      have heq : (firstApp w).toFinset = (Finset.univ : Finset (Fin k)) := by
        ext a; simp [hmem_all a]
      rw [heq, Finset.card_univ, Fintype.card_fin]
    rw [List.toFinset_card_of_nodup hnd] at hcard
    exact hcard
  simp only [hlen, ↓reduceDIte]
  -- Build bijection `e : Fin k ≃ Fin k` mapping `i ↦ (firstApp w)[i]`
  let f : Fin k → Fin k := fun i => (firstApp w)[i.1]'(by omega)
  have hfinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  let e : Fin k ≃ Fin k := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hmap : (w.map fun a =>
      if hlt : indexOfFin a (firstApp w) < k then ⟨indexOfFin a (firstApp w), hlt⟩ else a) =
      w.map e.symm := by
    refine List.map_congr_left fun a _ => ?_
    obtain ⟨hlt, hget⟩ := indexOfFin_lt_and_get a (firstApp w) (hmem_all a)
    have hlt_k : indexOfFin a (firstApp w) < k := by omega
    simp only [hlt_k, ↓reduceDIte]
    symm
    apply e.symm_apply_eq.mpr
    exact hget.symm
  rw [hmap]
  exact qF_comp_equiv e.symm w X v

def lexLeFin {k : ℕ} : List (Fin k) → List (Fin k) → Bool
  | [], _ => true
  | a :: as, l2 =>
      match l2 with
      | [] => false
      | b :: bs => if Nat.beq a.1 b.1 then lexLeFin as bs else Nat.ble a.1 b.1

def revCanonWord {k : ℕ} (w : List (Fin k)) : List (Fin k) :=
  let c1 := relabelByFirstApp w
  let c2 := relabelByFirstApp w.reverse
  if lexLeFin c1 c2 then c1 else c2

lemma qF_revCanonWord {d n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (v : Fin d → 𝕜) (w : List (Fin k)) (hall : ∀ a : Fin k, a ∈ w) :
    qF (revCanonWord w) X v = qF w X v := by
  dsimp only [revCanonWord]
  split
  · exact qF_relabelByFirstApp X v w hall
  · rw [qF_relabelByFirstApp X v w.reverse (fun a => List.mem_reverse.mpr (hall a)),
      qF_reverse hX]

def finListEq {k1 k2 : ℕ} : List (Fin k1) → List (Fin k2) → Bool
  | [], l2 => match l2 with | [] => true | _ => false
  | a :: as, l2 =>
      match l2 with
      | [] => false
      | b :: bs => Nat.beq a.1 b.1 && finListEq as bs

lemma finListEq_eq {k : ℕ} {w1 w2 : List (Fin k)} (h : finListEq w1 w2 = true) : w1 = w2 := by
  induction w1 generalizing w2 with
  | nil => cases w2 <;> simp_all [finListEq]
  | cons a as ih =>
    cases w2 with
    | nil => simp [finListEq] at h
    | cons b bs =>
      simp only [finListEq, Bool.and_eq_true] at h
      exact congrArg₂ List.cons (Fin.ext (Nat.eq_of_beq_eq_true h.1)) (ih h.2)

/-- O(1) direct pattern-match lookup on `List Nat` for the 51 reversal-canonical words. -/
def lookupNatWord51 : List Nat → Option (Fin 51)
  | []              => some ⟨0, by omega⟩
  | [0]             => some ⟨1, by omega⟩
  | [0, 0]          => some ⟨2, by omega⟩
  | [0, 1]          => some ⟨3, by omega⟩
  | [0, 0, 0]       => some ⟨4, by omega⟩
  | [0, 0, 1]       => some ⟨5, by omega⟩
  | [0, 1, 0]       => some ⟨6, by omega⟩
  | [0, 1, 2]       => some ⟨7, by omega⟩
  | [0, 0, 0, 0]    => some ⟨8, by omega⟩
  | [0, 0, 0, 1]    => some ⟨9, by omega⟩
  | [0, 0, 1, 0]    => some ⟨10, by omega⟩
  | [0, 0, 1, 1]    => some ⟨11, by omega⟩
  | [0, 1, 0, 1]    => some ⟨12, by omega⟩
  | [0, 1, 1, 0]    => some ⟨13, by omega⟩
  | [0, 0, 1, 2]    => some ⟨14, by omega⟩
  | [0, 1, 0, 2]    => some ⟨15, by omega⟩
  | [0, 1, 1, 2]    => some ⟨16, by omega⟩
  | [0, 1, 2, 0]    => some ⟨17, by omega⟩
  | [0, 1, 2, 3]    => some ⟨18, by omega⟩
  | [0, 0, 0, 0, 0] => some ⟨19, by omega⟩
  | [0, 0, 0, 0, 1] => some ⟨20, by omega⟩
  | [0, 0, 0, 1, 0] => some ⟨21, by omega⟩
  | [0, 0, 0, 1, 1] => some ⟨22, by omega⟩
  | [0, 0, 1, 0, 0] => some ⟨23, by omega⟩
  | [0, 0, 1, 0, 1] => some ⟨24, by omega⟩
  | [0, 0, 1, 1, 0] => some ⟨25, by omega⟩
  | [0, 1, 0, 0, 1] => some ⟨26, by omega⟩
  | [0, 1, 0, 1, 0] => some ⟨27, by omega⟩
  | [0, 1, 1, 1, 0] => some ⟨28, by omega⟩
  | [0, 0, 0, 1, 2] => some ⟨29, by omega⟩
  | [0, 0, 1, 0, 2] => some ⟨30, by omega⟩
  | [0, 0, 1, 1, 2] => some ⟨31, by omega⟩
  | [0, 0, 1, 2, 0] => some ⟨32, by omega⟩
  | [0, 0, 1, 2, 1] => some ⟨33, by omega⟩
  | [0, 0, 1, 2, 2] => some ⟨34, by omega⟩
  | [0, 1, 0, 0, 2] => some ⟨35, by omega⟩
  | [0, 1, 0, 1, 2] => some ⟨36, by omega⟩
  | [0, 1, 0, 2, 0] => some ⟨37, by omega⟩
  | [0, 1, 0, 2, 1] => some ⟨38, by omega⟩
  | [0, 1, 1, 0, 2] => some ⟨39, by omega⟩
  | [0, 1, 1, 1, 2] => some ⟨40, by omega⟩
  | [0, 1, 1, 2, 0] => some ⟨41, by omega⟩
  | [0, 1, 2, 0, 1] => some ⟨42, by omega⟩
  | [0, 1, 2, 1, 0] => some ⟨43, by omega⟩
  | [0, 0, 1, 2, 3] => some ⟨44, by omega⟩
  | [0, 1, 0, 2, 3] => some ⟨45, by omega⟩
  | [0, 1, 1, 2, 3] => some ⟨46, by omega⟩
  | [0, 1, 2, 0, 3] => some ⟨47, by omega⟩
  | [0, 1, 2, 1, 3] => some ⟨48, by omega⟩
  | [0, 1, 2, 3, 0] => some ⟨49, by omega⟩
  | [0, 1, 2, 3, 4] => some ⟨50, by omega⟩
  | _               => none

def lookupBasis51 (k : ℕ) (w : List (Fin k)) : Option (Fin 51) :=
  match lookupNatWord51 (w.map Fin.val) with
  | some idx =>
      let bw := basisWords51 idx
      if Nat.beq k bw.1 && finListEq w bw.2 then some idx else none
  | none => none

lemma lookupBasis51_sound {d n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜)
    (w : List (Fin k)) {idx : Fin 51} (h : lookupBasis51 k w = some idx) :
    qF w X v = basisQF X v idx := by
  unfold lookupBasis51 at h
  cases hlu : lookupNatWord51 (w.map Fin.val) with
  | none => rw [hlu] at h; cases h
  | some idx' =>
    rw [hlu] at h
    dsimp only at h
    split at h
    · rename_i hmatch
      cases h
      simp only [Bool.and_eq_true] at hmatch
      unfold basisQF
      rcases hbw : basisWords51 idx with ⟨k', w'⟩
      rw [hbw] at hmatch
      dsimp only at hmatch ⊢
      have hk : k = k' := Nat.eq_of_beq_eq_true hmatch.1
      subst hk
      have hw : w = w' := finListEq_eq hmatch.2
      rw [hw]
    · cases h

/-- Master computable reducer: reduces ANY word `w : List (Fin k)` to `(unused_power, idx : Fin 51)`. -/
def reduceWord51 (k : ℕ) (w : List (Fin k)) : Option (Nat × Fin 51) :=
  let dr := dropUnused k w
  let c := revCanonWord dr.2.2
  match lookupBasis51 dr.2.1 c with
  | some idx => some (dr.1, idx)
  | none => none

lemma qF_of_reduceWord51 {d n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (v : Fin d → 𝕜) (w : List (Fin k)) {u : Nat} {idx : Fin 51}
    (h : reduceWord51 k w = some (u, idx)) :
    qF w X v = (n : ℝ) ^ u * basisQF X v idx := by
  dsimp only [reduceWord51] at h
  cases hlu : lookupBasis51 (dropUnused k w).2.1 (revCanonWord (dropUnused k w).2.2) with
  | none => rw [hlu] at h; cases h
  | some j =>
    rw [hlu] at h
    cases h
    obtain ⟨hq, hall⟩ := qF_dropUnused X v k w
    rw [hq, ← qF_revCanonWord hX v (dropUnused k w).2.2 hall,
      lookupBasis51_sound X v _ hlu]

/-! ## 3. Generic Basis Change, Peeling, & Pure-Kernel 51-Bucket Accumulator -/

/-- Exact linear change-of-basis identity for Hermitian quadratic forms. -/
lemma qForm_basis_change {d k m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin d) (Fin d) 𝕜)
    (M : Fin m → Matrix (Fin d) (Fin d) 𝕜)
    (T : Fin k → Fin m → ℝ)
    (Y : Fin k → Fin k → ℝ) (v : Fin d → 𝕜) :
    (∑ r : Fin k, ∑ s : Fin k,
      Y r s * qForm ((∑ a : Fin m, (T r a : 𝕜) • M a)ᴴ * H * (∑ b : Fin m, (T s b : 𝕜) • M b)) v) =
    ∑ a : Fin m, ∑ b : Fin m,
      (∑ r : Fin k, ∑ s : Fin k, T r a * Y r s * T s b) * qForm ((M a)ᴴ * H * M b) v := by
  have hinner : ∀ r s : Fin k,
      qForm ((∑ a : Fin m, (T r a : 𝕜) • M a)ᴴ * H * (∑ b : Fin m, (T s b : 𝕜) • M b)) v =
      ∑ a : Fin m, ∑ b : Fin m, T r a * T s b * qForm ((M a)ᴴ * H * M b) v := by
    intro r s
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul, qForm_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, qForm_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, qForm_smul_real, qForm_smul_real]
    ring
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  conv_rhs => arg 2; ext r; rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

/-- Peeling identity for 2 distinct indices (`i : Fin n`, `j ∈ univ.erase i`). -/
lemma sum_distinct2 {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ (univ : Finset (Fin n)).erase i, f i j) =
      (∑ o : Fin 2 → Fin n, f (o 0) (o 1)) - (∑ o : Fin 1 → Fin n, f (o 0) (o 0)) := by
  have h1 : ∀ i : Fin n, (∑ j ∈ (univ : Finset (Fin n)).erase i, f i j) =
      (∑ j : Fin n, f i j) - f i i := fun i => Finset.sum_erase_eq_sub (Finset.mem_univ i)
  simp_rw [h1, Finset.sum_sub_distrib]
  congr 1
  · let e2 : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
      { toFun := fun p i => if i.1 = 0 then p.1 else p.2
        invFun := fun o => (o 0, o 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun o => by funext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_prod_type (f := fun p : Fin n × Fin n => f p.1 p.2)]
    exact Fintype.sum_equiv e2 _ _ fun ⟨_, _⟩ => rfl
  · let e1 : Fin n ≃ (Fin 1 → Fin n) :=
      { toFun := fun i _ => i
        invFun := fun o => o 0
        left_inv := fun _ => rfl
        right_inv := fun o => by funext i; fin_cases i; rfl }
    exact Fintype.sum_equiv e1 _ _ fun _ => rfl

/-- Peeling identity for 3 distinct indices (`i0`, `j ∈ univ.erase i0`, `k ∈ (univ.erase i0).erase j`). -/
lemma sum_distinct3 {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ i0 : Fin n, ∑ j ∈ (univ : Finset (Fin n)).erase i0,
      ∑ k ∈ ((univ : Finset (Fin n)).erase i0).erase j, f i0 j k) =
      (∑ o : Fin 3 → Fin n, f (o 0) (o 1) (o 2)) -
      (∑ o : Fin 2 → Fin n, f (o 0) (o 0) (o 1)) -
      (∑ o : Fin 2 → Fin n, f (o 0) (o 1) (o 0)) -
      (∑ o : Fin 2 → Fin n, f (o 0) (o 1) (o 1)) +
      2 * (∑ o : Fin 1 → Fin n, f (o 0) (o 0) (o 0)) := by
  have hinner : ∀ i0 : Fin n, ∀ j ∈ (univ : Finset (Fin n)).erase i0,
      (∑ k ∈ ((univ : Finset (Fin n)).erase i0).erase j, f i0 j k) =
      (∑ k : Fin n, f i0 j k) - f i0 j i0 - f i0 j j := by
    intro i0 j hj
    rw [Finset.sum_erase_eq_sub hj, Finset.sum_erase_eq_sub (Finset.mem_univ i0)]
  have hmid : ∀ i0 : Fin n,
      (∑ j ∈ (univ : Finset (Fin n)).erase i0,
        ∑ k ∈ ((univ : Finset (Fin n)).erase i0).erase j, f i0 j k) =
      (∑ j : Fin n, ∑ k : Fin n, f i0 j k) - (∑ k : Fin n, f i0 i0 k) -
      (∑ j : Fin n, f i0 j i0) - (∑ j : Fin n, f i0 j j) + 2 * f i0 i0 i0 := by
    intro i0
    rw [Finset.sum_congr rfl (hinner i0)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_erase_eq_sub (Finset.mem_univ i0),
      Finset.sum_erase_eq_sub (Finset.mem_univ i0),
      Finset.sum_erase_eq_sub (Finset.mem_univ i0)]
    ring
  simp_rw [hmid, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have he1 : ∀ g : Fin n → ℝ, (∑ i : Fin n, g i) = ∑ o : Fin 1 → Fin n, g (o 0) := by
    intro g
    let e1 : Fin n ≃ (Fin 1 → Fin n) :=
      { toFun := fun i _ => i, invFun := fun o => o 0, left_inv := fun _ => rfl,
        right_inv := fun o => by funext i; fin_cases i; rfl }
    exact Fintype.sum_equiv e1 _ _ fun _ => rfl
  have he2 : ∀ g : Fin n → Fin n → ℝ,
      (∑ i : Fin n, ∑ j : Fin n, g i j) = ∑ o : Fin 2 → Fin n, g (o 0) (o 1) := by
    intro g
    let e2 : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
      { toFun := fun p i => if i.1 = 0 then p.1 else p.2, invFun := fun o => (o 0, o 1),
        left_inv := fun ⟨_, _⟩ => rfl,
        right_inv := fun o => by funext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_prod_type (f := fun p : Fin n × Fin n => g p.1 p.2)]
    exact Fintype.sum_equiv e2 _ _ fun ⟨_, _⟩ => rfl
  have he3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f i j k) =
      ∑ o : Fin 3 → Fin n, f (o 0) (o 1) (o 2) := by
    let e3 : ((Fin n × Fin n) × Fin n) ≃ (Fin 3 → Fin n) :=
      { toFun := fun q i => if i.1 = 0 then q.1.1 else if i.1 = 1 then q.1.2 else q.2,
        invFun := fun o => ((o 0, o 1), o 2),
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl,
        right_inv := fun o => by funext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_prod_type (f := fun p : Fin n × Fin n => ∑ k : Fin n, f p.1 p.2 k)]
    rw [← Fintype.sum_prod_type (f := fun q : (Fin n × Fin n) × Fin n => f q.1.1 q.1.2 q.2)]
    exact Fintype.sum_equiv e3 _ _ fun ⟨⟨_, _⟩, _⟩ => rfl
  rw [he3, he2 (fun a b => f a a b), he2 (fun a b => f a b a), he2 (fun a b => f a b b),
    he1 (fun a => f a a a)]

/-! ### 51-Bucket Pure-Kernel Polynomial Vector Operations -/

/-- A vector of 51 integer polynomials represented as a flat `List (List NP)`. -/
def vec51Zero : List (List NP) := List.replicate 51 []

def listGetPoly : Nat → List (List NP) → List NP
  | _, [] => []
  | 0, x :: _ => x
  | n + 1, _ :: xs => listGetPoly n xs

def listAddPolyAt : Nat → List NP → List (List NP) → List (List NP)
  | _, _, [] => []
  | 0, p, x :: xs => polyAdd p x :: xs
  | n + 1, p, x :: xs => x :: listAddPolyAt n p xs

def vec51Add : List (List NP) → List (List NP) → List (List NP)
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => polyAdd a b :: vec51Add as bs

def vec51ScalePoly (s : List NP) : List (List NP) → List (List NP)
  | [] => []
  | p :: ps => polyMul s p :: vec51ScalePoly s ps

def polyShiftMulX : Nat → List NP → List NP
  | 0, p => p
  | u + 1, p => (0, 0) :: polyShiftMulX u p

lemma evalPolyNP_shiftMulX (u : Nat) (p : List NP) (x : ℝ) :
    evalPolyNP (polyShiftMulX u p) x = x ^ u * evalPolyNP p x := by
  induction u with
  | zero => simp [polyShiftMulX]
  | succ u ih =>
    simp only [polyShiftMulX, evalPolyNP, ih, pow_succ]
    unfold npVal; simp only [Nat.cast_zero, sub_self, zero_add]
    ring

noncomputable def evalVec51 (vec : List (List NP)) (x : ℝ) (F : Fin 51 → ℝ) : ℝ :=
  ∑ idx : Fin 51, evalPolyNP (listGetPoly idx.1 vec) x * F idx

lemma listGetPoly_replicate_zero (i : Nat) : listGetPoly i vec51Zero = [] := by
  suffices ∀ m i, listGetPoly i (List.replicate m ([] : List NP)) = [] from this 51 i
  intro m; induction m with
  | zero => intro _; simp [listGetPoly]
  | succ m ih =>
    intro i; cases i with
    | zero => rfl
    | succ i => exact ih i

lemma evalVec51_zero (x : ℝ) (F : Fin 51 → ℝ) : evalVec51 vec51Zero x F = 0 := by
  unfold evalVec51
  refine Finset.sum_eq_zero fun idx _ => ?_
  rw [listGetPoly_replicate_zero, evalPolyNP, zero_mul]

lemma listGetPoly_addAt (i j : Nat) (p : List NP) (vec : List (List NP)) (hj : j < vec.length) :
    listGetPoly j (listAddPolyAt i p vec) =
      if j = i then polyAdd p (listGetPoly j vec) else listGetPoly j vec := by
  induction vec generalizing i j with
  | nil => simp at hj
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp [listAddPolyAt, listGetPoly]
      | succ j => simp [listAddPolyAt, listGetPoly]
    | succ i =>
      cases j with
      | zero => simp [listAddPolyAt, listGetPoly]
      | succ j =>
        simp only [listAddPolyAt, listGetPoly]
        rw [ih i j (Nat.lt_of_succ_lt_succ hj)]
        simp

lemma listAddPolyAt_length (i : Nat) (p : List NP) (vec : List (List NP)) :
    (listAddPolyAt i p vec).length = vec.length := by
  induction vec generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i <;> simp [listAddPolyAt, ih]

lemma evalVec51_addAt (idx : Fin 51) (p : List NP) (vec : List (List NP))
    (hlen : vec.length = 51) (x : ℝ) (F : Fin 51 → ℝ) :
    evalVec51 (listAddPolyAt idx.1 p vec) x F =
      evalPolyNP p x * F idx + evalVec51 vec x F := by
  unfold evalVec51
  have hterm : ∀ j : Fin 51,
      evalPolyNP (listGetPoly j.1 (listAddPolyAt idx.1 p vec)) x * F j =
      (if j = idx then evalPolyNP p x * F j else 0) +
      evalPolyNP (listGetPoly j.1 vec) x * F j := by
    intro j
    rw [listGetPoly_addAt idx.1 j.1 p vec (by omega)]
    by_cases hj : j = idx
    · subst hj; simp [evalPolyNP_add]; ring
    · have hjv : j.1 ≠ idx.1 := fun h => hj (Fin.ext h)
      simp [hj, hjv]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  simp

lemma vec51Add_length {a b : List (List NP)} (ha : a.length = 51) (hb : b.length = 51) :
    (vec51Add a b).length = 51 := by
  suffices ∀ (L : Nat) (a b : List (List NP)), a.length = L → b.length = L →
      (vec51Add a b).length = L from this 51 a b ha hb
  intro L; induction L with
  | zero =>
    intro a b ha hb
    cases a <;> cases b <;> simp_all [vec51Add]
  | succ L ih =>
    intro a b ha hb
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp only [vec51Add, List.length_cons]
        exact congrArg Nat.succ (ih xs ys (Nat.succ.inj ha) (Nat.succ.inj hb))

lemma listGetPoly_vec51Add (j : Nat) (a b : List (List NP)) (hj : j < a.length) (heq : a.length = b.length) :
    listGetPoly j (vec51Add a b) = polyAdd (listGetPoly j a) (listGetPoly j b) := by
  induction a generalizing j b with
  | nil => simp at hj
  | cons x xs ih =>
    cases b with
    | nil => simp at heq
    | cons y ys =>
      cases j with
      | zero => rfl
      | succ j =>
        exact ih j ys (Nat.lt_of_succ_lt_succ hj) (Nat.succ.inj heq)

lemma evalVec51_add {a b : List (List NP)} (ha : a.length = 51) (hb : b.length = 51)
    (x : ℝ) (F : Fin 51 → ℝ) :
    evalVec51 (vec51Add a b) x F = evalVec51 a x F + evalVec51 b x F := by
  unfold evalVec51
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [listGetPoly_vec51Add idx.1 a b (by omega) (by rw [ha, hb]), evalPolyNP_add]; ring

lemma vec51ScalePoly_length (s : List NP) (a : List (List NP)) :
    (vec51ScalePoly s a).length = a.length := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [vec51ScalePoly, ih]

lemma listGetPoly_vec51ScalePoly (j : Nat) (s : List NP) (a : List (List NP)) (hj : j < a.length) :
    listGetPoly j (vec51ScalePoly s a) = polyMul s (listGetPoly j a) := by
  induction a generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hj)

lemma evalVec51_scalePoly {a : List (List NP)} (ha : a.length = 51) (s : List NP)
    (x : ℝ) (F : Fin 51 → ℝ) :
    evalVec51 (vec51ScalePoly s a) x F = evalPolyNP s x * evalVec51 a x F := by
  unfold evalVec51
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [listGetPoly_vec51ScalePoly idx.1 s a (by omega), evalPolyNP_mul]; ring

/-- Descriptor for a single open monomial `(e, w)`. -/
structure OpenMonDesc (p : ℕ) where
  e : ℕ
  w : List (Fin p ⊕ Fin e)

/-- Descriptor for a peeling branch `(sign_coeff, p_after, subst)`. -/
structure PeelBranch (p : ℕ) where
  coeff : NP
  pAfter : ℕ
  subst : Fin p → Fin pAfter

/-- Descriptor for a middle matrix term `(sign_coeff, e_mid, w_mid)`. -/
structure MidTerm (p : ℕ) where
  coeff : NP
  eMid : ℕ
  wMid : List (Fin p ⊕ Fin eMid)

def isPolyZero : List NP → Bool
  | [] => true
  | (p, q) :: cs => Nat.beq p q && isPolyZero cs

lemma evalPolyNP_eq_zero_of_isPolyZero {p : List NP} (h : isPolyZero p = true) (x : ℝ) :
    evalPolyNP p x = 0 := by
  induction p with
  | nil => simp [evalPolyNP]
  | cons c cs ih =>
    cases c with
    | mk a b =>
      simp only [isPolyZero, Bool.and_eq_true] at h
      unfold evalPolyNP npVal
      have hab : (a : ℝ) = (b : ℝ) := congrArg Nat.cast (Nat.eq_of_beq_eq_true h.1)
      rw [hab, ih h.2]; ring

/-- Accumulate a single scalar polynomial `c` times a list of `(PeelBranch, MidTerm)` pairs for `(m1, m3)`. -/
def accumPairBranches {p : ℕ} (m1 m3 : OpenMonDesc p) (c : List NP)
    (peels : List (PeelBranch p)) (mids : List (MidTerm p))
    (acc : Option (List (List NP))) : Option (List (List NP)) :=
  if isPolyZero c then acc
  else
    peels.foldl (fun accP pb =>
      mids.foldl (fun accM mt =>
        match accM with
        | none => none
        | some vec =>
            let fullW := openMonProd3Word p pb.pAfter pb.subst m1.e m1.w mt.eMid mt.wMid m3.e m3.w
            match reduceWord51 (pb.pAfter + (m1.e + mt.eMid + m3.e)) fullW with
            | none => none
            | some (u, idx) =>
                let term := polyShiftMulX u (polyScale (npMul pb.coeff mt.coeff) c)
                some (listAddPolyAt idx.1 term vec)) accP) acc

/-- Row-cached `(Tᵀ * Y * T) a b` entry computed purely in `List NP`. -/
def matTytRow {k m : ℕ} (T : Fin k → Fin m → List NP) (Y : Fin k → Fin k → List NP)
    (a : Fin m) (s : Fin k) : List NP :=
  foldFin k (fun r accR =>
    let tra := T r a
    if isPolyZero tra then accR else polyAdd (polyMul tra (Y r s)) accR) []

def matTytEntry {k m : ℕ} (T : Fin k → Fin m → List NP) (Y : Fin k → Fin k → List NP)
    (a b : Fin m) : List NP :=
  foldFin k (fun s accS =>
    let tsb := T s b
    if isPolyZero tsb then accS else polyAdd (polyMul (matTytRow T Y a s) tsb) accS) []

def vec51AddOpt : Option (List (List NP)) → Option (List (List NP)) → Option (List (List NP))
  | some a, some b => some (vec51Add a b)
  | _, _ => none

/-- Pure-kernel 51-bucket expansion of `∑ r s, Y r s * qForm (Q̃ rᴴ * H * Q̃ s) v`
computed row-by-row (`O(m)` stack depth instead of `O(m^2)`!). -/
def accumBlock51 {p k m : ℕ}
    (mons : Fin m → OpenMonDesc p)
    (T : Fin k → Fin m → List NP)
    (Y : Fin k → Fin k → List NP)
    (peels : List (PeelBranch p))
    (mids : List (MidTerm p)) : Option (List (List NP)) :=
  foldFin m (fun a accA =>
    let row := foldFin m (fun b accB =>
      accumPairBranches (mons a) (mons b) (matTytEntry T Y a b) peels mids accB) (some vec51Zero)
    vec51AddOpt row accA)
    (some vec51Zero)

lemma accumPairBranches_sound {d n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (m1 m3 : OpenMonDesc p) (c : List NP)
    (peels : List (PeelBranch p)) (mids : List (MidTerm p))
    (vec0 vec1 : List (List NP)) (hlen0 : vec0.length = 51)
    (hacc : accumPairBranches m1 m3 c peels mids (some vec0) = some vec1)
    (v : Fin d → 𝕜) :
    vec1.length = 51 ∧
    evalVec51 vec1 (n : ℝ) (basisQF X v) =
      evalVec51 vec0 (n : ℝ) (basisQF X v) +
      evalPolyNP c (n : ℝ) *
        (peels.map fun pb => npVal pb.coeff *
          ∑ o : Fin pb.pAfter → Fin n,
            qForm ((evalOpenMon p m1.e m1.w X (o ∘ pb.subst))ᴴ *
              (mids.map fun mt => (npVal mt.coeff : 𝕜) •
                evalOpenMon p mt.eMid mt.wMid X (o ∘ pb.subst)).sum *
              evalOpenMon p m3.e m3.w X (o ∘ pb.subst)) v).sum := by
  unfold accumPairBranches at hacc
  by_cases hc0 : isPolyZero c = true
  · simp only [hc0, ↓reduceIte, Option.some.injEq] at hacc
    subst hacc
    rw [evalPolyNP_eq_zero_of_isPolyZero hc0 (n : ℝ), zero_mul, add_zero]
    exact ⟨hlen0, rfl⟩
  · have hcf : isPolyZero c = false := Bool.eq_false_iff.mpr hc0
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hacc
    -- Inner fold over `mids`
    have hinner : ∀ (pb : PeelBranch p) (ms : List (MidTerm p)) (v0 v1 : List (List NP)),
        v0.length = 51 →
        ms.foldl (fun accM mt =>
          match accM with
          | none => none
          | some vec =>
              let fullW := openMonProd3Word p pb.pAfter pb.subst m1.e m1.w mt.eMid mt.wMid m3.e m3.w
              match reduceWord51 (pb.pAfter + (m1.e + mt.eMid + m3.e)) fullW with
              | none => none
              | some (u, idx) =>
                  let term := polyShiftMulX u (polyScale (npMul pb.coeff mt.coeff) c)
                  some (listAddPolyAt idx.1 term vec)) (some v0) = some v1 →
        v1.length = 51 ∧
        evalVec51 v1 (n : ℝ) (basisQF X v) =
          evalVec51 v0 (n : ℝ) (basisQF X v) +
          evalPolyNP c (n : ℝ) * (npVal pb.coeff *
            ∑ o : Fin pb.pAfter → Fin n,
              qForm ((evalOpenMon p m1.e m1.w X (o ∘ pb.subst))ᴴ *
                (ms.map fun mt => (npVal mt.coeff : 𝕜) •
                  evalOpenMon p mt.eMid mt.wMid X (o ∘ pb.subst)).sum *
                evalOpenMon p m3.e m3.w X (o ∘ pb.subst)) v) := by
      intro pb ms
      induction ms with
      | nil =>
        intro v0 v1 hv0 h
        cases h
        simp [qForm_zero]
        exact hv0
      | cons mt mts ih =>
        intro v0 v1 hv0 h
        simp only [List.foldl_cons] at h
        cases hred : reduceWord51 (pb.pAfter + (m1.e + mt.eMid + m3.e))
            (openMonProd3Word p pb.pAfter pb.subst m1.e m1.w mt.eMid mt.wMid m3.e m3.w) with
        | none =>
          rw [hred] at h
          have hnone : ∀ l : List (MidTerm p),
              l.foldl (fun accM mt =>
                match accM with
                | none => none
                | some vec =>
                    let fullW := openMonProd3Word p pb.pAfter pb.subst m1.e m1.w mt.eMid mt.wMid m3.e m3.w
                    match reduceWord51 (pb.pAfter + (m1.e + mt.eMid + m3.e)) fullW with
                    | none => none
                    | some (u, idx) =>
                        let term := polyShiftMulX u (polyScale (npMul pb.coeff mt.coeff) c)
                        some (listAddPolyAt idx.1 term vec)) none = none := by
            intro l; induction l <;> simp [*]
          rw [hnone] at h; cases h
        | some ui =>
          cases ui with
          | mk u idx =>
            rw [hred] at h
            let term := polyShiftMulX u (polyScale (npMul pb.coeff mt.coeff) c)
            have hv0' : (listAddPolyAt idx.1 term v0).length = 51 := by
              rw [listAddPolyAt_length, hv0]
            obtain ⟨hlen1, heval1⟩ := ih (listAddPolyAt idx.1 term v0) v1 hv0' h
            refine ⟨hlen1, ?_⟩
            rw [heval1, evalVec51_addAt idx term v0 hv0]
            have hq_mt :
                (∑ o : Fin pb.pAfter → Fin n,
                  qForm ((evalOpenMon p m1.e m1.w X (o ∘ pb.subst))ᴴ *
                    ((npVal mt.coeff : 𝕜) • evalOpenMon p mt.eMid mt.wMid X (o ∘ pb.subst) +
                     (mts.map fun mt' => (npVal mt'.coeff : 𝕜) •
                       evalOpenMon p mt'.eMid mt'.wMid X (o ∘ pb.subst)).sum) *
                    evalOpenMon p m3.e m3.w X (o ∘ pb.subst)) v) =
                npVal mt.coeff * ((n : ℝ) ^ u * basisQF X v idx) +
                (∑ o : Fin pb.pAfter → Fin n,
                  qForm ((evalOpenMon p m1.e m1.w X (o ∘ pb.subst))ᴴ *
                    (mts.map fun mt' => (npVal mt'.coeff : 𝕜) •
                      evalOpenMon p mt'.eMid mt'.wMid X (o ∘ pb.subst)).sum *
                    evalOpenMon p m3.e m3.w X (o ∘ pb.subst)) v) := by
              have hsplit_o : ∀ o : Fin pb.pAfter → Fin n,
                  qForm ((evalOpenMon p m1.e m1.w X (o ∘ pb.subst))ᴴ *
                    ((npVal mt.coeff : 𝕜) • evalOpenMon p mt.eMid mt.wMid X (o ∘ pb.subst) +
                     (mts.map fun mt' => (npVal mt'.coeff : 𝕜) •
                       evalOpenMon p mt'.eMid mt'.wMid X (o ∘ pb.subst)).sum) *
                    evalOpenMon p m3.e m3.w X (o ∘ pb.subst)) v =
                  npVal mt.coeff * qForm ((evalOpenMon p m1.e m1.w X (o ∘ pb.subst))ᴴ *
                    evalOpenMon p mt.eMid mt.wMid X (o ∘ pb.subst) *
                    evalOpenMon p m3.e m3.w X (o ∘ pb.subst)) v +
                  qForm ((evalOpenMon p m1.e m1.w X (o ∘ pb.subst))ᴴ *
                    (mts.map fun mt' => (npVal mt'.coeff : 𝕜) •
                      evalOpenMon p mt'.eMid mt'.wMid X (o ∘ pb.subst)).sum *
                    evalOpenMon p m3.e m3.w X (o ∘ pb.subst)) v := by
                intro o
                rw [Matrix.mul_add, Matrix.add_mul, qForm_add,
                  Matrix.mul_smul, Matrix.smul_mul, qForm_smul_real]
              simp_rw [hsplit_o, Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1
              rw [sum_qForm_openMon3 hX, qF_of_reduceWord51 hX v _ hred]
            simp only [List.map_cons, List.sum_cons]
            rw [hq_mt]
            dsimp only [term]
            rw [evalPolyNP_shiftMulX, evalPolyNP_scale, npVal_mul]
            ring
    -- Outer fold over `peels`
    have houter : ∀ (ps : List (PeelBranch p)) (v0 v1 : List (List NP)),
        v0.length = 51 →
        ps.foldl (fun accP pb =>
          mids.foldl (fun accM mt =>
            match accM with
            | none => none
            | some vec =>
                let fullW := openMonProd3Word p pb.pAfter pb.subst m1.e m1.w mt.eMid mt.wMid m3.e m3.w
                match reduceWord51 (pb.pAfter + (m1.e + mt.eMid + m3.e)) fullW with
                | none => none
                | some (u, idx) =>
                    let term := polyShiftMulX u (polyScale (npMul pb.coeff mt.coeff) c)
                    some (listAddPolyAt idx.1 term vec)) accP) (some v0) = some v1 →
        v1.length = 51 ∧
        evalVec51 v1 (n : ℝ) (basisQF X v) =
          evalVec51 v0 (n : ℝ) (basisQF X v) +
          evalPolyNP c (n : ℝ) *
            (ps.map fun pb => npVal pb.coeff *
              ∑ o : Fin pb.pAfter → Fin n,
                qForm ((evalOpenMon p m1.e m1.w X (o ∘ pb.subst))ᴴ *
                  (mids.map fun mt => (npVal mt.coeff : 𝕜) •
                    evalOpenMon p mt.eMid mt.wMid X (o ∘ pb.subst)).sum *
                  evalOpenMon p m3.e m3.w X (o ∘ pb.subst)) v).sum := by
      intro ps
      induction ps with
      | nil =>
        intro v0 v1 hv0 h
        cases h; exact ⟨hv0, by simp⟩
      | cons pb pbs ih =>
        intro v0 v1 hv0 h
        simp only [List.foldl_cons] at h
        cases hstep : mids.foldl (fun accM mt =>
            match accM with
            | none => none
            | some vec =>
                let fullW := openMonProd3Word p pb.pAfter pb.subst m1.e m1.w mt.eMid mt.wMid m3.e m3.w
                match reduceWord51 (pb.pAfter + (m1.e + mt.eMid + m3.e)) fullW with
                | none => none
                | some (u, idx) =>
                    let term := polyShiftMulX u (polyScale (npMul pb.coeff mt.coeff) c)
                    some (listAddPolyAt idx.1 term vec)) (some v0) with
        | none =>
          rw [hstep] at h
          have hnoneP : ∀ l : List (PeelBranch p),
              l.foldl (fun accP pb' =>
                mids.foldl (fun accM mt =>
                  match accM with
                  | none => none
                  | some vec =>
                      let fullW := openMonProd3Word p pb'.pAfter pb'.subst m1.e m1.w mt.eMid mt.wMid m3.e m3.w
                      match reduceWord51 (pb'.pAfter + (m1.e + mt.eMid + m3.e)) fullW with
                      | none => none
                      | some (u, idx) =>
                          let term := polyShiftMulX u (polyScale (npMul pb'.coeff mt.coeff) c)
                          some (listAddPolyAt idx.1 term vec)) accP) none = none := by
            intro l; induction l with
            | nil => rfl
            | cons pb' l' ihl =>
              simp only [List.foldl_cons]
              have hm : ∀ ms : List (MidTerm p),
                  ms.foldl (fun accM mt =>
                    match accM with
                    | none => none
                    | some vec =>
                        let fullW := openMonProd3Word p pb'.pAfter pb'.subst m1.e m1.w mt.eMid mt.wMid m3.e m3.w
                        match reduceWord51 (pb'.pAfter + (m1.e + mt.eMid + m3.e)) fullW with
                        | none => none
                        | some (u, idx) =>
                            let term := polyShiftMulX u (polyScale (npMul pb'.coeff mt.coeff) c)
                            some (listAddPolyAt idx.1 term vec)) none = none := by
                intro ms; induction ms <;> simp [*]
              rw [hm, ihl]
          rw [hnoneP] at h; cases h
        | some vmid =>
          rw [hstep] at h
          obtain ⟨hmid_len, hmid_eval⟩ := hinner pb mids v0 vmid hv0 hstep
          obtain ⟨h1_len, h1_eval⟩ := ih vmid v1 hmid_len h
          refine ⟨h1_len, ?_⟩
          simp only [List.map_cons, List.sum_cons]
          rw [h1_eval, hmid_eval]; ring
    exact houter peels vec0 vec1 hlen0 hacc

private lemma accumPairBranches_none {p : ℕ} (m1 m3 : OpenMonDesc p) (c : List NP)
    (peels : List (PeelBranch p)) (mids : List (MidTerm p)) :
    accumPairBranches m1 m3 c peels mids none = none := by
  unfold accumPairBranches
  by_cases hc : isPolyZero c = true
  · simp [hc]
  · have hcf : isPolyZero c = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    induction peels with
    | nil => rfl
    | cons pb ps ihps =>
      simp only [List.foldl_cons]
      have hm : ∀ ms : List (MidTerm p),
          ms.foldl (fun accM mt =>
            match accM with
            | none => none
            | some vec =>
                let fullW := openMonProd3Word p pb.pAfter pb.subst m1.e m1.w mt.eMid mt.wMid m3.e m3.w
                match reduceWord51 (pb.pAfter + (m1.e + mt.eMid + m3.e)) fullW with
                | none => none
                | some (u, idx) =>
                    let term := polyShiftMulX u (polyScale (npMul pb.coeff mt.coeff) c)
                    some (listAddPolyAt idx.1 term vec)) none = none := by
        intro ms; induction ms <;> simp [*]
      rw [hm, ihps]

private lemma foldFin_none {α : Type*} : ∀ (q : ℕ) (f : Fin q → Option α → Option α),
    (∀ j, f j none = none) → foldFin q f none = none := by
  intro q; induction q with
  | zero => intro _ _; rfl
  | succ q ihq => intro f hf; simp only [foldFin, hf (Fin.last q)]; exact ihq _ (fun j => hf j.castSucc)

private lemma accumBlock51_foldB {d n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (m1 : OpenMonDesc p) (peels : List (PeelBranch p)) (mids : List (MidTerm p))
    (v : Fin d → 𝕜) :
    ∀ (m' : ℕ) (mb : Fin m' → OpenMonDesc p) (cb : Fin m' → List NP)
      (v0 v1 : List (List NP)), v0.length = 51 →
      foldFin m' (fun b accB => accumPairBranches m1 (mb b) (cb b) peels mids accB) (some v0) =
        some v1 →
      v1.length = 51 ∧
      evalVec51 v1 (n : ℝ) (basisQF X v) =
        evalVec51 v0 (n : ℝ) (basisQF X v) +
        ∑ b : Fin m', evalPolyNP (cb b) (n : ℝ) *
          (peels.map fun pb => npVal pb.coeff *
            ∑ o : Fin pb.pAfter → Fin n,
              qForm ((evalOpenMon p m1.e m1.w X (o ∘ pb.subst))ᴴ *
                (mids.map fun mt => (npVal mt.coeff : 𝕜) •
                  evalOpenMon p mt.eMid mt.wMid X (o ∘ pb.subst)).sum *
                evalOpenMon p (mb b).e (mb b).w X (o ∘ pb.subst)) v).sum := by
  intro m'
  induction m' with
  | zero => intro _ _ v0 v1 hv0 h; cases h; exact ⟨hv0, by simp⟩
  | succ m' ih =>
    intro mb cb v0 v1 hv0 h
    simp only [foldFin, Fin.sum_univ_castSucc] at h ⊢
    cases hstep : accumPairBranches m1 (mb (Fin.last m')) (cb (Fin.last m')) peels mids (some v0) with
    | none =>
      rw [hstep, foldFin_none m' _ (fun j => accumPairBranches_none _ _ _ _ _)] at h; cases h
    | some vmid =>
      rw [hstep] at h
      obtain ⟨hml, hme⟩ := accumPairBranches_sound hX m1 (mb (Fin.last m'))
        (cb (Fin.last m')) peels mids v0 vmid hv0 hstep v
      obtain ⟨h1l, h1e⟩ := ih (fun b => mb b.castSucc) (fun b => cb b.castSucc) vmid v1 hml h
      refine ⟨h1l, ?_⟩
      rw [h1e, hme]; ring

private lemma vec51AddOpt_none_right (x : Option (List (List NP))) :
    vec51AddOpt x none = none := by
  cases x <;> rfl

private lemma accumBlock51_foldA {d n p m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (mons : Fin m → OpenMonDesc p) (tytPoly : Fin m → Fin m → List NP)
    (peels : List (PeelBranch p)) (mids : List (MidTerm p)) (v : Fin d → 𝕜) :
    ∀ (m' : ℕ) (f : Fin m' → Fin m) (v0 v1 : List (List NP)), v0.length = 51 →
      foldFin m' (fun a accA =>
        let row := foldFin m (fun b accB =>
          accumPairBranches (mons (f a)) (mons b) (tytPoly (f a) b) peels mids accB) (some vec51Zero)
        vec51AddOpt row accA) (some v0) = some v1 →
      v1.length = 51 ∧
      evalVec51 v1 (n : ℝ) (basisQF X v) =
        evalVec51 v0 (n : ℝ) (basisQF X v) +
        ∑ a : Fin m', ∑ b : Fin m, evalPolyNP (tytPoly (f a) b) (n : ℝ) *
          (peels.map fun pb => npVal pb.coeff *
            ∑ o : Fin pb.pAfter → Fin n,
              qForm ((evalOpenMon p (mons (f a)).e (mons (f a)).w X (o ∘ pb.subst))ᴴ *
                (mids.map fun mt => (npVal mt.coeff : 𝕜) •
                  evalOpenMon p mt.eMid mt.wMid X (o ∘ pb.subst)).sum *
                evalOpenMon p (mons b).e (mons b).w X (o ∘ pb.subst)) v).sum := by
  intro m'
  induction m' with
  | zero => intro _ v0 v1 hv0 h; cases h; exact ⟨hv0, by simp⟩
  | succ m' ih =>
    intro f v0 v1 hv0 h
    simp only [foldFin, Fin.sum_univ_castSucc] at h ⊢
    cases hrow : foldFin m (fun b accB =>
        accumPairBranches (mons (f (Fin.last m'))) (mons b) (tytPoly (f (Fin.last m')) b) peels mids accB)
        (some vec51Zero) with
    | none =>
      rw [hrow] at h
      have hnone_row : vec51AddOpt none (some v0) = none := rfl
      rw [hnone_row] at h
      rw [foldFin_none m' _ (fun j => vec51AddOpt_none_right _)] at h
      cases h
    | some vrow =>
      rw [hrow] at h
      simp only [vec51AddOpt] at h
      obtain ⟨hrow_len, hrow_eval⟩ := accumBlock51_foldB hX (mons (f (Fin.last m'))) peels mids v m
        mons (fun b => tytPoly (f (Fin.last m')) b) vec51Zero vrow List.length_replicate hrow
      have hadd_len : (vec51Add vrow v0).length = 51 := vec51Add_length hrow_len hv0
      obtain ⟨h1l, h1e⟩ := ih (fun a => f a.castSucc) (vec51Add vrow v0) v1 hadd_len h
      refine ⟨h1l, ?_⟩
      rw [h1e, evalVec51_add hrow_len hv0, hrow_eval, evalVec51_zero, zero_add]; ring

private lemma matTytEntry_eval {k m : ℕ} (T : Fin k → Fin m → List NP)
    (Y : Fin k → Fin k → List NP) (x : ℝ) (a b : Fin m) :
    evalPolyNP (matTytEntry T Y a b) x =
      ∑ r : Fin k, ∑ s : Fin k,
        evalPolyNP (T r a) x * evalPolyNP (Y r s) x * evalPolyNP (T s b) x := by
  have hfoldL : ∀ (q : ℕ) (f g : Fin q → List NP) (acc : List NP),
      evalPolyNP (foldFin q (fun i a =>
        if isPolyZero (f i) then a else polyAdd (polyMul (f i) (g i)) a) acc) x =
      (∑ i : Fin q, evalPolyNP (f i) x * evalPolyNP (g i) x) + evalPolyNP acc x := by
    intro q; induction q with
    | zero => intro _ _ acc; simp [foldFin]
    | succ q ih =>
      intro f g acc
      simp only [foldFin, Fin.sum_univ_castSucc]
      by_cases hz : isPolyZero (f (Fin.last q)) = true
      · simp only [hz, ↓reduceIte]
        rw [ih, evalPolyNP_eq_zero_of_isPolyZero hz x, zero_mul]; ring
      · have hzf : isPolyZero (f (Fin.last q)) = false := Bool.eq_false_iff.mpr hz
        simp only [hzf, Bool.false_eq_true, ↓reduceIte]
        rw [ih, evalPolyNP_add, evalPolyNP_mul]; ring
  have hfoldR : ∀ (q : ℕ) (f g : Fin q → List NP) (acc : List NP),
      evalPolyNP (foldFin q (fun i a =>
        if isPolyZero (g i) then a else polyAdd (polyMul (f i) (g i)) a) acc) x =
      (∑ i : Fin q, evalPolyNP (f i) x * evalPolyNP (g i) x) + evalPolyNP acc x := by
    intro q; induction q with
    | zero => intro _ _ acc; simp [foldFin]
    | succ q ih =>
      intro f g acc
      simp only [foldFin, Fin.sum_univ_castSucc]
      by_cases hz : isPolyZero (g (Fin.last q)) = true
      · simp only [hz, ↓reduceIte]
        rw [ih, evalPolyNP_eq_zero_of_isPolyZero hz x, mul_zero]; ring
      · have hzf : isPolyZero (g (Fin.last q)) = false := Bool.eq_false_iff.mpr hz
        simp only [hzf, Bool.false_eq_true, ↓reduceIte]
        rw [ih, evalPolyNP_add, evalPolyNP_mul]; ring
  unfold matTytEntry
  rw [hfoldR]
  simp only [evalPolyNP, add_zero]
  trans (∑ s : Fin k, (∑ r : Fin k, evalPolyNP (T r a) x * evalPolyNP (Y r s) x) *
      evalPolyNP (T s b) x)
  · refine Finset.sum_congr rfl fun s _ => ?_
    unfold matTytRow
    rw [hfoldL]; simp [evalPolyNP]
  · simp_rw [Finset.sum_mul]
    exact Finset.sum_comm

lemma accumBlock51_rearrange {n p m : ℕ}
    (ps : List (PeelBranch p))
    (coeffAB : Fin m → Fin m → ℝ)
    (qAB : ∀ pb : PeelBranch p, (Fin pb.pAfter → Fin n) → Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, coeffAB a b *
      (ps.map fun pb => npVal pb.coeff * ∑ o : Fin pb.pAfter → Fin n, qAB pb o a b).sum) =
    (ps.map fun pb => npVal pb.coeff *
      ∑ o : Fin pb.pAfter → Fin n, ∑ a : Fin m, ∑ b : Fin m, coeffAB a b * qAB pb o a b).sum := by
  induction ps with
  | nil => simp
  | cons pb pbs ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [ih]
    congr 1
    symm
    rw [Finset.mul_sum]
    conv_lhs => arg 2; ext o; rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => arg 2; ext o; rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => by ring

lemma accumBlock51_step_o {d n p k m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (mons : Fin m → OpenMonDesc p)
    (T : Fin k → Fin m → List NP)
    (Y : Fin k → Fin k → List NP)
    (H : Matrix (Fin d) (Fin d) 𝕜)
    (o : Fin p → Fin n) (v : Fin d → 𝕜) :
    (∑ a : Fin m, ∑ b : Fin m, evalPolyNP (matTytEntry T Y a b) (n : ℝ) *
      qForm ((evalOpenMon p (mons a).e (mons a).w X o)ᴴ * H *
        evalOpenMon p (mons b).e (mons b).w X o) v) =
    ∑ r : Fin k, ∑ s : Fin k, evalPolyNP (Y r s) (n : ℝ) *
      qForm ((∑ a : Fin m, (evalPolyNP (T r a) (n : ℝ) : 𝕜) •
                evalOpenMon p (mons a).e (mons a).w X o)ᴴ * H *
             (∑ b : Fin m, (evalPolyNP (T s b) (n : ℝ) : 𝕜) •
                evalOpenMon p (mons b).e (mons b).w X o)) v := by
  have hsum_eq :
      (∑ a : Fin m, ∑ b : Fin m, evalPolyNP (matTytEntry T Y a b) (n : ℝ) *
        qForm ((evalOpenMon p (mons a).e (mons a).w X o)ᴴ * H *
          evalOpenMon p (mons b).e (mons b).w X o) v) =
      ∑ a : Fin m, ∑ b : Fin m,
        (∑ r : Fin k, ∑ s : Fin k,
          evalPolyNP (T r a) (n : ℝ) * evalPolyNP (Y r s) (n : ℝ) * evalPolyNP (T s b) (n : ℝ)) *
        qForm ((evalOpenMon p (mons a).e (mons a).w X o)ᴴ * H *
          evalOpenMon p (mons b).e (mons b).w X o) v :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      congrArg (· * _) (matTytEntry_eval T Y (n : ℝ) a b)
  exact hsum_eq.trans (qForm_basis_change H
    (fun a => evalOpenMon p (mons a).e (mons a).w X o)
    (fun r a => evalPolyNP (T r a) (n : ℝ))
    (fun r s => evalPolyNP (Y r s) (n : ℝ)) v).symm

/-- Evaluate a list of middle matrix terms `mids` at open assignment `o`. -/
noncomputable def evalMid {d n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (mids : List (MidTerm p)) (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) (o : Fin p → Fin n) :
    Matrix (Fin d) (Fin d) 𝕜 :=
  (mids.map fun mt => (npVal mt.coeff : 𝕜) • evalOpenMon p mt.eMid mt.wMid X o).sum

lemma accumBlock51_sound {d n p k m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (mons : Fin m → OpenMonDesc p)
    (T : Fin k → Fin m → List NP)
    (Y : Fin k → Fin k → List NP)
    (peels : List (PeelBranch p))
    (mids : List (MidTerm p))
    (vec : List (List NP))
    (hacc : accumBlock51 mons T Y peels mids = some vec)
    (v : Fin d → 𝕜) :
    vec.length = 51 ∧
    evalVec51 vec (n : ℝ) (basisQF X v) =
      (peels.map fun pb => npVal pb.coeff *
        ∑ o : Fin pb.pAfter → Fin n,
          ∑ r : Fin k, ∑ s : Fin k,
            evalPolyNP (Y r s) (n : ℝ) *
            qForm ((∑ a : Fin m, (evalPolyNP (T r a) (n : ℝ) : 𝕜) •
                      evalOpenMon p (mons a).e (mons a).w X (o ∘ pb.subst))ᴴ *
                   evalMid mids X (o ∘ pb.subst) *
                   (∑ b : Fin m, (evalPolyNP (T s b) (n : ℝ) : 𝕜) •
                      evalOpenMon p (mons b).e (mons b).w X (o ∘ pb.subst))) v).sum := by
  have hv0_len : vec51Zero.length = 51 := List.length_replicate
  obtain ⟨hlen, heval⟩ :=
    accumBlock51_foldA hX mons (matTytEntry T Y) peels mids v m (fun a => a) vec51Zero vec hv0_len hacc
  refine ⟨hlen, ?_⟩
  rw [heval, evalVec51_zero, zero_add]
  change (∑ a : Fin m, ∑ b : Fin m, evalPolyNP (matTytEntry T Y a b) (n : ℝ) *
    (peels.map fun pb => npVal pb.coeff * ∑ o : Fin pb.pAfter → Fin n,
      qForm ((evalOpenMon p (mons a).e (mons a).w X (o ∘ pb.subst))ᴴ *
        evalMid mids X (o ∘ pb.subst) *
        evalOpenMon p (mons b).e (mons b).w X (o ∘ pb.subst)) v).sum) = _
  refine (accumBlock51_rearrange peels
    (fun a b => evalPolyNP (matTytEntry T Y a b) (n : ℝ))
    (fun pb o a b =>
      qForm ((evalOpenMon p (mons a).e (mons a).w X (o ∘ pb.subst))ᴴ *
        evalMid mids X (o ∘ pb.subst) *
        evalOpenMon p (mons b).e (mons b).w X (o ∘ pb.subst)) v)).trans ?_
  refine congrArg List.sum (List.map_congr_left fun pb _ => ?_)
  refine congrArg (npVal pb.coeff * ·) (Finset.sum_congr rfl fun o _ => ?_)
  exact accumBlock51_step_o X mons T Y (evalMid mids X (o ∘ pb.subst)) (o ∘ pb.subst) v

/-! ## 4. Exact 51-Bucket Expansions of `distinctWordSum 4` & `distinctWordSum 5` -/

/-- One peeling step on a list of `(coeff, w)` terms with `k + 1` injective vars & `r` free vars. -/
def peelMixStep (k r : ℕ) (terms : List (NP × List (Fin (k + 1) ⊕ Fin r))) :
    List (NP × List (Fin k ⊕ Fin (r + 1))) × List (NP × List (Fin k ⊕ Fin r)) :=
  (terms.map fun (c, w) => (c, w.map freeLast),
   terms.flatMap fun (c, w) =>
     foldFin k (fun j acc => (npNeg c, w.map (mergeLast j)) :: acc) [])

/-- Recursive peeling from `mixSum k r` down to `freeSum` (returns `Option (List (List NP))`). -/
def mixToVec51 : (k r : ℕ) → List (NP × List (Fin k ⊕ Fin r)) → Option (List (List NP)) →
    Option (List (List NP))
  | 0, r, terms, acc =>
      terms.foldl (fun accT (c, w) =>
        match accT with
        | none => none
        | some vec =>
            match reduceWord51 r (w.map (Sum.elim Fin.elim0 id)) with
            | none => none
            | some (u, idx) => some (listAddPolyAt idx.1 (polyShiftMulX u [c]) vec)) acc
  | k + 1, r, terms, acc =>
      let (freeTerms, mergeTerms) := peelMixStep k r terms
      mixToVec51 k r mergeTerms (mixToVec51 k (r + 1) freeTerms acc)

def distinctWordVec51 (m : ℕ) : Option (List (List NP)) :=
  mixToVec51 m 0 [((1, 0), List.ofFn (fun i : Fin m => Sum.inl i))] (some vec51Zero)

lemma mixToVec51_none : ∀ (k r : ℕ) (terms : List (NP × List (Fin k ⊕ Fin r))),
    mixToVec51 k r terms none = none := by
  intro k
  induction k with
  | zero =>
    intro r terms
    simp only [mixToVec51]
    induction terms <;> simp [*]
  | succ k ih =>
    intro r terms
    simp only [mixToVec51]
    rw [ih (r + 1), ih r]

lemma mixToVec51_sound {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (v : Fin d → 𝕜) :
    ∀ (k r : ℕ) (terms : List (NP × List (Fin k ⊕ Fin r))) (v0 v1 : List (List NP)),
      v0.length = 51 →
      mixToVec51 k r terms (some v0) = some v1 →
      v1.length = 51 ∧
      evalVec51 v1 (n : ℝ) (basisQF X v) =
        evalVec51 v0 (n : ℝ) (basisQF X v) +
        (terms.map fun (c, w) => npVal c * qForm (mixSum k r w X) v).sum := by
  intro k
  induction k with
  | zero =>
    intro r terms
    induction terms with
    | nil => intro v0 v1 hv0 h; cases h; exact ⟨hv0, by simp⟩
    | cons cw rest ih =>
      cases cw with
      | mk c w =>
        intro v0 v1 hv0 h
        simp only [mixToVec51, List.foldl_cons] at h
        cases hred : reduceWord51 r (w.map (Sum.elim Fin.elim0 id)) with
        | none =>
          rw [hred] at h
          have hnone := mixToVec51_none 0 r rest
          simp only [mixToVec51] at hnone
          rw [hnone] at h; cases h
        | some ui =>
          cases ui with
          | mk u idx =>
            rw [hred] at h
            have hv0' : (listAddPolyAt idx.1 (polyShiftMulX u [c]) v0).length = 51 := by
              rw [listAddPolyAt_length, hv0]
            obtain ⟨h1l, h1e⟩ := ih _ v1 hv0' h
            refine ⟨h1l, ?_⟩
            simp only [List.map_cons, List.sum_cons]
            rw [h1e, evalVec51_addAt idx _ v0 hv0, evalPolyNP_shiftMulX]
            simp only [evalPolyNP, mul_zero, add_zero]
            rw [mixSum_zero]
            have hq := qF_of_reduceWord51 hX v (w.map (Sum.elim Fin.elim0 id)) hred
            unfold qF at hq
            rw [hq]; ring
  | succ k ih =>
    intro r terms v0 v1 hv0 h
    simp only [mixToVec51] at h
    cases h1 : mixToVec51 k (r + 1) (peelMixStep k r terms).1 (some v0) with
    | none =>
      rw [h1, mixToVec51_none] at h; cases h
    | some vmid =>
      rw [h1] at h
      obtain ⟨hml, hme⟩ := ih (r + 1) (peelMixStep k r terms).1 v0 vmid hv0 h1
      obtain ⟨h1l, h1e⟩ := ih r (peelMixStep k r terms).2 vmid v1 hml h
      refine ⟨h1l, ?_⟩
      rw [h1e, hme]
      -- Show sum of `peelMixStep` equals sum of `terms` via `mixSum_succ`!
      have hpeel_eq :
          ((peelMixStep k r terms).1.map fun (c, w) => npVal c * qForm (mixSum k (r + 1) w X) v).sum +
          ((peelMixStep k r terms).2.map fun (c, w) => npVal c * qForm (mixSum k r w X) v).sum =
          (terms.map fun (c, w) => npVal c * qForm (mixSum (k + 1) r w X) v).sum := by
        clear h h1 hme h1e hml h1l hv0 vmid v0 v1
        induction terms with
        | nil => simp [peelMixStep]
        | cons cw rest ihT =>
          cases cw with
          | mk c w =>
            simp only [peelMixStep, List.map_cons, List.flatMap_cons, List.map_append,
              List.sum_cons, List.sum_append] at ihT ⊢
            have hmerge : ∀ (q : ℕ) (f : Fin q → List (Fin k ⊕ Fin r))
                (acc : List (NP × List (Fin k ⊕ Fin r))),
                ((foldFin q (fun j a => (npNeg c, f j) :: a) acc).map
                  fun (c', w') => npVal c' * qForm (mixSum k r w' X) v).sum =
                -(npVal c * ∑ j : Fin q, qForm (mixSum k r (f j) X) v) +
                (acc.map fun (c', w') => npVal c' * qForm (mixSum k r w' X) v).sum := by
              intro q; induction q with
              | zero => intro _ acc; simp [foldFin]
              | succ q ihq =>
                intro f acc
                simp only [foldFin, Fin.sum_univ_castSucc]
                rw [ihq (fun j => f j.castSucc)]
                simp only [List.map_cons, List.sum_cons, npVal_neg]
                ring
            rw [hmerge k (fun j => w.map (mergeLast j)) []]
            simp only [List.map_nil, List.sum_nil, add_zero]
            rw [mixSum_succ, qForm_sub, qForm_sum]
            linarith
      linarith

lemma distinctWordVec51_sound {d n m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (v : Fin d → 𝕜) {vec : List (List NP)}
    (h : distinctWordVec51 m = some vec) :
    vec.length = 51 ∧ evalVec51 vec (n : ℝ) (basisQF X v) = qForm (distinctWordSum m X) v := by
  unfold distinctWordVec51 at h
  obtain ⟨hl, he⟩ := mixToVec51_sound hX v m 0
    [((1, 0), List.ofFn (fun i : Fin m => Sum.inl i))] vec51Zero vec (by simp [vec51Zero]) h
  refine ⟨hl, ?_⟩
  rw [he, evalVec51_zero, zero_add]
  simp only [List.map_singleton, List.sum_singleton, ← distinctWordSum_eq_mixSum]
  unfold npVal; simp

/-! ## 5. Exact 12-Block Wedderburn Specification & Master Certificate Theorems -/

abbrev O0 {p : ℕ} (h : 0 < p := by omega) : Fin p ⊕ Fin e := Sum.inl ⟨0, h⟩
abbrev O1 {p : ℕ} (h : 1 < p := by omega) : Fin p ⊕ Fin e := Sum.inl ⟨1, h⟩
abbrev O2 {p : ℕ} (h : 2 < p := by omega) : Fin p ⊕ Fin e := Sum.inl ⟨2, h⟩
abbrev E0 {p e : ℕ} (h : 0 < e := by omega) : Fin p ⊕ Fin e := Sum.inr ⟨0, h⟩
abbrev E1 {p e : ℕ} (h : 1 < e := by omega) : Fin p ⊕ Fin e := Sum.inr ⟨1, h⟩

-- Primitive monomial descriptors for all 8 block shapes (G0/GB share 4, GA has 4)
def monSnB0 : Fin 4 → OpenMonDesc 0
  | ⟨0, _⟩ => ⟨0, []⟩
  | ⟨1, _⟩ => ⟨1, [Sum.inr 0]⟩
  | ⟨2, _⟩ => ⟨1, [Sum.inr 0, Sum.inr 0]⟩
  | ⟨3, _⟩ => ⟨2, [Sum.inr 0, Sum.inr 1]⟩

def monSnB1 : Fin 7 → OpenMonDesc 1
  | ⟨0, _⟩ => ⟨0, [Sum.inl 0]⟩
  | ⟨1, _⟩ => ⟨0, [Sum.inl 0, Sum.inl 0]⟩
  | ⟨2, _⟩ => ⟨1, [Sum.inl 0, Sum.inr 0]⟩
  | ⟨3, _⟩ => ⟨1, [Sum.inr 0, Sum.inl 0]⟩
  | ⟨4, _⟩ => ⟨1, [Sum.inr 0]⟩
  | ⟨5, _⟩ => ⟨1, [Sum.inr 0, Sum.inr 0]⟩
  | ⟨6, _⟩ => ⟨2, [Sum.inr 0, Sum.inr 1]⟩

def monSnB2 : Fin 10 → OpenMonDesc 2
  | ⟨0, _⟩ => ⟨0, [Sum.inl 0, Sum.inl 1]⟩
  | ⟨1, _⟩ => ⟨0, [Sum.inl 1, Sum.inl 0]⟩
  | ⟨2, _⟩ => ⟨1, [Sum.inl 0, Sum.inr 0]⟩
  | ⟨3, _⟩ => ⟨1, [Sum.inr 0, Sum.inl 0]⟩
  | ⟨4, _⟩ => ⟨0, [Sum.inl 0, Sum.inl 0]⟩
  | ⟨5, _⟩ => ⟨1, [Sum.inl 1, Sum.inr 0]⟩
  | ⟨6, _⟩ => ⟨1, [Sum.inr 0, Sum.inl 1]⟩
  | ⟨7, _⟩ => ⟨0, [Sum.inl 1, Sum.inl 1]⟩
  | ⟨8, _⟩ => ⟨2, [Sum.inr 0, Sum.inr 1]⟩
  | ⟨9, _⟩ => ⟨1, [Sum.inr 0, Sum.inr 0]⟩

def monSnB3 : Fin 6 → OpenMonDesc 2
  | ⟨0, _⟩ => ⟨0, [Sum.inl 0, Sum.inl 1]⟩
  | ⟨1, _⟩ => ⟨0, [Sum.inl 1, Sum.inl 0]⟩
  | ⟨2, _⟩ => ⟨1, [Sum.inl 0, Sum.inr 0]⟩
  | ⟨3, _⟩ => ⟨1, [Sum.inr 0, Sum.inl 0]⟩
  | ⟨4, _⟩ => ⟨1, [Sum.inl 1, Sum.inr 0]⟩
  | ⟨5, _⟩ => ⟨1, [Sum.inr 0, Sum.inl 1]⟩

def monGaB0 : Fin 8 → OpenMonDesc 1
  | ⟨0, _⟩ => ⟨0, []⟩
  | ⟨1, _⟩ => ⟨0, [Sum.inl 0]⟩
  | ⟨2, _⟩ => ⟨0, [Sum.inl 0, Sum.inl 0]⟩
  | ⟨3, _⟩ => ⟨1, [Sum.inr 0]⟩
  | ⟨4, _⟩ => ⟨1, [Sum.inr 0, Sum.inr 0]⟩
  | ⟨5, _⟩ => ⟨1, [Sum.inl 0, Sum.inr 0]⟩
  | ⟨6, _⟩ => ⟨1, [Sum.inr 0, Sum.inl 0]⟩
  | ⟨7, _⟩ => ⟨2, [Sum.inr 0, Sum.inr 1]⟩

def monGaB1 : Fin 13 → OpenMonDesc 2
  | ⟨0, _⟩  => ⟨0, [Sum.inl 1]⟩
  | ⟨1, _⟩  => ⟨1, [Sum.inr 0]⟩
  | ⟨2, _⟩  => ⟨0, [Sum.inl 0]⟩
  | ⟨3, _⟩  => ⟨0, [Sum.inl 1, Sum.inl 1]⟩
  | ⟨4, _⟩  => ⟨1, [Sum.inr 0, Sum.inr 0]⟩
  | ⟨5, _⟩  => ⟨0, [Sum.inl 0, Sum.inl 0]⟩
  | ⟨6, _⟩  => ⟨0, [Sum.inl 0, Sum.inl 1]⟩
  | ⟨7, _⟩  => ⟨1, [Sum.inl 0, Sum.inr 0]⟩
  | ⟨8, _⟩  => ⟨0, [Sum.inl 1, Sum.inl 0]⟩
  | ⟨9, _⟩  => ⟨1, [Sum.inr 0, Sum.inl 0]⟩
  | ⟨10, _⟩ => ⟨1, [Sum.inl 1, Sum.inr 0]⟩
  | ⟨11, _⟩ => ⟨1, [Sum.inr 0, Sum.inl 1]⟩
  | ⟨12, _⟩ => ⟨2, [Sum.inr 0, Sum.inr 1]⟩

def monGaB2 : Fin 17 → OpenMonDesc 3
  | ⟨0, _⟩  => ⟨0, [Sum.inl 1, Sum.inl 2]⟩
  | ⟨1, _⟩  => ⟨0, [Sum.inl 2, Sum.inl 1]⟩
  | ⟨2, _⟩  => ⟨1, [Sum.inl 1, Sum.inr 0]⟩
  | ⟨3, _⟩  => ⟨1, [Sum.inr 0, Sum.inl 1]⟩
  | ⟨4, _⟩  => ⟨0, [Sum.inl 1, Sum.inl 0]⟩
  | ⟨5, _⟩  => ⟨0, [Sum.inl 0, Sum.inl 1]⟩
  | ⟨6, _⟩  => ⟨0, [Sum.inl 1, Sum.inl 1]⟩
  | ⟨7, _⟩  => ⟨1, [Sum.inl 2, Sum.inr 0]⟩
  | ⟨8, _⟩  => ⟨1, [Sum.inr 0, Sum.inl 2]⟩
  | ⟨9, _⟩  => ⟨0, [Sum.inl 2, Sum.inl 0]⟩
  | ⟨10, _⟩ => ⟨0, [Sum.inl 0, Sum.inl 2]⟩
  | ⟨11, _⟩ => ⟨0, [Sum.inl 2, Sum.inl 2]⟩
  | ⟨12, _⟩ => ⟨2, [Sum.inr 0, Sum.inr 1]⟩
  | ⟨13, _⟩ => ⟨1, [Sum.inl 0, Sum.inr 0]⟩
  | ⟨14, _⟩ => ⟨1, [Sum.inr 0, Sum.inl 0]⟩
  | ⟨15, _⟩ => ⟨1, [Sum.inr 0, Sum.inr 0]⟩
  | _       => ⟨0, [Sum.inl 0, Sum.inl 0]⟩

def monGaB3 : Fin 10 → OpenMonDesc 3
  | ⟨0, _⟩ => ⟨0, [Sum.inl 1, Sum.inl 2]⟩
  | ⟨1, _⟩ => ⟨0, [Sum.inl 2, Sum.inl 1]⟩
  | ⟨2, _⟩ => ⟨1, [Sum.inl 1, Sum.inr 0]⟩
  | ⟨3, _⟩ => ⟨1, [Sum.inr 0, Sum.inl 1]⟩
  | ⟨4, _⟩ => ⟨0, [Sum.inl 1, Sum.inl 0]⟩
  | ⟨5, _⟩ => ⟨0, [Sum.inl 0, Sum.inl 1]⟩
  | ⟨6, _⟩ => ⟨1, [Sum.inl 2, Sum.inr 0]⟩
  | ⟨7, _⟩ => ⟨1, [Sum.inr 0, Sum.inl 2]⟩
  | ⟨8, _⟩ => ⟨0, [Sum.inl 2, Sum.inl 0]⟩
  | ⟨9, _⟩ => ⟨0, [Sum.inl 0, Sum.inl 2]⟩

-- Basis-change polynomial matrices T_poly (all small degree <= 2 integer polynomials in n!)
def p0 : List NP := []
def pC (a b : Nat) : List NP := [(a, b)]
def pN : List NP := [(0, 0), (1, 0)]
def pN2 : List NP := [(0, 0), (0, 0), (1, 0)]
def pNm1 : List NP := [(0, 1), (1, 0)]             -- n - 1
def pNm2 : List NP := [(0, 2), (1, 0)]             -- n - 2
def p2N : List NP := [(0, 0), (2, 0)]              -- 2n
def p2Nm1 : List NP := [(0, 2), (2, 0)]            -- 2(n - 1)
def p2Nm2 : List NP := [(0, 4), (2, 0)]            -- 2(n - 2)
def pNm1Nm2 : List NP := [(2, 0), (0, 3), (1, 0)]  -- (n - 1)(n - 2) = n^2 - 3n + 2
def pNm2Nm3 : List NP := [(6, 0), (0, 5), (1, 0)]  -- (n - 2)(n - 3) = n^2 - 5n + 6
def pNNm1 : List NP := [(0, 0), (0, 1), (1, 0)]    -- n(n - 1) = n^2 - n

def TSnB0 : Fin 4 → Fin 4 → List NP
  | ⟨0, _⟩, ⟨0, _⟩ => pN
  | ⟨1, _⟩, ⟨0, _⟩ => polyNeg pN
  | ⟨1, _⟩, ⟨1, _⟩ => pN
  | ⟨2, _⟩, ⟨0, _⟩ => pC 0 1
  | ⟨2, _⟩, ⟨2, _⟩ => pN
  | ⟨3, _⟩, ⟨0, _⟩ => polyNeg pNm1
  | ⟨3, _⟩, ⟨2, _⟩ => polyNeg pN
  | ⟨3, _⟩, ⟨3, _⟩ => pN
  | _, _ => p0

def TSnB1 : Fin 4 → Fin 7 → List NP
  | ⟨0, _⟩, ⟨0, _⟩ => p2N
  | ⟨0, _⟩, ⟨4, _⟩ => pC 0 2
  | ⟨1, _⟩, ⟨1, _⟩ => p2N
  | ⟨1, _⟩, ⟨5, _⟩ => pC 0 2
  | ⟨2, _⟩, ⟨1, _⟩ => polyNeg p2N
  | ⟨2, _⟩, ⟨2, _⟩ => pN
  | ⟨2, _⟩, ⟨3, _⟩ => pN
  | ⟨2, _⟩, ⟨5, _⟩ => pC 2 0
  | ⟨2, _⟩, ⟨6, _⟩ => pC 0 2
  | ⟨3, _⟩, ⟨2, _⟩ => pN
  | ⟨3, _⟩, ⟨3, _⟩ => polyNeg pN
  | _, _ => p0

def TSnB2 : Fin 1 → Fin 10 → List NP
  | ⟨0, _⟩, ⟨0, _⟩ => pNm1Nm2
  | ⟨0, _⟩, ⟨1, _⟩ => pNm1Nm2
  | ⟨0, _⟩, ⟨2, _⟩ => polyNeg pNm1
  | ⟨0, _⟩, ⟨3, _⟩ => polyNeg pNm1
  | ⟨0, _⟩, ⟨4, _⟩ => p2Nm1
  | ⟨0, _⟩, ⟨5, _⟩ => polyNeg pNm1
  | ⟨0, _⟩, ⟨6, _⟩ => polyNeg pNm1
  | ⟨0, _⟩, ⟨7, _⟩ => p2Nm1
  | ⟨0, _⟩, ⟨8, _⟩ => pC 2 0
  | ⟨0, _⟩, ⟨9, _⟩ => pC 0 2

def TSnB3 : Fin 1 → Fin 6 → List NP
  | ⟨0, _⟩, ⟨0, _⟩ => pN
  | ⟨0, _⟩, ⟨1, _⟩ => polyNeg pN
  | ⟨0, _⟩, ⟨2, _⟩ => pC 0 1
  | ⟨0, _⟩, ⟨3, _⟩ => pC 1 0
  | ⟨0, _⟩, ⟨4, _⟩ => pC 1 0
  | ⟨0, _⟩, ⟨5, _⟩ => pC 0 1

def TGaB0 : Fin 8 → Fin 8 → List NP
  | ⟨0, _⟩, ⟨0, _⟩ => pN2
  | ⟨1, _⟩, ⟨0, _⟩ => polyNeg pN
  | ⟨1, _⟩, ⟨1, _⟩ => pN2
  | ⟨2, _⟩, ⟨0, _⟩ => pC 0 1
  | ⟨2, _⟩, ⟨2, _⟩ => pN2
  | ⟨3, _⟩, ⟨0, _⟩ => polyNeg pNNm1
  | ⟨3, _⟩, ⟨1, _⟩ => polyNeg pN2
  | ⟨3, _⟩, ⟨3, _⟩ => pN2
  | ⟨4, _⟩, ⟨0, _⟩ => polyNeg pNm1
  | ⟨4, _⟩, ⟨2, _⟩ => polyNeg pN2
  | ⟨4, _⟩, ⟨4, _⟩ => pN2
  | ⟨5, _⟩, ⟨0, _⟩ => polyNeg pNm1
  | ⟨5, _⟩, ⟨2, _⟩ => polyNeg pN2
  | ⟨5, _⟩, ⟨5, _⟩ => pN2
  | ⟨6, _⟩, ⟨0, _⟩ => polyNeg pNm1
  | ⟨6, _⟩, ⟨2, _⟩ => polyNeg pN2
  | ⟨6, _⟩, ⟨6, _⟩ => pN2
  | ⟨7, _⟩, ⟨0, _⟩ => polyNeg pNm1Nm2
  | ⟨7, _⟩, ⟨2, _⟩ => [(0, 0), (0, 0), (2, 0)]
  | ⟨7, _⟩, ⟨4, _⟩ => polyNeg pN2
  | ⟨7, _⟩, ⟨5, _⟩ => polyNeg pN2
  | ⟨7, _⟩, ⟨6, _⟩ => polyNeg pN2
  | ⟨7, _⟩, ⟨7, _⟩ => pN2
  | _, _ => p0

def TGaB1 : Fin 6 → Fin 13 → List NP
  | ⟨0, _⟩, ⟨0, _⟩  => p2Nm1
  | ⟨0, _⟩, ⟨1, _⟩  => pC 0 2
  | ⟨0, _⟩, ⟨2, _⟩  => pC 2 0
  | ⟨1, _⟩, ⟨3, _⟩  => p2Nm1
  | ⟨1, _⟩, ⟨4, _⟩  => pC 0 2
  | ⟨1, _⟩, ⟨5, _⟩  => pC 2 0
  | ⟨2, _⟩, ⟨5, _⟩  => pC 2 0
  | ⟨2, _⟩, ⟨6, _⟩  => p2Nm1
  | ⟨2, _⟩, ⟨7, _⟩  => pC 0 2
  | ⟨3, _⟩, ⟨5, _⟩  => pC 2 0
  | ⟨3, _⟩, ⟨8, _⟩  => p2Nm1
  | ⟨3, _⟩, ⟨9, _⟩  => pC 0 2
  | ⟨4, _⟩, ⟨3, _⟩  => polyNeg p2Nm1
  | ⟨4, _⟩, ⟨4, _⟩  => pC 2 0
  | ⟨4, _⟩, ⟨5, _⟩  => pC 0 4
  | ⟨4, _⟩, ⟨6, _⟩  => polyNeg pNm1
  | ⟨4, _⟩, ⟨7, _⟩  => pC 2 0
  | ⟨4, _⟩, ⟨8, _⟩  => polyNeg pNm1
  | ⟨4, _⟩, ⟨9, _⟩  => pC 2 0
  | ⟨4, _⟩, ⟨10, _⟩ => pNm1
  | ⟨4, _⟩, ⟨11, _⟩ => pNm1
  | ⟨4, _⟩, ⟨12, _⟩ => pC 0 2
  | ⟨5, _⟩, ⟨6, _⟩  => pNm1
  | ⟨5, _⟩, ⟨8, _⟩  => polyNeg pNm1
  | ⟨5, _⟩, ⟨10, _⟩ => pNm1
  | ⟨5, _⟩, ⟨11, _⟩ => polyNeg pNm1
  | _, _ => p0

def TGaB2 : Fin 1 → Fin 17 → List NP
  | ⟨0, _⟩, ⟨0, _⟩  => pNm2Nm3
  | ⟨0, _⟩, ⟨1, _⟩  => pNm2Nm3
  | ⟨0, _⟩, ⟨2, _⟩  => polyNeg pNm2
  | ⟨0, _⟩, ⟨3, _⟩  => polyNeg pNm2
  | ⟨0, _⟩, ⟨4, _⟩  => pNm2
  | ⟨0, _⟩, ⟨5, _⟩  => pNm2
  | ⟨0, _⟩, ⟨6, _⟩  => p2Nm2
  | ⟨0, _⟩, ⟨7, _⟩  => polyNeg pNm2
  | ⟨0, _⟩, ⟨8, _⟩  => polyNeg pNm2
  | ⟨0, _⟩, ⟨9, _⟩  => pNm2
  | ⟨0, _⟩, ⟨10, _⟩ => pNm2
  | ⟨0, _⟩, ⟨11, _⟩ => p2Nm2
  | ⟨0, _⟩, ⟨12, _⟩ => pC 2 0
  | ⟨0, _⟩, ⟨13, _⟩ => pC 0 2
  | ⟨0, _⟩, ⟨14, _⟩ => pC 0 2
  | ⟨0, _⟩, ⟨15, _⟩ => pC 0 2
  | _, _            => pC 4 0

def TGaB3 : Fin 1 → Fin 10 → List NP
  | ⟨0, _⟩, ⟨0, _⟩ => pNm1
  | ⟨0, _⟩, ⟨1, _⟩ => polyNeg pNm1
  | ⟨0, _⟩, ⟨2, _⟩ => pC 0 1
  | ⟨0, _⟩, ⟨3, _⟩ => pC 1 0
  | ⟨0, _⟩, ⟨4, _⟩ => pC 1 0
  | ⟨0, _⟩, ⟨5, _⟩ => pC 0 1
  | ⟨0, _⟩, ⟨6, _⟩ => pC 1 0
  | ⟨0, _⟩, ⟨7, _⟩ => pC 0 1
  | ⟨0, _⟩, ⟨8, _⟩ => pC 0 1
  | ⟨0, _⟩, ⟨9, _⟩ => pC 1 0

-- Peeling branch lists
def peel0 : List (PeelBranch 0) := [⟨(1, 0), 0, id⟩]
def peel1 : List (PeelBranch 1) := [⟨(1, 0), 1, id⟩]
def peel2Free : List (PeelBranch 2) := [⟨(1, 0), 2, id⟩]
def peel2Dist : List (PeelBranch 2) := [⟨(1, 0), 2, id⟩, ⟨(0, 1), 1, fun _ => 0⟩]
def peel3Dist : List (PeelBranch 3) :=
  [⟨(1, 0), 3, id⟩,
   ⟨(0, 1), 2, fun i => if i.1 = 2 then 1 else 0⟩,
   ⟨(0, 1), 2, fun i => if i.1 = 1 then 1 else 0⟩,
   ⟨(0, 1), 2, fun i => if i.1 = 0 then 0 else 1⟩,
   ⟨(2, 0), 1, fun _ => 0⟩]

-- Middle matrix term lists
def midOne (p : ℕ) : List (MidTerm p) := [⟨(1, 0), 0, []⟩]
def midB (p : ℕ) : List (MidTerm p) := [⟨(1, 0), 0, []⟩, ⟨(0, 1), 1, [Sum.inr 0]⟩]
def midXi0 (p : ℕ) (h : 0 < p := by omega) : List (MidTerm p) := [⟨(1, 0), 0, [Sum.inl ⟨0, h⟩]⟩]

-- Block multipliers `LCM / den_T^2` where `LCM = 4 n^4 (n-1)^2 (n-2)^2 (n-3)^2`
def pSq (p : List NP) : List NP := polyMul p p
def pNm3 : List NP := [(0, 3), (1, 0)]
def pNm4 : List NP := [(0, 4), (1, 0)]
def pN4 : List NP := [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]

def multSnB0 : List NP := polyScale (4, 0) (polyMul pN2 (polyMul (pSq pNm1) (polyMul (pSq pNm2) (pSq pNm3))))
def multSnB1 : List NP := polyMul pN2 (polyMul (pSq pNm1) (polyMul (pSq pNm2) (pSq pNm3)))
def multSnB2 : List NP := polyMul pN4 (pSq pNm3)
def multSnB3 : List NP := multSnB1
def multGaB0 : List NP := polyScale (4, 0) (polyMul (pSq pNm1) (polyMul (pSq pNm2) (pSq pNm3)))
def multGaB1 : List NP := polyMul pN4 (polyMul (pSq pNm2) (pSq pNm3))
def multGaB2 : List NP := polyMul pN4 (pSq pNm1)
def multGaB3 : List NP := multGaB1
def polyLCM : List NP := polyScale (4, 0) (polyMul pN4 (polyMul (pSq pNm1) (polyMul (pSq pNm2) (pSq pNm3))))

/-- All 12 block polynomial matrices for a single all-`n` certificate. -/
structure CertBlocks where
  G0_b0 : Fin 4 → Fin 4 → List NP
  G0_b1 : Fin 4 → Fin 4 → List NP
  G0_b2 : Fin 1 → Fin 1 → List NP
  G0_b3 : Fin 1 → Fin 1 → List NP
  GA_b0 : Fin 8 → Fin 8 → List NP
  GA_b1 : Fin 6 → Fin 6 → List NP
  GA_b2 : Fin 1 → Fin 1 → List NP
  GA_b3 : Fin 1 → Fin 1 → List NP
  GB_b0 : Fin 4 → Fin 4 → List NP
  GB_b1 : Fin 4 → Fin 4 → List NP
  GB_b2 : Fin 1 → Fin 1 → List NP
  GB_b3 : Fin 1 → Fin 1 → List NP

def vec51Eq : List (List NP) → List (List NP) → Bool
  | [], [] => true
  | p :: ps, q :: qs => polyEq p q && vec51Eq ps qs
  | _, _ => false

def vec51EqOpt (o : Option (List (List NP))) (c : List (List NP)) : Bool :=
  match o with
  | some v => vec51Eq v c
  | none => false

lemma evalVec51_eq_of_vec51Eq {a b : List (List NP)} (ha : a.length = 51) (hb : b.length = 51)
    (heq : vec51Eq a b = true) (x : ℝ) (F : Fin 51 → ℝ) :
    evalVec51 a x F = evalVec51 b x F := by
  have hget : ∀ (j : Nat) (l1 l2 : List (List NP)), j < l1.length → l1.length = l2.length →
      vec51Eq l1 l2 = true → evalPolyNP (listGetPoly j l1) x = evalPolyNP (listGetPoly j l2) x := by
    intro j l1
    induction l1 generalizing j with
    | nil => intro _ hj; simp at hj
    | cons p ps ih =>
      intro l2 hj hl h
      cases l2 with
      | nil => simp at hl
      | cons q qs =>
        simp only [vec51Eq, Bool.and_eq_true] at h
        cases j with
        | zero => exact evalPolyNP_eq_of_polyEq h.1 x
        | succ j => exact ih j qs (Nat.lt_of_succ_lt_succ hj) (Nat.succ.inj hl) h.2
  unfold evalVec51
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [hget idx.1 a b (by omega) (by rw [ha, hb]) heq]

/-- Unit `1×1` matrix `[[1]]` for precomputing universal `1×1` Wedderburn block expansions once! -/
def oneMat1 : Fin 1 → Fin 1 → List NP := fun _ _ => [(1, 0)]

lemma block_1x1_const_sound {d n p m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (mons : Fin m → OpenMonDesc p) (T : Fin 1 → Fin m → List NP)
    (Y : Fin 1 → Fin 1 → List NP) (peels : List (PeelBranch p)) (mids : List (MidTerm p))
    (constVec : List (List NP)) (hclen : constVec.length = 51)
    (hok : vec51EqOpt (accumBlock51 mons T oneMat1 peels mids) constVec = true)
    (v : Fin d → 𝕜) :
    (vec51ScalePoly (Y 0 0) constVec).length = 51 ∧
    evalVec51 (vec51ScalePoly (Y 0 0) constVec) (n : ℝ) (basisQF X v) =
      (peels.map fun pb => npVal pb.coeff *
        ∑ o : Fin pb.pAfter → Fin n,
          ∑ r : Fin 1, ∑ s : Fin 1,
            evalPolyNP (Y r s) (n : ℝ) *
            qForm ((∑ a : Fin m, (evalPolyNP (T r a) (n : ℝ) : 𝕜) •
                      evalOpenMon p (mons a).e (mons a).w X (o ∘ pb.subst))ᴴ *
                   evalMid mids X (o ∘ pb.subst) *
                   (∑ b : Fin m, (evalPolyNP (T s b) (n : ℝ) : 𝕜) •
                      evalOpenMon p (mons b).e (mons b).w X (o ∘ pb.subst))) v).sum := by
  unfold vec51EqOpt at hok
  cases hraw : accumBlock51 mons T oneMat1 peels mids with
  | none => rw [hraw] at hok; cases hok
  | some raw =>
    rw [hraw] at hok
    obtain ⟨hraw_len, hraw_eval⟩ := accumBlock51_sound hX mons T oneMat1 peels mids raw hraw v
    have hconst_eq := evalVec51_eq_of_vec51Eq hraw_len hclen hok (n : ℝ) (basisQF X v)
    refine ⟨by rw [vec51ScalePoly_length, hclen], ?_⟩
    rw [evalVec51_scalePoly hclen, ← hconst_eq, hraw_eval]
    have hmul_list : ∀ (c : ℝ) (l : List ℝ), c * l.sum = (l.map (fun x => c * x)).sum := by
      intro c l; induction l with
      | nil => simp
      | cons x xs ih => simp [mul_add, ih]
    rw [hmul_list, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun pb _ => ?_)
    simp only [Function.comp_apply]
    have hone : evalPolyNP (oneMat1 0 0) (n : ℝ) = 1 := by
      simp [oneMat1, evalPolyNP, npVal]
    rw [← mul_assoc, mul_comm (evalPolyNP (Y 0 0) (n : ℝ)), mul_assoc, Finset.mul_sum]
    refine congrArg (npVal pb.coeff * ·) (Finset.sum_congr rfl fun o _ => ?_)
    simp only [Fin.sum_univ_one, hone, one_mul]

def constVec_G0_b2 : List (List NP) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0, 0), (8, 0), (0, 20), (16, 0), (0, 4)],
  [(0, 16), (40, 0), (0, 32), (8, 0)],
  [(0, 16), (40, 0), (0, 32), (8, 0)],
  [(8, 0), (0, 12), (4, 0)],
  [(8, 0), (0, 24), (26, 0), (0, 12), (2, 0)],
  [(8, 0), (0, 24), (26, 0), (0, 12), (2, 0)],
  [(0, 16), (24, 0), (0, 8)],
  [(8, 0), (0, 20), (16, 0), (0, 4)],
  [(4, 0), (0, 10), (8, 0), (0, 2)],
  [(4, 0), (0, 10), (8, 0), (0, 2)],
  [(8, 0), (0, 12), (4, 0)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []
]

def constVec_G0_b3 : List (List NP) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0, 0), (0, 0), (0, 2)],
  [(0, 0), (0, 0), (2, 0)],
  [],
  [(0, 0), (4, 0)],
  [(0, 0), (0, 2)],
  [(0, 0), (0, 2)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []
]

def constVec_GA_b2 : List (List NP) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0, 0), (0, 48), (88, 0), (0, 48), (8, 0)],
  [(96, 0), (0, 176), (96, 0), (0, 16)],
  [(96, 0), (0, 176), (96, 0), (0, 16)],
  [(0, 96), (80, 0), (0, 16)],
  [(0, 48), (112, 0), (0, 92), (32, 0), (0, 4)],
  [(96, 0), (0, 128), (56, 0), (0, 8)],
  [(96, 0), (0, 128), (56, 0), (0, 8)],
  [(0, 96), (176, 0), (0, 120), (36, 0), (0, 4)],
  [(0, 48), (88, 0), (0, 60), (18, 0), (0, 2)],
  [(0, 48), (88, 0), (0, 60), (18, 0), (0, 2)],
  [(96, 0), (0, 80), (16, 0)],
  [(0, 96), (128, 0), (0, 56), (8, 0)],
  [(48, 0), (0, 40), (8, 0)],
  [(0, 96), (128, 0), (0, 56), (8, 0)],
  [(48, 0), (0, 40), (8, 0)],
  [(24, 0), (0, 20), (4, 0)],
  [(0, 0), (24, 0), (0, 20), (4, 0)],
  [(0, 48), (64, 0), (0, 28), (4, 0)],
  [(0, 0), (12, 0), (0, 10), (2, 0)],
  [(0, 48), (64, 0), (0, 28), (4, 0)],
  [(0, 48), (64, 0), (0, 28), (4, 0)],
  [(0, 0), (12, 0), (0, 10), (2, 0)],
  [(0, 48), (64, 0), (0, 28), (4, 0)],
  [(72, 0), (0, 120), (74, 0), (0, 20), (2, 0)],
  [(72, 0), (0, 120), (74, 0), (0, 20), (2, 0)],
  [(0, 48), (40, 0), (0, 8)],
  [(0, 48), (40, 0), (0, 8)],
  [(0, 48), (40, 0), (0, 8)],
  [(48, 0), (0, 64), (28, 0), (0, 4)],
  [(24, 0), (0, 32), (14, 0), (0, 2)],
  [(24, 0), (0, 32), (14, 0), (0, 2)],
  [(24, 0), (0, 20), (4, 0)]
]

def constVec_GA_b3 : List (List NP) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0, 0), (0, 4), (4, 0)],
  [(0, 0), (2, 0), (0, 2)],
  [(0, 0), (2, 0), (0, 2)],
  [],
  [],
  [],
  [],
  [],
  [],
  [(4, 0), (0, 4)],
  [(0, 4), (4, 0)],
  [(0, 2), (2, 0)],
  [(4, 0), (0, 4)],
  [(4, 0), (0, 4)],
  [(0, 2), (2, 0)],
  [(0, 4), (4, 0)],
  [(0, 2), (4, 0), (0, 2)],
  [(2, 0), (0, 4), (2, 0)],
  [],
  [],
  [],
  [(0, 4), (4, 0)],
  [(2, 0), (0, 2)],
  [(2, 0), (0, 2)],
  []
]

def constVec_GB_b2 : List (List NP) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0, 0), (8, 0), (0, 20), (16, 0), (0, 4)],
  [(0, 16), (40, 0), (0, 32), (8, 0)],
  [(0, 16), (40, 0), (0, 32), (8, 0)],
  [(8, 0), (0, 12), (4, 0)],
  [(8, 0), (0, 24), (26, 0), (0, 12), (2, 0)],
  [(8, 0), (0, 24), (26, 0), (0, 12), (2, 0)],
  [(0, 16), (24, 0), (0, 8)],
  [(8, 0), (0, 20), (16, 0), (0, 4)],
  [(4, 0), (0, 10), (8, 0), (0, 2)],
  [(4, 0), (0, 10), (8, 0), (0, 2)],
  [(8, 0), (0, 12), (4, 0)],
  [],
  [],
  [],
  [],
  [(0, 0), (0, 8), (20, 0), (0, 16), (4, 0)],
  [],
  [],
  [],
  [],
  [],
  [],
  [(16, 0), (0, 40), (32, 0), (0, 8)],
  [],
  [(16, 0), (0, 40), (32, 0), (0, 8)],
  [],
  [(0, 8), (12, 0), (0, 4)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0, 8), (24, 0), (0, 26), (12, 0), (0, 2)],
  [(0, 8), (24, 0), (0, 26), (12, 0), (0, 2)],
  [(16, 0), (0, 24), (8, 0)],
  [],
  [],
  [(0, 8), (20, 0), (0, 16), (4, 0)],
  [(0, 4), (10, 0), (0, 8), (2, 0)],
  [(0, 4), (10, 0), (0, 8), (2, 0)],
  [(0, 8), (12, 0), (0, 4)]
]

def constVec_GB_b3 : List (List NP) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0, 0), (0, 0), (0, 2)],
  [(0, 0), (0, 0), (2, 0)],
  [],
  [(0, 0), (4, 0)],
  [(0, 0), (0, 2)],
  [(0, 0), (0, 2)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0, 0), (0, 0), (2, 0)],
  [(0, 0), (0, 0), (0, 2)],
  [],
  [],
  [],
  [(0, 0), (0, 4)],
  [(0, 0), (2, 0)],
  [(0, 0), (2, 0)],
  []
]

def constDW4 : List (List NP) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0, 6)],
  [(4, 0)],
  [(4, 0)],
  [(1, 0)],
  [(1, 0)],
  [(1, 0)],
  [(0, 2)],
  [(0, 2)],
  [(0, 1)],
  [(0, 1)],
  [(1, 0)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []
]

def constDW5 : List (List NP) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(24, 0)],
  [(0, 12)],
  [(0, 12)],
  [(0, 4)],
  [(0, 6)],
  [(0, 4)],
  [(0, 4)],
  [(0, 4)],
  [(0, 2)],
  [(0, 2)],
  [(4, 0)],
  [(4, 0)],
  [(2, 0)],
  [(4, 0)],
  [(2, 0)],
  [(1, 0)],
  [(4, 0)],
  [(2, 0)],
  [(2, 0)],
  [(2, 0)],
  [(2, 0)],
  [(2, 0)],
  [(2, 0)],
  [(1, 0)],
  [(1, 0)],
  [(0, 2)],
  [(0, 2)],
  [(0, 2)],
  [(0, 2)],
  [(0, 1)],
  [(0, 1)],
  [(1, 0)]
]


/-! ### Sparse Symmetric-Basis Linear Combiner & Row-Chunk Accumulator -/

def sparseToVec51 (sp : List (Fin 51 × List NP)) : List (List NP) :=
  sp.foldl (fun acc kv => listAddPolyAt kv.1.1 kv.2 acc) vec51Zero

def vec51AddScaledSparse (s : List NP) (sp : List (Fin 51 × List NP))
    (acc : List (List NP)) : List (List NP) :=
  if isPolyZero s then acc
  else sp.foldl (fun v kv => listAddPolyAt kv.1.1 (polyMul s kv.2) v) acc

lemma sparseToVec51_length (sp : List (Fin 51 × List NP)) : (sparseToVec51 sp).length = 51 := by
  have hfold : ∀ (l : List (Fin 51 × List NP)) (acc : List (List NP)),
      acc.length = 51 → (l.foldl (fun v kv => listAddPolyAt kv.1.1 kv.2 v) acc).length = 51 := by
    intro l; induction l with
    | nil => intro acc h; exact h
    | cons kv rest ih =>
      intro acc h
      exact ih _ (by rw [listAddPolyAt_length, h])
  exact hfold sp vec51Zero List.length_replicate

lemma vec51AddScaledSparse_length (s : List NP) (sp : List (Fin 51 × List NP))
    (acc : List (List NP)) (hacc : acc.length = 51) :
    (vec51AddScaledSparse s sp acc).length = 51 := by
  unfold vec51AddScaledSparse
  split
  · exact hacc
  · have hfold : ∀ (l : List (Fin 51 × List NP)) (v : List (List NP)),
        v.length = 51 → (l.foldl (fun a kv => listAddPolyAt kv.1.1 (polyMul s kv.2) a) v).length = 51 := by
      intro l; induction l with
      | nil => intro v h; exact h
      | cons kv rest ih =>
        intro v h
        exact ih _ (by rw [listAddPolyAt_length, h])
    exact hfold sp acc hacc

lemma evalVec51_addScaledSparse (s : List NP) (sp : List (Fin 51 × List NP))
    (acc : List (List NP)) (hacc : acc.length = 51) (x : ℝ) (F : Fin 51 → ℝ) :
    evalVec51 (vec51AddScaledSparse s sp acc) x F =
      evalPolyNP s x * evalVec51 (sparseToVec51 sp) x F + evalVec51 acc x F := by
  have hraw : ∀ (l : List (Fin 51 × List NP)) (v : List (List NP)),
      v.length = 51 →
      evalVec51 (l.foldl (fun a kv => listAddPolyAt kv.1.1 kv.2 a) v) x F =
      evalVec51 v x F + (l.map fun kv => evalPolyNP kv.2 x * F kv.1).sum := by
    intro l; induction l with
    | nil => intro v _; simp
    | cons kv rest ih =>
      intro v hv
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _ (by rw [listAddPolyAt_length, hv]), evalVec51_addAt kv.1 kv.2 v hv]; ring
  have hsc : ∀ (l : List (Fin 51 × List NP)) (v : List (List NP)),
      v.length = 51 →
      evalVec51 (l.foldl (fun a kv => listAddPolyAt kv.1.1 (polyMul s kv.2) a) v) x F =
      evalVec51 v x F + evalPolyNP s x * (l.map fun kv => evalPolyNP kv.2 x * F kv.1).sum := by
    intro l; induction l with
    | nil => intro v _; simp
    | cons kv rest ih =>
      intro v hv
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _ (by rw [listAddPolyAt_length, hv]), evalVec51_addAt kv.1 _ v hv, evalPolyNP_mul]; ring
  unfold vec51AddScaledSparse sparseToVec51
  rw [hraw sp vec51Zero List.length_replicate, evalVec51_zero, zero_add]
  by_cases hz : isPolyZero s = true
  · simp only [hz, ↓reduceIte]
    rw [evalPolyNP_eq_zero_of_isPolyZero hz x, zero_mul, zero_add]
  · have hzf : isPolyZero s = false := Bool.eq_false_iff.mpr hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    rw [hsc sp acc hacc]; ring

/-- Unit symmetric polynomial matrix `E_{r0,s0}` (`1` at `(r0,s0)` and `(s0,r0)`, `0` elsewhere). -/
def symUnitMat (k : Nat) (r0 s0 : Fin k) : Fin k → Fin k → List NP :=
  fun r s =>
    if (Nat.beq r.1 r0.1 && Nat.beq s.1 s0.1) || (Nat.beq r.1 s0.1 && Nat.beq s.1 r0.1)
    then [(1, 0)] else []

lemma evalPolyNP_symUnitMat {k : Nat} (r0 s0 r s : Fin k) (x : ℝ) :
    evalPolyNP (symUnitMat k r0 s0 r s) x =
      if (r = r0 ∧ s = s0) ∨ (r = s0 ∧ s = r0) then 1 else 0 := by
  unfold symUnitMat
  have hb : ∀ a b : Fin k, Nat.beq a.1 b.1 = true ↔ a = b := fun a b =>
    ⟨fun h => Fin.ext (Nat.eq_of_beq_eq_true h), fun h => by subst h; exact Nat.beq_refl _⟩
  by_cases hcond : (r = r0 ∧ s = s0) ∨ (r = s0 ∧ s = r0)
  · have hbt : ((Nat.beq r.1 r0.1 && Nat.beq s.1 s0.1) || (Nat.beq r.1 s0.1 && Nat.beq s.1 r0.1)) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, hb]; exact hcond
    simp only [hcond, hbt, ↓reduceIte, evalPolyNP, npVal]; norm_num
  · have hbf : ((Nat.beq r.1 r0.1 && Nat.beq s.1 s0.1) || (Nat.beq r.1 s0.1 && Nat.beq s.1 r0.1)) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      simp only [Bool.or_eq_true, Bool.and_eq_true, hb] at ht
      exact hcond ht
    simp only [hcond, hbf, Bool.false_eq_true, ↓reduceIte, evalPolyNP]

/-- Linear combination of precomputed sparse symmetric basis 51-vectors over `r ≤ s`. -/
def accumSymBasis51 (k : Nat) (Y : Fin k → Fin k → List NP)
    (B : Fin k → Fin k → List (Fin 51 × List NP)) : List (List NP) :=
  foldFin k (fun r accR =>
    foldFin k (fun s accS =>
      if Nat.ble r.1 s.1 then vec51AddScaledSparse (Y r s) (B r s) accS else accS) accR) vec51Zero

lemma block_sym_basis_sound {d n p k m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (mons : Fin m → OpenMonDesc p) (T : Fin k → Fin m → List NP)
    (Y : Fin k → Fin k → List NP)
    (hYsym : ∀ r s : Fin k, evalPolyNP (Y r s) (n : ℝ) = evalPolyNP (Y s r) (n : ℝ))
    (peels : List (PeelBranch p)) (mids : List (MidTerm p))
    (B : Fin k → Fin k → List (Fin 51 × List NP))
    (hBok : ∀ r s : Fin k, r ≤ s →
      vec51EqOpt (accumBlock51 mons T (symUnitMat k r s) peels mids) (sparseToVec51 (B r s)) = true)
    (v : Fin d → 𝕜) :
    (accumSymBasis51 k Y B).length = 51 ∧
    evalVec51 (accumSymBasis51 k Y B) (n : ℝ) (basisQF X v) =
      (peels.map fun pb => npVal pb.coeff *
        ∑ o : Fin pb.pAfter → Fin n,
          ∑ r : Fin k, ∑ s : Fin k,
            evalPolyNP (Y r s) (n : ℝ) *
            qForm ((∑ a : Fin m, (evalPolyNP (T r a) (n : ℝ) : 𝕜) •
                      evalOpenMon p (mons a).e (mons a).w X (o ∘ pb.subst))ᴴ *
                   evalMid mids X (o ∘ pb.subst) *
                   (∑ b : Fin m, (evalPolyNP (T s b) (n : ℝ) : 𝕜) •
                      evalOpenMon p (mons b).e (mons b).w X (o ∘ pb.subst))) v).sum := by
  let g : Fin k → Fin k → ℝ := fun r s =>
    (peels.map fun pb => npVal pb.coeff *
      ∑ o : Fin pb.pAfter → Fin n,
        qForm ((∑ a : Fin m, (evalPolyNP (T r a) (n : ℝ) : 𝕜) •
                  evalOpenMon p (mons a).e (mons a).w X (o ∘ pb.subst))ᴴ *
               evalMid mids X (o ∘ pb.subst) *
               (∑ b : Fin m, (evalPolyNP (T s b) (n : ℝ) : 𝕜) •
                  evalOpenMon p (mons b).e (mons b).w X (o ∘ pb.subst))) v).sum
  -- Pull `∑ r, ∑ s` outside the `peels`/`o` sums for any scalar matrix `W`
  have hpull : ∀ (W : Fin k → Fin k → ℝ),
      (peels.map fun pb => npVal pb.coeff *
        ∑ o : Fin pb.pAfter → Fin n,
          ∑ r : Fin k, ∑ s : Fin k,
            W r s *
            qForm ((∑ a : Fin m, (evalPolyNP (T r a) (n : ℝ) : 𝕜) •
                      evalOpenMon p (mons a).e (mons a).w X (o ∘ pb.subst))ᴴ *
                   evalMid mids X (o ∘ pb.subst) *
                   (∑ b : Fin m, (evalPolyNP (T s b) (n : ℝ) : 𝕜) •
                      evalOpenMon p (mons b).e (mons b).w X (o ∘ pb.subst))) v).sum =
      ∑ r : Fin k, ∑ s : Fin k, W r s * g r s := by
    intro W
    exact (accumBlock51_rearrange peels W (fun pb o r s =>
      qForm ((∑ a : Fin m, (evalPolyNP (T r a) (n : ℝ) : 𝕜) •
                evalOpenMon p (mons a).e (mons a).w X (o ∘ pb.subst))ᴴ *
             evalMid mids X (o ∘ pb.subst) *
             (∑ b : Fin m, (evalPolyNP (T s b) (n : ℝ) : 𝕜) •
                evalOpenMon p (mons b).e (mons b).w X (o ∘ pb.subst))) v)).symm
  -- Evaluate each basis vector `B r0 s0` (`r0 ≤ s0`)
  have hB_eval : ∀ r0 s0 : Fin k, r0 ≤ s0 →
      evalVec51 (sparseToVec51 (B r0 s0)) (n : ℝ) (basisQF X v) =
      if r0 = s0 then g r0 r0 else g r0 s0 + g s0 r0 := by
    intro r0 s0 hrs
    have hok := hBok r0 s0 hrs
    unfold vec51EqOpt at hok
    cases hraw : accumBlock51 mons T (symUnitMat k r0 s0) peels mids with
    | none => rw [hraw] at hok; cases hok
    | some raw =>
      rw [hraw] at hok
      obtain ⟨hraw_len, hraw_eval⟩ := accumBlock51_sound hX mons T (symUnitMat k r0 s0) peels mids raw hraw v
      rw [← evalVec51_eq_of_vec51Eq hraw_len (sparseToVec51_length _) hok, hraw_eval, hpull]
      simp_rw [evalPolyNP_symUnitMat]
      by_cases heq : r0 = s0
      · subst heq
        simp only [↓reduceIte, or_self]
        have hstep : ∀ r : Fin k, (∑ s : Fin k, (if r = r0 ∧ s = r0 then (1 : ℝ) else 0) * g r s) =
            if r = r0 then g r0 r0 else 0 := by
          intro r
          by_cases hr : r = r0
          · rw [hr]; simp
          · simp [hr]
        simp_rw [hstep]
        simp
      · simp only [heq, ↓reduceIte]
        have hstep : ∀ r : Fin k,
            (∑ s : Fin k, (if (r = r0 ∧ s = s0) ∨ (r = s0 ∧ s = r0) then (1 : ℝ) else 0) * g r s) =
            (if r = r0 then g r0 s0 else 0) + (if r = s0 then g s0 r0 else 0) := by
          intro r
          by_cases hr1 : r = r0
          · rw [hr1]; simp [heq]
          · by_cases hr2 : r = s0
            · rw [hr2]; simp [Ne.symm heq]
            · simp [hr1, hr2]
        simp_rw [hstep, Finset.sum_add_distrib]
        simp
  -- Fold over `r`, `s` in `accumSymBasis51`
  have hinner : ∀ (q : Nat) (r : Fin k) (f : Fin q → Fin k) (acc : List (List NP)),
      acc.length = 51 →
      (foldFin q (fun s accS =>
        if Nat.ble r.1 (f s).1 then vec51AddScaledSparse (Y r (f s)) (B r (f s)) accS else accS) acc).length = 51 ∧
      evalVec51 (foldFin q (fun s accS =>
        if Nat.ble r.1 (f s).1 then vec51AddScaledSparse (Y r (f s)) (B r (f s)) accS else accS) acc) (n : ℝ) (basisQF X v) =
      (∑ s : Fin q, if r ≤ f s then evalPolyNP (Y r (f s)) (n : ℝ) * evalVec51 (sparseToVec51 (B r (f s))) (n : ℝ) (basisQF X v) else 0) +
        evalVec51 acc (n : ℝ) (basisQF X v) := by
    intro q; induction q with
    | zero => intro _ _ acc hacc; exact ⟨hacc, by simp [foldFin]⟩
    | succ q ih =>
      intro r f acc hacc
      simp only [foldFin, Fin.sum_univ_castSucc]
      by_cases hle : r ≤ f (Fin.last q)
      · have hble : Nat.ble r.1 (f (Fin.last q)).1 = true := Nat.ble_eq_true_of_le hle
        simp only [hle, hble, ↓reduceIte]
        have hstep_len := vec51AddScaledSparse_length (Y r (f (Fin.last q))) (B r (f (Fin.last q))) acc hacc
        obtain ⟨hl, he⟩ := ih r (fun s => f s.castSucc) _ hstep_len
        refine ⟨hl, ?_⟩
        rw [he, evalVec51_addScaledSparse _ _ _ hacc]; ring
      · have hble : Nat.ble r.1 (f (Fin.last q)).1 = false := by
          cases hb : Nat.ble r.1 (f (Fin.last q)).1 with
          | false => rfl
          | true => exact absurd (Nat.le_of_ble_eq_true hb) hle
        simp only [hle, hble, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hl, he⟩ := ih r (fun s => f s.castSucc) acc hacc
        exact ⟨hl, by rw [he]; ring⟩
  have houter : ∀ (q : Nat) (f : Fin q → Fin k) (acc : List (List NP)),
      acc.length = 51 →
      (foldFin q (fun r accR =>
        foldFin k (fun s accS =>
          if Nat.ble (f r).1 s.1 then vec51AddScaledSparse (Y (f r) s) (B (f r) s) accS else accS) accR) acc).length = 51 ∧
      evalVec51 (foldFin q (fun r accR =>
        foldFin k (fun s accS =>
          if Nat.ble (f r).1 s.1 then vec51AddScaledSparse (Y (f r) s) (B (f r) s) accS else accS) accR) acc) (n : ℝ) (basisQF X v) =
      (∑ r : Fin q, ∑ s : Fin k, if f r ≤ s then evalPolyNP (Y (f r) s) (n : ℝ) * evalVec51 (sparseToVec51 (B (f r) s)) (n : ℝ) (basisQF X v) else 0) +
        evalVec51 acc (n : ℝ) (basisQF X v) := by
    intro q; induction q with
    | zero => intro _ acc hacc; exact ⟨hacc, by simp [foldFin]⟩
    | succ q ih =>
      intro f acc hacc
      simp only [foldFin, Fin.sum_univ_castSucc]
      obtain ⟨hstep_l, hstep_e⟩ := hinner k (f (Fin.last q)) (fun s => s) acc hacc
      obtain ⟨hl, he⟩ := ih (fun r => f r.castSucc) _ hstep_l
      refine ⟨hl, ?_⟩
      rw [he, hstep_e]; ring
  unfold accumSymBasis51
  obtain ⟨hl, he⟩ := houter k (fun r => r) vec51Zero List.length_replicate
  refine ⟨hl, ?_⟩
  rw [he, evalVec51_zero, add_zero, hpull]
  -- Recombine upper-triangular sum `∑_{r ≤ s} Y_{r,s} * (g_{r,r} or g_{r,s}+g_{s,r})` = `∑_{r,s} Y_{r,s} g_{r,s}`
  have hsub : ∀ r s : Fin k,
      (if r ≤ s then evalPolyNP (Y r s) (n : ℝ) * evalVec51 (sparseToVec51 (B r s)) (n : ℝ) (basisQF X v) else 0) =
      (if r ≤ s then evalPolyNP (Y r s) (n : ℝ) * g r s else 0) +
      (if r < s then evalPolyNP (Y s r) (n : ℝ) * g s r else 0) := by
    intro r s
    by_cases hrs : r ≤ s
    · simp only [hrs, ite_true, hB_eval r s hrs]
      by_cases heq : r = s
      · subst heq; simp
      · have hlt : r < s := lt_of_le_of_ne hrs heq
        simp only [heq, hlt, ite_true, ite_false, hYsym r s]; ring
    · have hnlt : ¬ r < s := fun h => hrs (le_of_lt h)
      simp [hrs, hnlt]
  simp_rw [hsub, Finset.sum_add_distrib]
  have hswap : (∑ r : Fin k, ∑ s : Fin k, if r < s then evalPolyNP (Y s r) (n : ℝ) * g s r else 0) =
      ∑ r : Fin k, ∑ s : Fin k, if s < r then evalPolyNP (Y r s) (n : ℝ) * g r s else 0 := by
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hrs : r ≤ s
  · have hnsr : ¬ s < r := not_lt.mpr hrs
    simp [hrs, hnsr]
  · have hsr : s < r := lt_of_not_ge hrs
    simp [hrs, hsr]

/-- Row-range slice `[lo, hi)` of `accumBlock51` so large `1×1` blocks (`GA_b2`) verify in small chunks. -/
def accumBlockChunk51 {p k m : ℕ} (lo hi : Nat)
    (mons : Fin m → OpenMonDesc p) (T : Fin k → Fin m → List NP)
    (Y : Fin k → Fin k → List NP) (peels : List (PeelBranch p)) (mids : List (MidTerm p)) :
    Option (List (List NP)) :=
  foldFin m (fun a accA =>
    if Nat.ble lo a.1 && Nat.blt a.1 hi then
      let row := foldFin m (fun b accB =>
        accumPairBranches (mons a) (mons b) (matTytEntry T Y a b) peels mids accB) (some vec51Zero)
      vec51AddOpt row accA
    else accA) (some vec51Zero)

lemma accumBlockChunk51_foldA {d n p m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (lo hi : Nat) (mons : Fin m → OpenMonDesc p) (tytPoly : Fin m → Fin m → List NP)
    (peels : List (PeelBranch p)) (mids : List (MidTerm p)) (v : Fin d → 𝕜) :
    ∀ (m' : ℕ) (f : Fin m' → Fin m) (v0 v1 : List (List NP)), v0.length = 51 →
      foldFin m' (fun a accA =>
        if Nat.ble lo (f a).1 && Nat.blt (f a).1 hi then
          let row := foldFin m (fun b accB =>
            accumPairBranches (mons (f a)) (mons b) (tytPoly (f a) b) peels mids accB) (some vec51Zero)
          vec51AddOpt row accA
        else accA) (some v0) = some v1 →
      v1.length = 51 ∧
      evalVec51 v1 (n : ℝ) (basisQF X v) =
        evalVec51 v0 (n : ℝ) (basisQF X v) +
        ∑ a : Fin m', if lo ≤ (f a).1 ∧ (f a).1 < hi then
          ∑ b : Fin m, evalPolyNP (tytPoly (f a) b) (n : ℝ) *
            (peels.map fun pb => npVal pb.coeff *
              ∑ o : Fin pb.pAfter → Fin n,
                qForm ((evalOpenMon p (mons (f a)).e (mons (f a)).w X (o ∘ pb.subst))ᴴ *
                  (mids.map fun mt => (npVal mt.coeff : 𝕜) •
                    evalOpenMon p mt.eMid mt.wMid X (o ∘ pb.subst)).sum *
                  evalOpenMon p (mons b).e (mons b).w X (o ∘ pb.subst)) v).sum
        else 0 := by
  intro m'
  induction m' with
  | zero => intro _ v0 v1 hv0 h; cases h; exact ⟨hv0, by simp⟩
  | succ m' ih =>
    intro f v0 v1 hv0 h
    simp only [foldFin, Fin.sum_univ_castSucc] at h ⊢
    by_cases hcond : lo ≤ (f (Fin.last m')).1 ∧ (f (Fin.last m')).1 < hi
    · have hbt : (Nat.ble lo (f (Fin.last m')).1 && Nat.blt (f (Fin.last m')).1 hi) = true := by
        simp only [Bool.and_eq_true]
        exact ⟨Nat.ble_eq_true_of_le hcond.1, Nat.ble_eq_true_of_le (Nat.succ_le_of_lt hcond.2)⟩
      simp only [hcond.1, hcond.2, and_self, hbt, ↓reduceIte] at h ⊢
      cases hrow : foldFin m (fun b accB =>
          accumPairBranches (mons (f (Fin.last m'))) (mons b) (tytPoly (f (Fin.last m')) b) peels mids accB)
          (some vec51Zero) with
      | none =>
        rw [hrow] at h
        have hnr : vec51AddOpt none (some v0) = none := rfl
        rw [hnr] at h
        have hnone : ∀ (q : Nat) (g : Fin q → Fin m),
            foldFin q (fun i accA =>
              if Nat.ble lo (g i).1 && Nat.blt (g i).1 hi then
                vec51AddOpt (foldFin m (fun b accB =>
                  accumPairBranches (mons (g i)) (mons b) (tytPoly (g i) b) peels mids accB) (some vec51Zero)) accA
              else accA) none = none := by
          intro q; induction q with
          | zero => intro _; rfl
          | succ q ihq =>
            intro g; simp only [foldFin]
            by_cases hb : (Nat.ble lo (g (Fin.last q)).1 && Nat.blt (g (Fin.last q)).1 hi) = true
            · simp only [hb, ↓reduceIte, vec51AddOpt_none_right]; exact ihq (fun i => g i.castSucc)
            · have hbf := Bool.eq_false_iff.mpr hb
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]; exact ihq (fun i => g i.castSucc)
        rw [hnone m' (fun i => f i.castSucc)] at h; cases h
      | some vrow =>
        rw [hrow] at h
        simp only [vec51AddOpt] at h
        obtain ⟨hrow_len, hrow_eval⟩ := accumBlock51_foldB hX (mons (f (Fin.last m'))) peels mids v m
          mons (fun b => tytPoly (f (Fin.last m')) b) vec51Zero vrow List.length_replicate hrow
        have hadd_len : (vec51Add vrow v0).length = 51 := vec51Add_length hrow_len hv0
        obtain ⟨h1l, h1e⟩ := ih (fun a => f a.castSucc) (vec51Add vrow v0) v1 hadd_len h
        refine ⟨h1l, ?_⟩
        rw [h1e, evalVec51_add hrow_len hv0, hrow_eval, evalVec51_zero, zero_add]; ring
    · have hbf : (Nat.ble lo (f (Fin.last m')).1 && Nat.blt (f (Fin.last m')).1 hi) = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        simp only [Bool.and_eq_true] at ht
        exact hcond ⟨Nat.le_of_ble_eq_true ht.1, Nat.lt_of_succ_le (Nat.le_of_ble_eq_true ht.2)⟩
      simp only [hcond, hbf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨h1l, h1e⟩ := ih (fun a => f a.castSucc) v0 v1 hv0 h
      exact ⟨h1l, by rw [h1e]; ring⟩


/-! ### 97 Precomputed Sparse Symmetric Basis Vectors & 4-Chunk GA_b2 -/

def f51 (i : Nat) (h : i < 51 := by omega) : Fin 51 := ⟨i, h⟩

end RechtReAMGM
