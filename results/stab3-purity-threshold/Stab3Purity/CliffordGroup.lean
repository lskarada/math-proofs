module

public import Stab3Purity.VertexAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Perm

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity

/-! ### `AvC3` Group-Averaging Operator & Orbit-Stabilizer Identity -/

noncomputable def AvC3 (f : (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) : ℝ :=
  (1 / (Fintype.card Clifford3 : ℝ)) * ∑ g : Clifford3, f (actC3 g x)

lemma card_Clifford3_pos : (0 : ℝ) < (Fintype.card Clifford3 : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := Clifford3)

lemma AvC3_add (f₁ f₂ : (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => f₁ y + f₂ y) x = AvC3 f₁ x + AvC3 f₂ x := by
  unfold AvC3; rw [Finset.sum_add_distrib, mul_add]

lemma AvC3_neg (f : (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => -f y) x = -AvC3 f x := by
  unfold AvC3; rw [Finset.sum_neg_distrib, mul_neg]

lemma AvC3_smul (c : ℝ) (f : (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => c * f y) x = c * AvC3 f x := by
  unfold AvC3; rw [← Finset.mul_sum]; ring

lemma AvC3_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, AvC3 (f i) x := by
  unfold AvC3
  rw [Finset.sum_comm, Finset.mul_sum]

lemma AvC3_const (c : ℝ) (x : Fin 63 → ℝ) : AvC3 (fun _ => c) x = c := by
  unfold AvC3
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card Clifford3 : ℝ) ≠ 0 := ne_of_gt card_Clifford3_pos
  field_simp [hne]

lemma AvC3_nonneg {f : (Fin 63 → ℝ) → ℝ} (hf : ∀ y, 0 ≤ f y) (x : Fin 63 → ℝ) :
    0 ≤ AvC3 f x := by
  unfold AvC3
  have hpos : 0 ≤ 1 / (Fintype.card Clifford3 : ℝ) := le_of_lt (div_pos one_pos card_Clifford3_pos)
  exact mul_nonneg hpos (Finset.sum_nonneg fun g _ => hf (actC3 g x))

lemma AvC3_comp (h : Clifford3) (f : (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => f (actC3 h y)) x = AvC3 f x := by
  unfold AvC3
  refine congrArg ((1 / (Fintype.card Clifford3 : ℝ)) * ·) ?_
  simp_rw [← actC3_mul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ => rfl)

lemma AvC3_word (w : List (Fin 12)) (f : (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => f (actC3 (wordToC3 w) y)) x = AvC3 f x :=
  AvC3_comp (wordToC3 w) f x

lemma AvC3_mul_norm_sq (f : (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => (∑ a : Fin 63, (y a) ^ 2) * f y) x = (∑ a : Fin 63, (x a) ^ 2) * AvC3 f x := by
  have heq : ∀ g : Clifford3, (∑ a : Fin 63, (actC3 g x a) ^ 2) * f (actC3 g x) =
      (∑ a : Fin 63, (x a) ^ 2) * f (actC3 g x) := fun g => by rw [actC3_norm_sq]
  unfold AvC3
  simp_rw [heq, ← Finset.mul_sum]
  ring

private lemma averages_eq_of_cross_mul {m n a b : ℝ}
    (hm : m ≠ 0) (hn : n ≠ 0) (h : n * a = m * b) :
    (1 / m) * a = (1 / n) * b := by
  rw [one_div, one_div, inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hm hn]
  simpa only [mul_comm] using h

lemma avg_P8_eq_AvC3 (x : Fin 63 → ℝ) :
    (1 / 1080 : ℝ) * ∑ k : Fin 1080, P8 (∑ a : Fin 63, x a * stabVerts k a) =
      AvC3 (fun y => P8 (∑ a : Fin 63, y a * stabVerts 0 a)) x := by
  have hdouble :
      (Fintype.card Clifford3 : ℝ) * (∑ k : Fin 1080, P8 (∑ a : Fin 63, x a * stabVerts k a)) =
      (1080 : ℝ) * (∑ g : Clifford3, P8 (∑ a : Fin 63, actC3 g x a * stabVerts 0 a)) := by
    have hL : ∑ g : Clifford3, ∑ k : Fin 1080, P8 (∑ a : Fin 63, actC3 g x a * stabVerts k a) =
        (Fintype.card Clifford3 : ℝ) * ∑ k : Fin 1080, P8 (∑ a : Fin 63, x a * stabVerts k a) := by
      simp_rw [actC3_sum_P8, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hR : ∑ k : Fin 1080, ∑ g : Clifford3, P8 (∑ a : Fin 63, actC3 g x a * stabVerts k a) =
        (1080 : ℝ) * ∑ g : Clifford3, P8 (∑ a : Fin 63, actC3 g x a * stabVerts 0 a) := by
      have hk : ∀ k : Fin 1080,
          ∑ g : Clifford3, P8 (∑ a : Fin 63, actC3 g x a * stabVerts k a) =
          ∑ g : Clifford3, P8 (∑ a : Fin 63, actC3 g x a * stabVerts 0 a) := by
        intro k
        simp_rw [← actC3_word1080_dot (actC3 _ x) k, ← actC3_mul]
        exact Fintype.sum_equiv (Equiv.mulRight (wordToC3 (word1080 k))) _ _ (fun _ => rfl)
      simp_rw [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [← hL, Finset.sum_comm, hR]
  unfold AvC3
  have hne : (Fintype.card Clifford3 : ℝ) ≠ 0 := ne_of_gt card_Clifford3_pos
  exact averages_eq_of_cross_mul (by norm_num) hne hdouble

/-! ### Monomials, `XOR ≠ 0` Vanishing, and Word Orbit Reduction -/

def evalMon (m : List (Fin 63)) (x : Fin 63 → ℝ) : ℝ :=
  (m.map (fun a => x a)).prod

lemma evalMon_nil (x : Fin 63 → ℝ) : evalMon [] x = 1 := rfl

lemma evalMon_cons (a : Fin 63) (m : List (Fin 63)) (x : Fin 63 → ℝ) :
    evalMon (a :: m) x = x a * evalMon m x := rfl

lemma evalMon_append (m₁ m₂ : List (Fin 63)) (x : Fin 63 → ℝ) :
    evalMon (m₁ ++ m₂) x = evalMon m₁ x * evalMon m₂ x := by
  simp [evalMon, List.map_append, List.prod_append]

lemma evalMon_perm {m₁ m₂ : List (Fin 63)} (h : m₁.Perm m₂) (x : Fin 63 → ℝ) :
    evalMon m₁ x = evalMon m₂ x :=
  (h.map (fun a => x a)).prod_eq

def insertFin63 (a : Fin 63) : List (Fin 63) → List (Fin 63)
  | [] => [a]
  | b :: bs => if a.1 ≤ b.1 then a :: b :: bs else b :: insertFin63 a bs

def sortFin63 : List (Fin 63) → List (Fin 63)
  | [] => []
  | a :: as => insertFin63 a (sortFin63 as)

lemma insertFin63_perm (a : Fin 63) (l : List (Fin 63)) : (insertFin63 a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    unfold insertFin63
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons b ih).trans (List.Perm.swap a b bs)

lemma sortFin63_perm (l : List (Fin 63)) : (sortFin63 l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a as ih => exact (insertFin63_perm a _).trans (List.Perm.cons a ih)

lemma evalMon_sort (m : List (Fin 63)) (x : Fin 63 → ℝ) :
    evalMon (sortFin63 m) x = evalMon m x :=
  evalMon_perm (sortFin63_perm m) x

def applyWordMonRaw (w : List (Fin 12)) : List (Fin 63) → Bool × List (Fin 63)
  | [] => (false, [])
  | a :: as =>
    let p := applyWord63 w a
    let rest := applyWordMonRaw w as
    (xor p.2 rest.1, p.1 :: rest.2)

def applyWordMon (w : List (Fin 12)) (m : List (Fin 63)) : Bool × List (Fin 63) :=
  let res := applyWordMonRaw w m
  (res.1, sortFin63 res.2)

lemma evalMon_actC3_word (w : List (Fin 12)) (m : List (Fin 63)) (x : Fin 63 → ℝ) :
    evalMon m (actC3 (wordToC3 w) x) =
      sgnReal (applyWordMon w m).1 * evalMon (applyWordMon w m).2 x := by
  have hraw : ∀ l : List (Fin 63),
      evalMon l (actC3 (wordToC3 w) x) =
        sgnReal (applyWordMonRaw w l).1 * evalMon (applyWordMonRaw w l).2 x := by
    intro l
    induction l with
    | nil => simp [evalMon, applyWordMonRaw, sgnReal]
    | cons a as ih =>
      simp only [evalMon_cons, applyWordMonRaw, sgnReal_xor]
      rw [ih, actC3]
      have hp := permOf_wordToC3 w a
      have hp1 : permOf (wordToC3 w).1 a = (applyWord63 w a).1 := congr_arg Prod.fst hp
      have hp2 : sgnBoolOf (wordToC3 w).1 a = (applyWord63 w a).2 := congr_arg Prod.snd hp
      rw [hp1, hp2]
      ring
  rw [hraw m]
  simp only [applyWordMon, evalMon_sort]

lemma AvC3_evalMon_of_word (w : List (Fin 12)) (m m' : List (Fin 63)) (neg : Bool)
    (h : applyWordMon w m = (neg, m')) (x : Fin 63 → ℝ) :
    AvC3 (evalMon m) x = sgnReal neg * AvC3 (evalMon m') x := by
  rw [← AvC3_word w (evalMon m) x]
  have heq : (fun y => evalMon m (actC3 (wordToC3 w) y)) = fun y => sgnReal neg * evalMon m' y := by
    ext y; rw [evalMon_actC3_word, h]
  rw [heq, AvC3_smul]

lemma AvC3_evalMon_eq_zero_of_selfNeg (w : List (Fin 12)) (m : List (Fin 63))
    (h : applyWordMon w m = (true, m)) (x : Fin 63 → ℝ) :
    AvC3 (evalMon m) x = 0 := by
  have h1 := AvC3_evalMon_of_word w m m true h x
  simp [sgnReal] at h1
  linarith

def monXor (m : List (Fin 63)) : Fin 64 :=
  m.foldl (fun acc a => pauliXor acc a.succ) 0

def pauliFlipWord (b : Fin 6) : List (Fin 12) :=
  match b.1 with
  | 0 => [1, 1]
  | 1 => [3, 3]
  | 2 => [5, 5]
  | 3 => [0, 1, 1, 0]
  | 4 => [2, 3, 3, 2]
  | _ => [4, 5, 5, 4]

def basisPauli (b : Fin 6) : Fin 64 :=
  match b.1 with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨4, by decide⟩
  | 3 => ⟨8, by decide⟩
  | 4 => ⟨16, by decide⟩
  | _ => ⟨32, by decide⟩

def checkPauliFlip : Bool :=
  allRangePow2 3 0 6 fun b =>
    if hb : b < 6 then
      allRangePow2 6 0 63 fun a =>
        if ha : a < 63 then
          let p := applyWord63 (pauliFlipWord ⟨b, hb⟩) ⟨a, ha⟩
          (p.1.1 == a) && (p.2 == sympIP (basisPauli ⟨b, hb⟩) ⟨a + 1, by omega⟩)
        else true
    else true

lemma checkPauliFlip_true : checkPauliFlip = true := by rfl

def checkSympNondeg : Bool :=
  allRangePow2 6 1 64 fun u =>
    if hu : u < 64 then
      sympIP (basisPauli 0) ⟨u, hu⟩ || sympIP (basisPauli 1) ⟨u, hu⟩ ||
      sympIP (basisPauli 2) ⟨u, hu⟩ || sympIP (basisPauli 3) ⟨u, hu⟩ ||
      sympIP (basisPauli 4) ⟨u, hu⟩ || sympIP (basisPauli 5) ⟨u, hu⟩
    else true

lemma checkSympNondeg_true : checkSympNondeg = true := by rfl

def checkSympLinBasis (bi : Fin 6) : Bool :=
  allRangePow2 6 0 64 fun v =>
    if hv : v < 64 then
      allRangePow2 6 0 64 fun w =>
        if hw : w < 64 then
          sympIP (basisPauli bi) (pauliXor ⟨v, hv⟩ ⟨w, hw⟩) ==
            xor (sympIP (basisPauli bi) ⟨v, hv⟩) (sympIP (basisPauli bi) ⟨w, hw⟩)
        else true
    else true

lemma checkSympLinBasis_0 : checkSympLinBasis 0 = true := by rfl
lemma checkSympLinBasis_1 : checkSympLinBasis 1 = true := by rfl
lemma checkSympLinBasis_2 : checkSympLinBasis 2 = true := by rfl
lemma checkSympLinBasis_3 : checkSympLinBasis 3 = true := by rfl
lemma checkSympLinBasis_4 : checkSympLinBasis 4 = true := by rfl
lemma checkSympLinBasis_5 : checkSympLinBasis 5 = true := by rfl

lemma sympIP_basis_xor (b : Fin 6) (v w : Fin 64) :
    sympIP (basisPauli b) (pauliXor v w) = xor (sympIP (basisPauli b) v) (sympIP (basisPauli b) w) := by
  have hlin : checkSympLinBasis b = true := by
    fin_cases b
    · exact checkSympLinBasis_0
    · exact checkSympLinBasis_1
    · exact checkSympLinBasis_2
    · exact checkSympLinBasis_3
    · exact checkSympLinBasis_4
    · exact checkSympLinBasis_5
  have h1 := allRangePow2_spec 6 0 64 _ hlin v.1 (Nat.zero_le _) v.2 (by omega)
  simp only [v.2, ↓reduceDIte] at h1
  have h2 := allRangePow2_spec 6 0 64 _ h1 w.1 (Nat.zero_le _) w.2 (by omega)
  simp only [w.2, ↓reduceDIte, beq_iff_eq] at h2
  exact h2

lemma AvC3_evalMon_eq_zero_of_xor_ne_zero (m : List (Fin 63)) (hx : monXor m ≠ 0) (x : Fin 63 → ℝ) :
    AvC3 (evalMon m) x = 0 := by
  have hex : ∃ b : Fin 6, sympIP (basisPauli b) (monXor m) = true := by
    have hpos : 0 < (monXor m).1 := Nat.pos_of_ne_zero (fun h0 => hx (Fin.ext h0))
    have h1 := allRangePow2_spec 6 1 64 _ checkSympNondeg_true (monXor m).1 hpos (monXor m).2 (by omega)
    simp only [(monXor m).2, ↓reduceDIte, Bool.or_eq_true] at h1
    rcases h1 with (((((h | h) | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  obtain ⟨b, hb⟩ := hex
  have hflip : ∀ a : Fin 63,
      applyWord63 (pauliFlipWord b) a = (a, sympIP (basisPauli b) a.succ) := by
    intro a
    have h1 := allRangePow2_spec 3 0 6 _ checkPauliFlip_true b.1 (Nat.zero_le _) b.2 (by omega)
    simp only [b.2, ↓reduceDIte] at h1
    have h2 := allRangePow2_spec 6 0 63 _ h1 a.1 (Nat.zero_le _) a.2 (by omega)
    simp only [a.2, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h2
    exact Prod.ext (Fin.ext h2.1) h2.2
  have hact : ∀ (y : Fin 63 → ℝ) (l : List (Fin 63)) (acc : Fin 64),
      evalMon l (actC3 (wordToC3 (pauliFlipWord b)) y) =
        sgnReal (xor (sympIP (basisPauli b) acc) (sympIP (basisPauli b) (l.foldl (fun u a => pauliXor u a.succ) acc))) *
        evalMon l y := by
    intro y l
    induction l with
    | nil => intro acc; simp [evalMon, sgnReal]
    | cons a as ih =>
      intro acc
      simp only [evalMon_cons, List.foldl_cons]
      rw [ih (pauliXor acc a.succ), actC3]
      have hp := permOf_wordToC3 (pauliFlipWord b) a
      rw [hflip a] at hp
      have hp1 : permOf (wordToC3 (pauliFlipWord b)).1 a = a := congr_arg Prod.fst hp
      have hp2 : sgnBoolOf (wordToC3 (pauliFlipWord b)).1 a = sympIP (basisPauli b) a.succ := congr_arg Prod.snd hp
      rw [hp1, hp2, sympIP_basis_xor b acc a.succ]
      have hbool : ∀ p q r : Bool, sgnReal q * sgnReal (xor (xor p q) r) = sgnReal (xor p r) := by
        intro p q r; cases p <;> cases q <;> cases r <;> norm_num [sgnReal]
      calc sgnReal (sympIP (basisPauli b) a.succ) * y a *
            (sgnReal (xor (xor (sympIP (basisPauli b) acc) (sympIP (basisPauli b) a.succ))
              (sympIP (basisPauli b) (as.foldl (fun u c => pauliXor u c.succ) (pauliXor acc a.succ)))) *
              evalMon as y)
          = (sgnReal (sympIP (basisPauli b) a.succ) *
              sgnReal (xor (xor (sympIP (basisPauli b) acc) (sympIP (basisPauli b) a.succ))
                (sympIP (basisPauli b) (as.foldl (fun u c => pauliXor u c.succ) (pauliXor acc a.succ))))) *
            (y a * evalMon as y) := by ring
        _ = sgnReal (xor (sympIP (basisPauli b) acc)
              (sympIP (basisPauli b) (as.foldl (fun u c => pauliXor u c.succ) (pauliXor acc a.succ)))) *
            (y a * evalMon as y) := by rw [hbool]
  have heq : (fun y => evalMon m (actC3 (wordToC3 (pauliFlipWord b)) y)) = fun y => -evalMon m y := by
    ext y
    have h0 := hact y m 0
    have hs0 : sympIP (basisPauli b) 0 = false := by fin_cases b <;> rfl
    rw [hs0, Bool.false_xor] at h0
    change evalMon m (actC3 (wordToC3 (pauliFlipWord b)) y) = sgnReal (sympIP (basisPauli b) (monXor m)) * evalMon m y at h0
    rw [h0, hb]
    simp [sgnReal]
  have hinv := AvC3_word (pauliFlipWord b) (evalMon m) x
  rw [heq, AvC3_neg] at hinv
  linarith

end Stab3Purity
