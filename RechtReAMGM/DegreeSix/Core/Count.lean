module
/-
MIT License

Copyright (c) 2026 Bailian He

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Port of Bailian He's AutoMath/RechtReL7Core/Count.lean. Local module names.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.CardEmbedding
public import RechtReAMGM.DegreeSix.Core.SDD

/-!
# Counting injective tuples, and sums over frames

`card_pinned` counts the injective tuples that avoid a set and have prescribed values at some
positions.

A frame of length `c` avoiding `b` is a list of `c` pairs whose `2 * c` letters are pairwise
distinct and outside `b`. A frame `p` defines the function
`dval p X = ∏ i, ([X i = (p i).1] - [X i = (p i).2])` of a word `X`. `frameSum_dval` computes the
sum of `dval p X * dval p Y` over all frames.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix

namespace RechtReAMGM.DegreeSix.Core

/-- The number of injective maps that avoid `F` and agree with `q` on `dom`. -/
theorem card_pinned {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (dom : Finset ι) (F : Finset γ) (q : ι → γ) (hq : Set.InjOn q dom) (hF : ∀ i ∈ dom, q i ∉ F) :
    #{p : ι → γ | Function.Injective p ∧ (∀ i ∈ dom, p i = q i) ∧ ∀ i, p i ∉ F} =
      (Fintype.card γ - #F - #dom).descFactorial (Fintype.card ι - #dom) := by
  have hc : #(F ∪ dom.image q) = #F + #dom := by
    rw [card_union_of_disjoint, card_image_of_injOn hq]
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx'
    exact hF i hi hx
  have h1 : Fintype.card {i // i ∉ dom} = Fintype.card ι - #dom := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have h2 : Fintype.card {x // x ∉ F ∪ dom.image q} = Fintype.card γ - #F - #dom := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hc, Nat.sub_sub]
  rw [← h1, ← h2, ← Fintype.card_embedding_eq, ← card_univ]
  symm
  refine card_bij (fun g _ i => if h : i ∈ dom then q i else (g ⟨i, h⟩ : γ)) ?_ ?_ ?_
  · intro g _
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, ?_, ?_⟩
    · intro i j hij
      have hg : ∀ (i : ι) (hi : i ∉ dom) (j : ι), j ∈ dom → (g ⟨i, hi⟩ : γ) ≠ q j := by
        intro i hi j hj h
        exact (g ⟨i, hi⟩).2 (mem_union_right _ (mem_image.mpr ⟨j, hj, h.symm⟩))
      by_cases hi : i ∈ dom <;> by_cases hj : j ∈ dom <;> simp only [hi, hj, dite_true,
        dite_false] at hij
      · exact hq hi hj hij
      · exact absurd hij.symm (hg j hj i hi)
      · exact absurd hij (hg i hi j hj)
      · exact congrArg Subtype.val (g.injective (Subtype.ext hij))
    · intro i hi
      simp only [hi, dite_true]
    · intro i
      by_cases hi : i ∈ dom
      · simpa only [hi, dite_true] using hF i hi
      · simpa only [hi, dite_false] using fun h => (g ⟨i, hi⟩).2 (mem_union_left _ h)
  · intro g _ g' _ h
    ext ⟨i, hi⟩
    simpa only [hi, dite_false] using congrFun h i
  · intro p hp
    obtain ⟨-, hinj, hpin, hav⟩ := mem_filter.mp hp
    refine ⟨⟨fun i => ⟨p i, ?_⟩, fun i j h => ?_⟩, mem_univ _, ?_⟩
    · rw [mem_union, not_or]
      refine ⟨hav i, fun h => ?_⟩
      obtain ⟨j, hj, h⟩ := mem_image.mp h
      rw [← hpin j hj] at h
      exact i.2 (hinj h ▸ hj)
    · exact Subtype.ext (hinj (congrArg Subtype.val h))
    · funext i
      by_cases hi : i ∈ dom
      · simp only [hi, dite_true, hpin i hi]
      · simp only [hi, dite_false]
        rfl

/-- The case of tuples in `Fin n`. -/
theorem card_pinned_fin {m n : ℕ} (dom : Finset (Fin m)) (F : Finset (Fin n)) (q : Fin m → Fin n)
    (hq : Set.InjOn q dom) (hF : ∀ i ∈ dom, q i ∉ F) :
    #{p : Fin m → Fin n | Function.Injective p ∧ (∀ i ∈ dom, p i = q i) ∧ ∀ i, p i ∉ F} =
      (n - #F - #dom).descFactorial (m - #dom) := by
  have h := card_pinned dom F q hq hF
  rw [Fintype.card_fin, Fintype.card_fin] at h
  convert h

/-! ### Frames -/

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The sum of `f` over all frames of length `c` that avoid `b`. -/
def frameSum {V : Type*} [AddCommMonoid V] : ℕ → Finset γ → (List (γ × γ) → V) → V
  | 0, _, f => f []
  | c + 1, b, f => ∑ x, ∑ y, if x ∉ b ∧ y ∉ b ∧ x ≠ y then
      frameSum c (insert y (insert x b)) (fun p => f ((x, y) :: p)) else 0

theorem frameSum_sum {V ι : Type*} [AddCommMonoid V] (s : Finset ι) : ∀ (c : ℕ) (b : Finset γ)
    (f : ι → List (γ × γ) → V),
    frameSum c b (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, frameSum c b (f i)
  | 0, _, _ => rfl
  | c + 1, b, f => by
    simp only [frameSum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    split_ifs
    · exact (frameSum_sum s c _ fun i p => f i ((x, y) :: p)).symm
    · exact sum_const_zero

theorem frameSum_add {V : Type*} [AddCommMonoid V] (c : ℕ) (b : Finset γ)
    (f g : List (γ × γ) → V) :
    frameSum c b (fun p => f p + g p) = frameSum c b f + frameSum c b g := by
  have h := frameSum_sum (univ : Finset Bool) c b fun i => if i then f else g
  simpa using h

theorem frameSum_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (r : ℝ) : ∀ (c : ℕ)
    (b : Finset γ) (f : List (γ × γ) → V), frameSum c b (fun p => r • f p) = r • frameSum c b f
  | 0, _, _ => rfl
  | c + 1, b, f => by
    simp only [frameSum, smul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs
    · exact frameSum_smul r c _ fun p => f ((x, y) :: p)
    · exact (smul_zero r).symm

theorem frameSum_smul_const {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) : ∀ (c : ℕ)
    (b : Finset γ) (f : List (γ × γ) → ℝ), frameSum c b (fun p => f p • v) = frameSum c b f • v
  | 0, _, _ => rfl
  | c + 1, b, f => by
    simp only [frameSum, sum_smul]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs
    · exact frameSum_smul_const v c _ fun p => f ((x, y) :: p)
    · exact (zero_smul ℝ v).symm

theorem frameSum_posSemidef {d : ℕ} : ∀ (c : ℕ) (b : Finset γ) (f : List (γ × γ) → Mat d),
    (∀ p, (f p).PosSemidef) → (frameSum c b f).PosSemidef
  | 0, _, _, h => h []
  | c + 1, b, f, h => by
    refine Matrix.posSemidef_sum _ fun x _ => Matrix.posSemidef_sum _ fun y _ => ?_
    split_ifs
    · exact frameSum_posSemidef c _ _ fun p => h _
    · exact Matrix.PosSemidef.zero

/-- The value of a frame at a word. -/
def dval : List (γ × γ) → List γ → ℝ
  | [], [] => 1
  | (x, y) :: p, z :: X => ((if z = x then 1 else 0) - if z = y then 1 else 0) * dval p X
  | _, _ => 0

/-- The sum of `dval p X * dval p Y` over the frames of length `c` in `N` letters. -/
def gramVal (N c : ℕ) : Option ℕ → ℝ
  | none => 0
  | some q => (-1) ^ q * 2 ^ c * ((N - c - q).descFactorial (c - q) : ℕ)

omit [Fintype γ] in
theorem gramQ_card : ∀ (X Y : List γ) (q : ℕ), gramQ X Y = some q → X.Nodup → Y.Nodup →
    q ≤ X.length ∧ #(X.toFinset ∪ Y.toFinset) = X.length + q
  | [], [], q, h, _, _ => by simp_all [gramQ]
  | [], _ :: _, _, h, _, _ => by simp [gramQ] at h
  | _ :: _, [], _, h, _, _ => by simp [gramQ] at h
  | x :: X, y :: Y, q, h, hX, hY => by
    rw [List.nodup_cons] at hX hY
    by_cases hc : x ∈ Y ∨ y ∈ X
    · simp [gramQ, hc] at h
    cases hq : gramQ X Y with
    | none => simp [gramQ, hq] at h
    | some r =>
      obtain ⟨h1, h2⟩ := gramQ_card X Y r hq hX.2 hY.2
      simp only [gramQ, hc, hq, ite_false, Option.some.injEq] at h
      rw [not_or] at hc
      rw [List.toFinset_cons, List.toFinset_cons, List.length_cons, insert_union, union_insert]
      have hy : y ∉ X.toFinset ∪ Y.toFinset := by simp [hc.2, hY.1]
      by_cases hxy : x = y
      · subst hxy
        rw [insert_idem, card_insert_of_notMem hy, h2]
        simp only [ite_true] at h
        omega
      · have hx : x ∉ insert y (X.toFinset ∪ Y.toFinset) := by simp [hc.1, hX.1, hxy]
        rw [card_insert_of_notMem hx, card_insert_of_notMem hy, h2]
        simp only [hxy, ite_false] at h
        omega

theorem pair_sum (H : γ → γ → ℝ) (hH : ∀ x y, H x y = H y x) (z w : γ) :
    ∑ x, ∑ y, (((if z = x then 1 else 0) - if z = y then 1 else 0) *
        ((if w = x then 1 else 0) - if w = y then 1 else 0)) * H x y =
      2 * ((if z = w then ∑ y, H z y else 0) - H z w) := by
  have e : ∀ x y, (((if z = x then 1 else 0) - if z = y then 1 else 0) *
        ((if w = x then 1 else 0) - if w = y then 1 else 0)) * H x y =
      (if z = x then if w = x then H x y else 0 else 0) -
        (if z = x then if w = y then H x y else 0 else 0) -
        (if w = x then if z = y then H x y else 0 else 0) +
        (if z = y then if w = y then H x y else 0 else 0) := by
    intro x y
    split_ifs <;> simp
  have s1 : ∀ K : γ → γ → ℝ, ∑ x, ∑ y, (if z = x then if w = x then K x y else 0 else 0) =
      if z = w then ∑ y, K z y else 0 := by
    intro K
    rw [sum_eq_single z (fun x _ hx => by simp [hx.symm]) (by simp)]
    by_cases h : z = w <;> simp [h, eq_comm]
  have s2 : ∀ z w : γ, ∑ x, ∑ y, (if z = x then if w = y then H x y else 0 else 0) = H z w := by
    intro z w
    rw [sum_eq_single z (fun x _ hx => by simp [hx.symm]) (by simp)]
    simp
  have s4 : ∑ x, ∑ y, (if z = y then if w = y then H x y else 0 else 0) =
      if z = w then ∑ y, H z y else 0 := by
    rw [sum_comm, s1 fun x y => H y x]
    simp only [hH]
  simp only [e, sum_add_distrib, sum_sub_distrib]
  rw [s1, s2, s2 w z, s4, hH w z]
  ring

theorem frameSum_dval : ∀ (c : ℕ) (b : Finset γ) (X Y : List γ), X.length = c → Y.length = c →
    X.Nodup → Y.Nodup → frameSum c b (fun p => dval p X * dval p Y) =
      if (∀ x ∈ X, x ∉ b) ∧ ∀ y ∈ Y, y ∉ b then
        gramVal (Fintype.card γ - #b) c (gramQ X Y) else 0
  | 0, b, X, Y, hX, hY, _, _ => by
    rw [List.length_eq_zero_iff] at hX hY
    subst hX hY
    simp [frameSum, dval, gramQ, gramVal]
  | c + 1, b, [], _, hX, _, _, _ => by simp at hX
  | c + 1, b, _ :: _, [], _, hY, _, _ => by simp at hY
  | c + 1, b, z :: X, w :: Y, hX, hY, hX', hY' => by
    rw [List.length_cons, Nat.add_right_cancel_iff] at hX hY
    rw [List.nodup_cons] at hX' hY'
    have ih := fun b => frameSum_dval c b X Y hX hY hX'.2 hY'.2
    set V : ℝ := gramVal (Fintype.card γ - (#b + 2)) c (gramQ X Y) with hV
    set A : Prop := (∀ x ∈ X, x ∉ b) ∧ ∀ y ∈ Y, y ∉ b with hA
    set H : γ → γ → ℝ := fun x y =>
      if (x ∉ b ∧ y ∉ b ∧ x ≠ y) ∧ A ∧ (x ∉ X ∧ x ∉ Y) ∧ y ∉ X ∧ y ∉ Y then V else 0 with hHd
    have hH : ∀ x y, H x y = H y x := by
      intro x y
      simp only [hHd]
      refine if_congr ?_ rfl rfl
      tauto
    have e : frameSum (c + 1) b (fun p => dval p (z :: X) * dval p (w :: Y)) =
        ∑ x, ∑ y, (((if z = x then 1 else 0) - if z = y then 1 else 0) *
          ((if w = x then 1 else 0) - if w = y then 1 else 0)) * H x y := by
      rw [frameSum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h : x ∉ b ∧ y ∉ b ∧ x ≠ y
      · have h1 : (fun p => dval ((x, y) :: p) (z :: X) * dval ((x, y) :: p) (w :: Y)) =
            fun p => (((if z = x then 1 else 0) - if z = y then 1 else 0) *
              ((if w = x then 1 else 0) - if w = y then 1 else 0) : ℝ) •
                (dval p X * dval p Y) := by
          funext p
          simp only [dval, smul_eq_mul]
          ring
        have h2 : #(insert y (insert x b)) = #b + 2 := by
          rw [card_insert_of_notMem (by simp [h.2.1, Ne.symm h.2.2]), card_insert_of_notMem h.1]
        rw [ite_eq_left h, h1, frameSum_smul, smul_eq_mul, ih, h2]
        congr 1
        simp only [hHd]
        refine if_congr ?_ rfl rfl
        simp only [hA, mem_insert, not_or]
        constructor
        · rintro ⟨h3, h4⟩
          exact ⟨h, ⟨fun a ha => (h3 a ha).2.2, fun a ha => (h4 a ha).2.2⟩,
            ⟨fun h5 => (h3 x h5).2.1 rfl, fun h5 => (h4 x h5).2.1 rfl⟩,
            fun h5 => (h3 y h5).1 rfl, fun h5 => (h4 y h5).1 rfl⟩
        · rintro ⟨-, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩
          exact ⟨fun a ha => ⟨fun h => h7 (h ▸ ha), fun h => h5 (h ▸ ha), h3 a ha⟩,
            fun a ha => ⟨fun h => h8 (h ▸ ha), fun h => h6 (h ▸ ha), h4 a ha⟩⟩
      · rw [ite_eq_right h]
        simp only [hHd, h, false_and, ite_false, mul_zero]
    rw [e, pair_sum H hH]
    have hcond : ((∀ x ∈ z :: X, x ∉ b) ∧ ∀ y ∈ w :: Y, y ∉ b) ↔ z ∉ b ∧ w ∉ b ∧ A := by
      simp only [hA, List.forall_mem_cons]
      tauto
    rw [if_congr hcond rfl rfl]
    by_cases h : z ∉ b ∧ w ∉ b ∧ A
    swap
    · rw [ite_eq_right h]
      have h1 : H z w = 0 := ite_eq_right fun h' => h ⟨h'.1.1, h'.1.2.1, h'.2.1⟩
      rw [h1]
      split_ifs with hzw
      · subst hzw
        have h2 : ∀ y, H z y = 0 := fun y => ite_eq_right fun h' => h ⟨h'.1.1, h'.1.1, h'.2.1⟩
        simp [h2]
      · simp
    rw [ite_eq_left h]
    by_cases hc : z ∈ Y ∨ w ∈ X
    · have h1 : H z w = 0 := ite_eq_right fun h' => by
        rcases hc with hc | hc
        · exact h'.2.2.1.2 hc
        · exact h'.2.2.2.1 hc
      rw [h1]
      simp only [gramQ, hc, ite_true, gramVal]
      split_ifs with hzw
      · subst hzw
        have h2 : ∀ y, H z y = 0 := fun y => ite_eq_right fun h' => by
          rcases hc with hc | hc
          · exact h'.2.2.1.2 hc
          · exact h'.2.2.1.1 hc
        simp [h2]
      · simp
    cases hq : gramQ X Y with
    | none =>
      have hV0 : V = 0 := by rw [hV, hq, gramVal]
      have h2 : ∀ x y, H x y = 0 := fun x y => by simp only [hHd, hV0, ite_self]
      simp [h2, gramQ, hc, hq, gramVal]
    | some q =>
      obtain ⟨h1, h2⟩ := gramQ_card X Y q hq hX'.2 hY'.2
      rw [hX] at h1 h2
      rw [not_or] at hc
      by_cases hzw : z = w
      · subst hzw
        have h3 : H z z = 0 := ite_eq_right fun h' => h'.1.2.2 rfl
        have hdis : Disjoint (insert z b) (X.toFinset ∪ Y.toFinset) := by
          rw [disjoint_right]
          intro a ha
          rw [mem_union, List.mem_toFinset, List.mem_toFinset] at ha
          rw [mem_insert, not_or]
          rcases ha with ha | ha
          · exact ⟨fun h => hX'.1 (h ▸ ha), h.2.2.1 a ha⟩
          · exact ⟨fun h => hY'.1 (h ▸ ha), h.2.2.2 a ha⟩
        have h4 : ∑ y, H z y = (Fintype.card γ - (#b + 1 + (c + q)) : ℕ) * V := by
          have h5 : ∀ y, H z y =
              if y ∈ (insert z b ∪ (X.toFinset ∪ Y.toFinset))ᶜ then V else 0 := by
            intro y
            refine if_congr ?_ rfl rfl
            simp only [mem_compl, mem_union, mem_insert, List.mem_toFinset, not_or]
            constructor
            · rintro ⟨⟨-, h5, h6⟩, -, -, h7, h8⟩
              exact ⟨⟨h6.symm, h5⟩, h7, h8⟩
            · rintro ⟨⟨h6, h5⟩, h7, h8⟩
              exact ⟨⟨h.1, h5, Ne.symm h6⟩, h.2.2, ⟨hX'.1, hY'.1⟩, h7, h8⟩
          simp only [h5]
          rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_compl,
            card_union_of_disjoint hdis, card_insert_of_notMem h.1, h2]
        rw [ite_eq_left rfl, h3, h4, hV, hq]
        simp only [gramQ, hq, hX'.1, hY'.1, or_self, ite_false, ite_true, gramVal]
        have h6 : Fintype.card γ - (#b + 2) - c - q = Fintype.card γ - (#b + 1 + (c + q)) - 1 := by
          omega
        have h7 : Fintype.card γ - #b - (c + 1) - q = Fintype.card γ - (#b + 1 + (c + q)) := by
          omega
        rw [h6, h7, show c + 1 - q = c - q + 1 by omega]
        generalize Fintype.card γ - (#b + 1 + (c + q)) = m
        cases m with
        | zero => simp
        | succ m =>
          rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
          push_cast
          ring
      · have h3 : H z w = V := ite_eq_left
          ⟨⟨h.1, h.2.1, hzw⟩, h.2.2, ⟨hX'.1, hc.1⟩, hc.2, hY'.1⟩
        rw [ite_eq_right hzw, h3, hV, hq]
        simp only [gramQ, hq, hc, or_self, ite_false, hzw, gramVal]
        rw [show Fintype.card γ - (#b + 2) - c - q = Fintype.card γ - #b - (c + 1) - (q + 1) by
          omega, show c + 1 - (q + 1) = c - q by omega]
        ring

end RechtReAMGM.DegreeSix.Core
