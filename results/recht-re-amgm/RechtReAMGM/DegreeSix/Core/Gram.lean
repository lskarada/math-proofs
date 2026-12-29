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

Port of Bailian He's AutoMath/RechtReL7Core/Gram.lean. Local module names.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import RechtReAMGM.DegreeSix.Core.Count
public import RechtReAMGM.DegreeSix.Core.RGS

/-!
# Features and their Gram polynomials

A feature is a pattern together with a formal combination of position lists. At a frame `p` it
defines a function of words: zero unless the word has the pattern, and otherwise the combination of
the values of `p` at the letters in the listed positions. The sum over all frames of a product of
two features is a polynomial in the number of letters, computed here by list operations.
-/

@[expose] public section

open Finset

namespace RechtReAMGM.DegreeSix.Core

section Defs

variable {β : Type*} [DecidableEq β]

/-- The Gram polynomial of two features at two words. -/
def Egram (a : ℤ) (b u v : List β) (f g : Feat) : ZPoly :=
  if canonFrom b u = f.pat ∧ canonFrom b v = g.pat then termsZ a u v g.terms f.terms else []

end Defs

/-! ### Renaming -/

section Map

variable {β γ : Type*}

theorem pick_map (f : β → γ) (u : List β) : ∀ pos, pick (u.map f) pos = (pick u pos).map f
  | [] => rfl
  | i :: pos => by
    rw [pick, pick, pick_map f u pos, List.getElem?_map]
    cases u[i]? <;> rfl

theorem mem_of_mem_pick {u : List β} {x : β} : ∀ pos, x ∈ pick u pos → x ∈ u
  | [], h => by simp [pick] at h
  | i :: pos, h => by
    rw [pick] at h
    cases hi : u[i]? with
    | none => exact mem_of_mem_pick pos (by simpa [hi] using h)
    | some y =>
      simp only [hi, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_of_getElem? hi
      · exact mem_of_mem_pick pos h

variable [DecidableEq β] [DecidableEq γ] {f : β → γ} {A : Set β}

theorem gramQ_map (hf : A.InjOn f) : ∀ X Y : List β, (∀ x ∈ X, x ∈ A) → (∀ y ∈ Y, y ∈ A) →
    gramQ (X.map f) (Y.map f) = gramQ X Y
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: X, y :: Y, hX, hY => by
    rw [List.forall_mem_cons] at hX hY
    simp only [List.map_cons, gramQ, gramQ_map hf X Y hX.2 hY.2, mem_map_of_injOn hf hX.1 hY.2,
      mem_map_of_injOn hf hY.1 hX.2, hf.eq_iff hX.1 hY.1]

theorem gramZ_map (hf : A.InjOn f) (a : ℤ) (X Y : List β) (hX : ∀ x ∈ X, x ∈ A)
    (hY : ∀ y ∈ Y, y ∈ A) : gramZ a (X.map f) (Y.map f) = gramZ a X Y := by
  simp only [gramZ, gramQ_map hf X Y hX hY, List.length_map]

theorem termZ_map (hf : A.InjOn f) (a : ℤ) (X v : List β) (hX : ∀ x ∈ X, x ∈ A)
    (hv : ∀ y ∈ v, y ∈ A) : ∀ ts, termZ a (X.map f) (v.map f) ts = termZ a X v ts
  | [] => rfl
  | t :: ts => by
    rw [termZ, termZ, termZ_map hf a X v hX hv ts, pick_map,
      gramZ_map hf a X _ hX fun y hy => hv y (mem_of_mem_pick _ hy)]

theorem termsZ_map (hf : A.InjOn f) (a : ℤ) (u v : List β) (hu : ∀ x ∈ u, x ∈ A)
    (hv : ∀ y ∈ v, y ∈ A) (tb : List (ℤ × List ℕ)) :
    ∀ ts, termsZ a (u.map f) (v.map f) tb ts = termsZ a u v tb ts
  | [] => rfl
  | t :: ts => by
    rw [termsZ, termsZ, termsZ_map hf a u v hu hv tb ts, pick_map,
      termZ_map hf a _ v (fun y hy => hu y (mem_of_mem_pick _ hy)) hv]

theorem rowZ_map (hf : A.InjOn f) (a : ℤ) (pv : List ℕ) (u v : List β) (hu : ∀ x ∈ u, x ∈ A)
    (hv : ∀ y ∈ v, y ∈ A) (ta : List (ℤ × List ℕ)) :
    ∀ gs ms, rowZ a pv (u.map f) (v.map f) ta gs ms = rowZ a pv u v ta gs ms
  | [], _ => by simp [rowZ]
  | _ :: _, [] => by simp [rowZ]
  | g :: gs, m :: ms => by
    simp only [rowZ, rowZ_map hf a pv u v hu hv ta gs ms, termsZ_map hf a u v hu hv]

theorem matZ_map (hf : A.InjOn f) (a : ℤ) (pu pv : List ℕ) (u v : List β) (hu : ∀ x ∈ u, x ∈ A)
    (hv : ∀ y ∈ v, y ∈ A) (gs : List Feat) :
    ∀ fs rs, matZ a pu pv (u.map f) (v.map f) gs fs rs = matZ a pu pv u v gs fs rs
  | [], _ => by simp [matZ]
  | _ :: _, [] => by simp [matZ]
  | g :: fs, r :: rs => by
    simp only [matZ, matZ_map hf a pu pv u v hu hv gs fs rs, rowZ_map hf a pv u v hu hv]

theorem starRHS_map (hf : A.InjOn f) (a : ℤ) (b u v : List β) (hb : ∀ x ∈ b, x ∈ A)
    (hu : ∀ x ∈ u, x ∈ A) (hv : ∀ y ∈ v, y ∈ A) :
    ∀ Fs, starRHS a (b.map f) (u.map f) (v.map f) Fs = starRHS a b u v Fs
  | [] => rfl
  | F :: Fs => by
    rw [starRHS, starRHS, starRHS_map hf a b u v hb hu hv Fs, matZ_map hf a _ _ u v hu hv,
      canonFrom_map hf u b hb hu, canonFrom_map hf v b hb hv]

end Map

/-! ### Values -/

section Values

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The value of a combination of position lists at a frame and a word. -/
def termsR (p : List (γ × γ)) (u : List γ) : List (ℤ × List ℕ) → ℝ
  | [] => 0
  | t :: ts => t.1 * dval p (pick u t.2) + termsR p u ts

/-- The value of a feature at a frame and a word. -/
def featR (b : List γ) (f : Feat) (p : List (γ × γ)) (u : List γ) : ℝ :=
  if canonFrom b u = f.pat then termsR p u f.terms else 0

/-- All position lists select `c` different letters outside `b`. -/
def TermsOk (b : List γ) (c : ℕ) (u : List γ) (ts : List (ℤ × List ℕ)) : Prop :=
  ∀ t ∈ ts, (pick u t.2).length = c ∧ (pick u t.2).Nodup ∧ ∀ x ∈ pick u t.2, x ∉ b

theorem sgn_eq : ∀ q : ℕ, ((sgn q : ℤ) : ℝ) = (-1) ^ q
  | 0 => by simp [sgn]
  | q + 1 => by
    have h : sgn (q + 1) = -sgn q := rfl
    rw [h, Int.cast_neg, sgn_eq q, pow_succ]
    ring

variable {b : List γ} {c : ℕ} {a : ℤ} {s : ℝ}

theorem evalR_gramZ (hb : b.Nodup) (hs : s + a + b.length = Fintype.card γ)
    (hc : b.length + 2 * c ≤ Fintype.card γ) {X Y : List γ} (hX : X.length = c) (hY : Y.length = c)
    (hX' : X.Nodup) (hY' : Y.Nodup) (hXb : ∀ x ∈ X, x ∉ b) (hYb : ∀ y ∈ Y, y ∉ b) :
    ZPoly.evalR (gramZ a X Y) s =
      frameSum c b.toFinset fun p => dval p X * dval p Y := by
  rw [frameSum_dval c b.toFinset X Y hX hY hX' hY', ite_eq_left (by simpa using ⟨hXb, hYb⟩),
    List.toFinset_card_of_nodup hb, gramZ]
  cases hq : gramQ X Y with
  | none => simp [gramVal]
  | some q =>
    have h1 := (gramQ_card X Y q hq hX' hY').1
    rw [hX] at h1
    have e : ((Int.mul (sgn q) (Int.ofNat (Nat.pow 2 X.length)) : ℤ) : ℝ) = (-1) ^ q * 2 ^ c := by
      have : Int.mul (sgn q) (Int.ofNat (Nat.pow 2 X.length)) = sgn q * ((2 ^ X.length : ℕ) : ℤ) :=
        rfl
      rw [this, hX, Int.cast_mul, sgn_eq]
      push_cast
      ring
    dsimp only
    rw [ZPoly.evalR_smul, e, gramVal, hX,
      ZPoly.evalR_ffact_natCast (Fintype.card γ - b.length - c - q)]
    have h2 : b.length + c + q ≤ Fintype.card γ := by omega
    rw [Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (by omega), ← hs]
    push_cast
    simp only [Int.ofNat_eq_natCast]
    push_cast
    ring

theorem evalR_termZ (hb : b.Nodup) (hs : s + a + b.length = Fintype.card γ)
    (hc : b.length + 2 * c ≤ Fintype.card γ) {X : List γ} (hX : X.length = c)
    (hX' : X.Nodup) (hXb : ∀ x ∈ X, x ∉ b) (v : List γ) : ∀ ts, TermsOk b c v ts →
    ZPoly.evalR (termZ a X v ts) s = frameSum c b.toFinset fun p => dval p X * termsR p v ts
  | [], _ => by
    have h := frameSum_smul (0 : ℝ) c b.toFinset fun _ => (0 : ℝ)
    simp only [smul_eq_mul, mul_zero, zero_mul] at h
    simp only [termZ, termsR, mul_zero, h, ZPoly.evalIn_nil]
  | t :: ts, h => by
    obtain ⟨h1, h2, h3⟩ := h t List.mem_cons_self
    rw [termZ, ZPoly.evalR_add, ZPoly.evalR_smul, evalR_gramZ hb hs hc hX h1 hX' h2 hXb h3,
      evalR_termZ hb hs hc hX hX' hXb v ts fun t ht => h t (List.mem_cons_of_mem _ ht),
      ← smul_eq_mul, ← frameSum_smul, ← frameSum_add]
    congr 1
    funext p
    simp only [termsR, smul_eq_mul]
    ring

theorem evalR_termsZ (hb : b.Nodup) (hs : s + a + b.length = Fintype.card γ)
    (hc : b.length + 2 * c ≤ Fintype.card γ) (u v : List γ) {tb : List (ℤ × List ℕ)}
    (hv : TermsOk b c v tb) : ∀ ts, TermsOk b c u ts →
    ZPoly.evalR (termsZ a u v tb ts) s =
      frameSum c b.toFinset fun p => termsR p u ts * termsR p v tb
  | [], _ => by
    have h := frameSum_smul (0 : ℝ) c b.toFinset fun _ => (0 : ℝ)
    simp only [smul_eq_mul, mul_zero, zero_mul] at h
    simp only [termsZ, termsR, zero_mul, h, ZPoly.evalIn_nil]
  | t :: ts, h => by
    obtain ⟨h1, h2, h3⟩ := h t List.mem_cons_self
    rw [termsZ, ZPoly.evalR_add, ZPoly.evalR_smul, evalR_termZ hb hs hc h1 h2 h3 v tb hv,
      evalR_termsZ hb hs hc u v hv ts fun t ht => h t (List.mem_cons_of_mem _ ht),
      ← smul_eq_mul, ← frameSum_smul, ← frameSum_add]
    congr 1
    funext p
    simp only [termsR, smul_eq_mul]
    ring

omit [Fintype γ] in
/-- A well-formed feature selects different unmarked letters in every word with its pattern. -/
theorem Feat.wf_sound {f : Feat} (hf : f.wf b.length c = true) {u : List γ}
    (hu : canonFrom b u = f.pat) : TermsOk b c u f.terms := by
  intro t ht
  have h := List.all_eq_true.mp hf t ht
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [← hu, canonFrom_eq_map, pick_map] at h1 h2 h3
  refine ⟨by simpa using h1, h3.of_map, fun x hx hxb => ?_⟩
  have h4 := Nat.le_of_ble_eq_true (h2 _ (List.mem_map_of_mem hx))
  rw [idxOf_eq_of_prefix (prefix_seen u b) hxb] at h4
  exact absurd (List.idxOf_lt_length_iff.mpr hxb) (not_lt.mpr h4)

/-- The Gram polynomial of two features is the sum over frames of the product of their values. -/
theorem evalR_Egram (hb : b.Nodup) (hs : s + a + b.length = Fintype.card γ)
    (hc : b.length + 2 * c ≤ Fintype.card γ) {f g : Feat} (hf : f.wf b.length c = true)
    (hg : g.wf b.length c = true) (u v : List γ) :
    ZPoly.evalR (Egram a b u v f g) s =
      frameSum c b.toFinset fun p => featR b f p u * featR b g p v := by
  have h0 := frameSum_smul (0 : ℝ) c b.toFinset fun _ => (0 : ℝ)
  simp only [smul_eq_mul, mul_zero, zero_mul] at h0
  by_cases hu : canonFrom b u = f.pat
  · by_cases hv : canonFrom b v = g.pat
    · simp only [Egram, featR, hu, hv, and_self, ite_true]
      exact evalR_termsZ hb hs hc u v (g.wf_sound hg hv) _ (f.wf_sound hf hu)
    · simp only [Egram, featR, hv, and_false, ite_false, mul_zero, h0, ZPoly.evalIn_nil]
  · simp only [Egram, featR, hu, false_and, ite_false, zero_mul, h0, ZPoly.evalIn_nil]

omit [Fintype γ] in
theorem evalR_rowZ (u v : List γ) {f : Feat} (hu : canonFrom b u = f.pat) :
    ∀ (gs : List Feat) (ms : List ZPoly),
    ZPoly.evalR (rowZ a (canonFrom b v) u v f.terms gs ms) s =
      ∑ j : Fin gs.length, ZPoly.evalR (ms.getD j []) s * ZPoly.evalR (Egram a b u v f gs[j]) s
  | [], _ => by simp [rowZ]
  | _ :: _, [] => by simp [rowZ]
  | g :: gs, m :: ms => by
    have ih := evalR_rowZ u v hu gs ms
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := gs.length) _).symm
    simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
      Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at ih ⊢
    rw [← ih, rowZ]
    by_cases hg : g.pat = canonFrom b v
    · rw [ite_eq_left hg, ZPoly.evalR_add, ZPoly.evalR_mul, Egram, ite_eq_left ⟨hu, hg.symm⟩,
        mul_comm]
    · rw [ite_eq_right hg, Egram, ite_eq_right fun h => hg h.2.symm]
      simp

omit [Fintype γ] in
theorem evalR_matZ (u v : List γ) (gs : List Feat) : ∀ (fs : List Feat) (rs : PMat),
    ZPoly.evalR (matZ a (canonFrom b u) (canonFrom b v) u v gs fs rs) s =
      ∑ i : Fin fs.length, ∑ j : Fin gs.length,
        ZPoly.evalR (pentry rs i j) s * ZPoly.evalR (Egram a b u v fs[i] gs[j]) s
  | [], _ => by simp [matZ]
  | _ :: _, [] => by simp [matZ, pentry]
  | f :: fs, r :: rs => by
    have ih := evalR_matZ u v gs fs rs
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := fs.length) _).symm
    simp only [pentry, Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
      Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at ih ⊢
    rw [← ih, matZ]
    by_cases hf : f.pat = canonFrom b u
    · rw [ite_eq_left hf, ZPoly.evalR_add, evalR_rowZ u v hf.symm]
      rfl
    · rw [ite_eq_right hf]
      have h : ∀ j : Fin gs.length, Egram a b u v f gs[(j : ℕ)] = [] := fun j =>
        ite_eq_right fun h => hf h.1.symm
      simp [h]

end Values

end RechtReAMGM.DegreeSix.Core
