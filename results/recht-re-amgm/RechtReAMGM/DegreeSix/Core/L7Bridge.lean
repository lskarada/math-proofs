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

Port of Bailian He's AutoMath/RechtReL7Core/L7Bridge.lean. Local module names.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import RechtReAMGM.DegreeSix.Core.Family
public import RechtReAMGM.DegreeSix.Core.WordOp

/-!
# The frame bridge

A kernel `K` on words is given by polynomials in `s = n - n₀` that depend only on the pattern of the
pair of words. If on every pattern
`D * K (u, v) = ∑ F, E F * ∑ i j, M F i j * ∑ p, φ i (p, u) * φ j (p, v)`,
where `p` runs over frames and `φ i` are the features of the family `F`, and if all matrices `M F`
define positive forms, then `∑ u v, K (u, v) • ((Z u)ᴴ * X * Z v)` is positive semidefinite for
every positive semidefinite `X`. No representation theory is used.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix

namespace RechtReAMGM.DegreeSix.Core

/-- What is required of a family besides the frame identity: `n` is the number of letters and `h`
the number of marked letters. -/
structure Fam.Good (F : Fam) (h n : ℕ) (s : ℝ) : Prop where
  wf : F.wf h = true
  card : h + 2 * F.c ≤ n
  scalar : 0 ≤ ZPoly.evalR F.E s
  pos : F.Pos s

/-- A check of a long list may be split into chunks. -/
theorem all_of_chunks {α : Type*} (f : α → Bool) (l : List α) (k m : ℕ) (hl : l.length ≤ m * k)
    (h : ∀ c < m, ((l.drop (c * k)).take k).all f = true) : l.all f = true := by
  induction m generalizing l with
  | zero =>
    rw [Nat.zero_mul, Nat.le_zero, List.length_eq_zero_iff] at hl
    simp [hl]
  | succ m ih =>
    rw [← List.take_append_drop k l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 m.succ_pos, ih _ ?_ fun c hc => ?_⟩
    · rw [List.length_drop]
      rw [Nat.succ_mul] at hl
      omega
    · have h' := h (c + 1) (Nat.succ_lt_succ hc)
      rwa [List.drop_drop, show k + c * k = (c + 1) * k by ring]

section

variable {γ : Type*} [DecidableEq γ]

/-- A pair of words is an injective renaming of its label strings. -/
theorem kval_eq_labels {b : List γ} (hb : b.Nodup) (u v : List γ) :
    ∃ (f : γ → ℕ) (A : Set γ), A.InjOn f ∧ (∀ x ∈ b, x ∈ A) ∧ (∀ x ∈ u, x ∈ A) ∧
      (∀ x ∈ v, x ∈ A) ∧ b.map f = List.range b.length ∧ (u ++ v).map f = canonFrom b (u ++ v) := by
  refine ⟨fun x => (seen b (u ++ v)).idxOf x, {x | x ∈ seen b (u ++ v)}, injOn_idxOf _,
    fun x hx => (prefix_seen _ b).subset hx, fun x hx => mem_seen_of_mem _ b ?_,
    fun x hx => mem_seen_of_mem _ b ?_, map_idxOf_self hb (prefix_seen _ b),
    (canonFrom_eq_map _ b).symm⟩
  · exact List.mem_append_left v hx
  · exact List.mem_append_right u hx

/-- The frame identity on label strings gives the frame identity on words. -/
theorem star_words {t : IntTree} {D : ZPoly} {Fs : List Fam} {n₀ : ℤ} {b : List γ} {L : ℕ}
    (hb : b.Nodup) (h : StarOk t D Fs n₀ b.length L) {u v : List γ} (hu : u.length ≤ L)
    (hv : v.length ≤ L) (s : ℝ) :
    ZPoly.evalR D s * ZPoly.evalR (kval t b u v) s =
      ZPoly.evalR (starRHS (n₀ - Int.ofNat b.length) b u v Fs) s := by
  obtain ⟨f, A, hf, hbA, huA, hvA, hbf, hw⟩ := kval_eq_labels hb u v
  have hmem : (u ++ v).map f ∈ rgsFrom (u.length + v.length) b.length := by
    rw [hw, ← List.length_append]
    exact canonFrom_mem _ _
  have h1 := List.all_eq_true.mp (h u.length hu v.length hv) _ hmem
  have e1 : ((u ++ v).map f).take u.length = u.map f := by simp
  have e2 : ((u ++ v).map f).drop u.length = v.map f := by simp
  rw [e1, e2, starCheck, ← hbf, kval_map hf t b u v hbA huA hvA,
    starRHS_map hf _ b u v hbA huA hvA] at h1
  rw [← ZPoly.evalR_mul]
  exact ZPoly.eqv_sound _ _ s h1

end

section

variable {γ : Type*} [Fintype γ] [DecidableEq γ] {d : ℕ}

theorem starRHS_posSemidef {a : ℤ} {b : List γ} {s : ℝ} (hb : b.Nodup)
    (hs : s + a + b.length = Fintype.card γ) (W : Finset (List γ)) {X : Mat d} (hX : X.PosSemidef)
    (Z : List γ → Mat d) : ∀ Fs : List Fam, (∀ F ∈ Fs, F.Good b.length (Fintype.card γ) s) →
    (∑ u ∈ W, ∑ v ∈ W, ZPoly.evalR (starRHS a b u v Fs) s • ((Z u)ᴴ * X * Z v)).PosSemidef
  | [], _ => by simpa [starRHS] using Matrix.PosSemidef.zero
  | F :: Fs, h => by
    have ih := starRHS_posSemidef hb hs W hX Z Fs fun F hF => h F (List.mem_cons_of_mem _ hF)
    obtain ⟨hwf, hc, hE, hpos⟩ := h F List.mem_cons_self
    have hwf' : ∀ i : Fin F.feats.length, F.feats[i].wf b.length F.c = true := fun i =>
      List.all_eq_true.mp hwf _ (List.getElem_mem i.2)
    simp only [starRHS, ZPoly.evalR_add, ZPoly.evalR_mul, add_smul, sum_add_distrib]
    refine Matrix.PosSemidef.add ?_ ih
    have e : ∑ u ∈ W, ∑ v ∈ W, (ZPoly.evalR F.E s * ZPoly.evalR (matZ a (canonFrom b u)
          (canonFrom b v) u v F.feats F.feats F.M) s) • ((Z u)ᴴ * X * Z v) =
        ZPoly.evalR F.E s • frameSum F.c b.toFinset fun p =>
          ∑ i : Fin F.feats.length, ∑ j : Fin F.feats.length, ZPoly.evalR (pentry F.M i j) s •
            ((∑ u ∈ W, featR b F.feats[i] p u • Z u)ᴴ * X *
              ∑ v ∈ W, featR b F.feats[j] p v • Z v) := by
      simp only [form_pullback W (fun i j : Fin F.feats.length => ZPoly.evalR (pentry F.M i j) s),
        frameSum_sum, frameSum_smul_const, smul_sum, smul_smul]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      congr 2
      rw [evalR_matZ]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [evalR_Egram hb hs hc (hwf' i) (hwf' j), ← smul_eq_mul, ← frameSum_smul]
      congr 1
      funext p
      rw [smul_eq_mul, mul_assoc]
    rw [e]
    exact (frameSum_posSemidef _ _ _ fun p => hpos d X hX _).smul hE

/-- **The frame bridge.** The letters are the elements of `γ`, those of `b` are marked, and
`s = n - n₀` for the number `n` of letters. -/
theorem frame_bridge_opPSD {t : IntTree} {D : ZPoly} {Fs : List Fam} {n₀ L : ℕ} {b : List γ}
    (hb : b.Nodup) (hstar : StarOk t D Fs n₀ b.length L)
    (hD : 0 < ZPoly.evalR D ((Fintype.card γ : ℝ) - n₀))
    (hF : ∀ F ∈ Fs, F.Good b.length (Fintype.card γ) ((Fintype.card γ : ℝ) - n₀))
    {X : Mat d} (hX : X.PosSemidef) (Z : List γ → Mat d) :
    (∑ u ∈ words γ L, ∑ v ∈ words γ L,
      ZPoly.evalR (kval t b u v) ((Fintype.card γ : ℝ) - n₀) • ((Z u)ᴴ * X * Z v)).PosSemidef := by
  set s : ℝ := (Fintype.card γ : ℝ) - n₀ with hs
  have h := (starRHS_posSemidef (a := (n₀ : ℤ) - Int.ofNat b.length) hb (by
    rw [hs]
    push_cast
    simp only [Int.ofNat_eq_natCast]
    push_cast
    ring) (words γ L) hX Z Fs hF).smul (inv_nonneg.mpr hD.le)
  convert h using 1
  simp only [smul_sum, smul_smul]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  rw [← star_words hb hstar (mem_words.mp hu) (mem_words.mp hv) s, inv_mul_cancel_left₀ hD.ne']

end

section

variable {n d : ℕ}

/-- The part of the certificate with middle factor `A₀`. -/
theorem frame_bridge_K0 {t : IntTree} {D : ZPoly} {Fs : List Fam} {n₀ L : ℕ}
    (hstar : StarOk t D Fs n₀ 0 L) (hD : 0 < ZPoly.evalR D ((n : ℝ) - n₀))
    (hF : ∀ F ∈ Fs, F.Good 0 n ((n : ℝ) - n₀)) (A : Fin n → Mat d) {A₀ : Mat d}
    (hA₀ : A₀.PosSemidef) :
    (∑ u ∈ words (Fin n) L, ∑ v ∈ words (Fin n) L,
      ZPoly.evalR (kval t [] u v) ((n : ℝ) - n₀) •
        ((wordOp A u)ᴴ * A₀ * wordOp A v)).PosSemidef := by
  have h := frame_bridge_opPSD (γ := Fin n) (b := []) List.nodup_nil hstar
    (by rwa [Fintype.card_fin])
    (by simpa only [Fintype.card_fin, List.length_nil] using hF) hA₀ (wordOp A)
  rwa [Fintype.card_fin] at h

/-- The part of the certificate with middle factors `A k`; the letter `k` is marked. -/
theorem frame_bridge_K1 {t : IntTree} {D : ZPoly} {Fs : List Fam} {n₀ L : ℕ}
    (hstar : StarOk t D Fs n₀ 1 L) (hD : 0 < ZPoly.evalR D ((n : ℝ) - n₀))
    (hF : ∀ F ∈ Fs, F.Good 1 n ((n : ℝ) - n₀)) {A : Fin n → Mat d} (hA : ∀ i, (A i).PosSemidef) :
    (∑ k, ∑ u ∈ words (Fin n) L, ∑ v ∈ words (Fin n) L,
      ZPoly.evalR (kval t [k] u v) ((n : ℝ) - n₀) •
        ((wordOp A u)ᴴ * A k * wordOp A v)).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun k _ => ?_
  have h := frame_bridge_opPSD (γ := Fin n) (b := [k]) (List.nodup_singleton k) hstar
    (by rwa [Fintype.card_fin])
    (by simpa only [Fintype.card_fin, List.length_singleton] using hF) (hA k) (wordOp A)
  rwa [Fintype.card_fin] at h

end

end RechtReAMGM.DegreeSix.Core
