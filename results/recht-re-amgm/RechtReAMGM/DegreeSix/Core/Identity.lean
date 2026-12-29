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

Port of Bailian He's AutoMath/RechtReL7Core/Identity.lean. Local module names.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import RechtReAMGM.DegreeSix.Core.Norm
public import RechtReAMGM.DegreeSix.Core.WordOp

/-!
# The word identity

Two kernels `K₀` and `K₁` on words of length at most `L` define the element
`∑ u v, K₀ u v • (uᴴ * (1 - ∑ i, A i) * v) + ∑ k u v, K₁ u v • (uᴴ * A k * v)`.
Its coefficient at a word is a sum over the positions at which the word can be cut. If the
coefficients are `Q` at the empty word, `R` at the words with `m` different letters, and zero
otherwise, which is a finite check on patterns, then the element equals `Q + R • distinctSum m A`.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix

namespace RechtReAMGM.DegreeSix.Core

section

variable {γ : Type*} [DecidableEq γ]

theorem coefMid_map {β : Type*} [DecidableEq β] {f : γ → β} {A : Set γ} (hf : A.InjOn f)
    (t₀ t₁ : IntTree) (L : ℕ) (u : List γ) (hu : ∀ x ∈ u, x ∈ A) : ∀ v : List γ,
    (∀ x ∈ v, x ∈ A) → coefMid t₀ t₁ L (u.map f) (v.map f) = coefMid t₀ t₁ L u v
  | [], _ => rfl
  | x :: v, hv => by
    rw [List.forall_mem_cons] at hv
    have h0 := kval_map hf t₀ [] u v (by simp) hu hv.2
    have h1 := kval_map hf t₁ [x] u v (by simpa using hv.1) hu hv.2
    rw [List.map_nil] at h0
    rw [List.map_cons, List.map_nil] at h1
    simp only [List.map_cons, coefMid, gate, List.length_map, h0, h1]

theorem coefZ_map {β : Type*} [DecidableEq β] {f : γ → β} {A : Set γ} (hf : A.InjOn f)
    (t₀ t₁ : IntTree) (L : ℕ) (w : List γ) (hw : ∀ x ∈ w, x ∈ A) :
    coefZ t₀ t₁ L (w.map f) = coefZ t₀ t₁ L w := by
  rw [coefZ, coefZ, List.length_map]
  congr 1
  funext i p
  have hu : ∀ x ∈ (w.take i).reverse, x ∈ A := fun x hx =>
    hw x (List.mem_of_mem_take (List.mem_reverse.mp hx))
  have hv : ∀ x ∈ w.drop i, x ∈ A := fun x hx => hw x (List.mem_of_mem_drop hx)
  have h0 := kval_map hf t₀ [] _ _ (by simp) hu hv
  rw [List.map_nil] at h0
  rw [← List.map_take, ← List.map_reverse, ← List.map_drop, coefMid_map hf t₀ t₁ L _ hu _ hv]
  simp only [gate, List.length_map, h0]

theorem canonFrom_nodup : ∀ (w s : List γ), (s ++ w).Nodup →
    canonFrom s w = List.range' s.length w.length
  | [], _, _ => rfl
  | x :: w, s, h => by
    have hx : x ∉ s := by
      have := List.nodup_append.mp h
      exact fun hx => this.2.2 x hx x List.mem_cons_self rfl
    rw [canonFrom, ite_eq_right hx, canonFrom_nodup w (s ++ [x]) (by simpa using h),
      List.idxOf_eq_length hx, List.length_cons, List.range'_succ, List.length_append,
      List.length_singleton]

theorem canonFrom_eq_range_iff {m : ℕ} {w : List γ} :
    canonFrom [] w = List.range m ↔ w.Nodup ∧ w.length = m := by
  constructor
  · intro h
    refine ⟨?_, by simpa [length_canonFrom] using congrArg List.length h⟩
    have h1 : (canonFrom [] w).Nodup := h ▸ List.nodup_range
    rw [canonFrom_eq_map] at h1
    exact h1.of_map
  · rintro ⟨h, rfl⟩
    rw [canonFrom_nodup w [] (by simpa using h), List.length_nil, List.range_eq_range']

/-! ### Reindexing of cuts -/

/-- The value of `coefMid` for a general real kernel. -/
def midR (L : ℕ) (F : γ → List γ → List γ → ℝ) (u : List γ) : List γ → ℝ
  | [] => 0
  | x :: v => if u.length ≤ L ∧ v.length ≤ L then F x u v else 0

end

section

variable {γ : Type*} [Fintype γ] {d : ℕ}

/-- Sums over pairs of words are sums over words with a cut. -/
theorem sum_cut (A : γ → Mat d) (L M : ℕ) (hM : 2 * L ≤ M) (F : List γ → List γ → ℝ) :
    ∑ w ∈ words γ M, ∑ i ∈ range (w.length + 1),
      (if (w.take i).reverse.length ≤ L ∧ (w.drop i).length ≤ L then
        F (w.take i).reverse (w.drop i) else 0) • wordOp A w =
      ∑ u ∈ words γ L, ∑ v ∈ words γ L, F u v • wordOp A (u.reverse ++ v) := by
  rw [← sum_product', sum_sigma']
  symm
  refine sum_of_injOn (fun x : List γ × List γ => (⟨x.1.reverse ++ x.2, x.1.length⟩ :
    (_ : List γ) × ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ _ ⟨u', v'⟩ _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, h2⟩ := List.append_inj h.1 (by simpa using h.2)
    exact Prod.ext (List.reverse_injective h1) h2
  · rintro ⟨u, v⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_words] at h
    simp only [mem_coe, mem_sigma, mem_words, mem_range, List.length_append, List.length_reverse]
    omega
  · rintro ⟨w, i⟩ hw h
    have hi : i ≤ w.length := Nat.lt_succ_iff.mp (mem_range.mp (mem_sigma.mp hw).2)
    rw [ite_eq_right, zero_smul]
    rintro ⟨h1, h2⟩
    refine h ⟨((w.take i).reverse, w.drop i), ?_, ?_⟩
    · simpa only [coe_product, Set.mem_prod, mem_coe, mem_words] using ⟨h1, h2⟩
    · simp [hi]
  · rintro ⟨u, v⟩ h
    simp only [mem_product, mem_words] at h
    simp [h.1, h.2]

/-- Sums over pairs of words and a middle letter are sums over words with a cut. -/
theorem sum_cut_mid (A : γ → Mat d) (L M : ℕ) (hM : 2 * L + 1 ≤ M)
    (F : γ → List γ → List γ → ℝ) :
    ∑ w ∈ words γ M, ∑ i ∈ range (w.length + 1),
      midR L F (w.take i).reverse (w.drop i) • wordOp A w =
      ∑ u ∈ words γ L, ∑ v ∈ words γ L, ∑ k, F k u v • wordOp A (u.reverse ++ k :: v) := by
  rw [← sum_product', ← sum_product', sum_sigma']
  symm
  refine sum_of_injOn (fun x : (List γ × List γ) × γ =>
    (⟨x.1.1.reverse ++ x.2 :: x.1.2, x.1.1.length⟩ : (_ : List γ) × ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨u, v⟩, k⟩ _ ⟨⟨u', v'⟩, k'⟩ _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, h2⟩ := List.append_inj h.1 (by simpa using h.2)
    rw [List.cons.injEq] at h2
    exact Prod.ext (Prod.ext (List.reverse_injective h1) h2.2) h2.1
  · rintro ⟨⟨u, v⟩, k⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_words] at h
    simp only [mem_coe, mem_sigma, mem_words, mem_range, List.length_append, List.length_reverse,
      List.length_cons]
    omega
  · rintro ⟨w, i⟩ hw h
    have hi : i ≤ w.length := Nat.lt_succ_iff.mp (mem_range.mp (mem_sigma.mp hw).2)
    dsimp only
    cases hd : w.drop i with
    | nil => rw [midR, zero_smul]
    | cons k v =>
      rw [midR, ite_eq_right, zero_smul]
      rintro ⟨h1, h2⟩
      refine h ⟨(((w.take i).reverse, v), k), ?_, ?_⟩
      · simpa only [coe_product, Set.mem_prod, mem_coe, mem_words, mem_univ, and_true] using
          ⟨h1, h2⟩
      · simp [hi, ← hd]
  · rintro ⟨⟨u, v⟩, k⟩ h
    simp only [mem_product, mem_words, mem_univ, and_true] at h
    simp [h.1, h.2, midR]

variable [DecidableEq γ]

omit [Fintype γ] in
theorem evalR_coefZ (t₀ t₁ : IntTree) (L : ℕ) (w : List γ) (s : ℝ) :
    ZPoly.evalR (coefZ t₀ t₁ L w) s = ∑ i ∈ range (w.length + 1),
      ((if (w.take i).reverse.length ≤ L ∧ (w.drop i).length ≤ L then
        ZPoly.evalR (kval t₀ [] (w.take i).reverse (w.drop i)) s else 0) +
      midR L (fun k u v => ZPoly.evalR (kval t₁ [k] u v) s - ZPoly.evalR (kval t₀ [] u v) s)
        (w.take i).reverse (w.drop i)) := by
  have hg : ∀ (u v : List γ) (p : ZPoly), ZPoly.evalR (gate L u v p) s =
      if u.length ≤ L ∧ v.length ≤ L then ZPoly.evalR p s else 0 := by
    intro u v p
    by_cases h : u.length ≤ L ∧ v.length ≤ L
    · have : (Nat.ble u.length L && Nat.ble v.length L) = true := by
        rw [Bool.and_eq_true]
        exact ⟨Nat.ble_eq_true_of_le h.1, Nat.ble_eq_true_of_le h.2⟩
      rw [ite_eq_left h, gate, this, Bool.cond_true]
    · have : (Nat.ble u.length L && Nat.ble v.length L) = false := by
        rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true]
        exact fun h' => h ⟨Nat.le_of_ble_eq_true h'.1, Nat.le_of_ble_eq_true h'.2⟩
      rw [ite_eq_right h, gate, this, Bool.cond_false]
      rfl
  have hm : ∀ u v : List γ, ZPoly.evalR (coefMid t₀ t₁ L u v) s =
      midR L (fun k u v =>
        ZPoly.evalR (kval t₁ [k] u v) s - ZPoly.evalR (kval t₀ [] u v) s) u v := by
    intro u v
    cases v with
    | nil => rfl
    | cons k v =>
      rw [coefMid, hg, midR, ZPoly.evalR_add, ZPoly.evalR_smul]
      congr 1
      push_cast
      ring
  have hf : ∀ (g : ℕ → ZPoly) (l : List ℕ),
      ZPoly.evalR (l.foldr (fun i p => ZPoly.add (g i) p) []) s =
        (l.map fun i => ZPoly.evalR (g i) s).sum := by
    intro g l
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons, ZPoly.evalR_add, ih, List.map_cons, List.sum_cons]
  rw [coefZ, hf, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine sum_congr rfl fun i _ => ?_
  rw [ZPoly.evalR_add, hg, hm]

end

section

variable {n d : ℕ}

/-- **The word identity.** -/
theorem word_identity {t₀ t₁ : IntTree} {L m : ℕ} {Q R : ZPoly} (h : WordsOk t₀ t₁ L m Q R)
    (hm : 0 < m) (hmL : m ≤ 2 * L + 1) {A : Fin n → Mat d} (hA : ∀ i, (A i)ᴴ = A i) (s : ℝ) :
    (∑ u ∈ words (Fin n) L, ∑ v ∈ words (Fin n) L,
        ZPoly.evalR (kval t₀ [] u v) s • ((wordOp A u)ᴴ * (1 - ∑ i, A i) * wordOp A v)) +
      ∑ k, ∑ u ∈ words (Fin n) L, ∑ v ∈ words (Fin n) L,
        ZPoly.evalR (kval t₁ [k] u v) s • ((wordOp A u)ᴴ * A k * wordOp A v) =
      ZPoly.evalR Q s • (1 : Mat d) + ZPoly.evalR R s • distinctSum m A := by
  have h1 : ∑ w ∈ words (Fin n) (2 * L + 1), ZPoly.evalR (coefZ t₀ t₁ L w) s • wordOp A w =
      ZPoly.evalR Q s • (1 : Mat d) + ZPoly.evalR R s • distinctSum m A := by
    have e : ∀ w ∈ words (Fin n) (2 * L + 1), ZPoly.evalR (coefZ t₀ t₁ L w) s • wordOp A w =
        (if w = [] then ZPoly.evalR Q s • (1 : Mat d) else 0) +
          ZPoly.evalR R s • if w.Nodup ∧ w.length = m then wordOp A w else 0 := by
      intro w hw
      have h2 := List.all_eq_true.mp (h w.length (mem_words.mp hw)) (canonFrom [] w)
        (canonFrom_mem w [])
      have h3 := ZPoly.eqv_sound _ _ s h2
      rw [canonFrom_eq_map, coefZ_map (injOn_idxOf (seen [] w)) t₀ t₁ L w
        (fun x hx => mem_seen_of_mem w [] hx), ← canonFrom_eq_map] at h3
      change ZPoly.evalR _ s = ZPoly.evalR _ s at h3
      rw [h3, targetZ]
      have h4 : canonFrom [] w = [] ↔ w = [] := by
        rw [← List.length_eq_zero_iff, length_canonFrom, List.length_eq_zero_iff]
      simp only [h4, canonFrom_eq_range_iff]
      by_cases hw0 : w = []
      · subst hw0
        simp [hm.ne]
      · by_cases hw1 : w.Nodup ∧ w.length = m <;> simp [hw0, hw1]
    rw [sum_congr rfl e, sum_add_distrib, ← smul_sum]
    congr 1
    · rw [sum_ite_eq' , ite_eq_left (by simp)]
    · congr 1
      rw [distinctSum]
      symm
      refine sum_of_injOn (fun f : Fin m ↪ Fin n => List.ofFn f) ?_ ?_ ?_ ?_
      · intro f _ g _ hfg
        exact DFunLike.coe_injective (List.ofFn_injective hfg)
      · intro f _
        simpa using hmL
      · intro w _ hw
        refine ite_eq_right ?_
        rintro ⟨h2, rfl⟩
        refine hw ⟨⟨w.get, List.nodup_iff_injective_get.mp h2⟩, by simp, ?_⟩
        exact List.ofFn_get w
      · intro f _
        have h2 : (List.ofFn f).Nodup := List.nodup_ofFn.mpr f.injective
        rw [ite_eq_left ⟨h2, List.length_ofFn⟩, wordOp, List.map_ofFn]
        rfl
  rw [← h1]
  simp only [evalR_coefZ, add_smul, sum_smul, sum_add_distrib]
  rw [sum_cut A L _ (by omega) fun u v => ZPoly.evalR (kval t₀ [] u v) s,
    sum_cut_mid A L _ le_rfl fun k u v =>
      ZPoly.evalR (kval t₁ [k] u v) s - ZPoly.evalR (kval t₀ [] u v) s]
  have e : ∀ f : Fin n → List (Fin n) → List (Fin n) → Mat d,
      ∑ k, ∑ u ∈ words (Fin n) L, ∑ v ∈ words (Fin n) L, f k u v =
        ∑ u ∈ words (Fin n) L, ∑ v ∈ words (Fin n) L, ∑ k, f k u v := fun f =>
    sum_comm.trans (sum_congr rfl fun u _ => sum_comm)
  rw [e, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [conjTranspose_wordOp hA, wordOp_append, wordOp_cons, sub_smul, sum_sub_distrib,
    mul_sub, sub_mul, mul_one, smul_sub, mul_sum, sum_mul, smul_sum, mul_assoc]
  abel

end

end RechtReAMGM.DegreeSix.Core
