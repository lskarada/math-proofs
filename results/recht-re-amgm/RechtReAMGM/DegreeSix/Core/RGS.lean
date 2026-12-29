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

Port of Bailian He's AutoMath/RechtReL7Core/RGS.lean. Local module names.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Function
public import Mathlib.Tactic.Linarith
public import RechtReAMGM.DegreeSix.Core.ZPoly

/-!
# Word patterns

A word is a list of letters. `canonFrom b w` replaces every letter by the position of its first
occurrence in the list `b` followed by `w`. For `b = []` this is the restricted growth string of
the word. For `b = [k]` the letter `k` is marked: it always receives the label `0`. Two words get
the same labels exactly when they agree up to an injective renaming of the letters that fixes `b`.
-/

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core

variable {β γ : Type*} [DecidableEq β] [DecidableEq γ]

/-- The letters seen after reading the word `w`, in order of appearance. -/
def seen : List β → List β → List β
  | s, [] => s
  | s, x :: w => seen (if x ∈ s then s else s ++ [x]) w

/-! ### Labels and renaming -/

theorem prefix_seen : ∀ (w s : List β), s <+: seen s w
  | [], s => List.prefix_rfl
  | x :: w, s => by
    rw [seen]
    refine List.IsPrefix.trans ?_ (prefix_seen w _)
    split_ifs
    · exact List.prefix_rfl
    · exact List.prefix_append s [x]

theorem mem_seen_of_mem : ∀ (w s : List β) {x : β}, x ∈ w → x ∈ seen s w
  | y :: w, s, x, h => by
    rw [seen]
    rcases List.mem_cons.mp h with rfl | h
    · refine (prefix_seen w _).subset ?_
      split_ifs with hx
      · exact hx
      · simp
    · exact mem_seen_of_mem w _ h

theorem idxOf_eq_of_prefix {s t : List β} (h : s <+: t) {x : β} (hx : x ∈ s) :
    t.idxOf x = s.idxOf x := by
  obtain ⟨r, rfl⟩ := h
  exact List.idxOf_append_of_mem hx

/-- The labels are the positions in the list of all letters seen. -/
theorem canonFrom_eq_map : ∀ (w s : List β),
    canonFrom s w = w.map fun x => (seen s w).idxOf x
  | [], s => rfl
  | x :: w, s => by
    rw [canonFrom, seen, List.map_cons, canonFrom_eq_map w]
    congr 1
    split_ifs with hx
    · exact (idxOf_eq_of_prefix (prefix_seen w s) hx).symm
    · rw [idxOf_eq_of_prefix (prefix_seen w (s ++ [x])) (by simp),
        List.idxOf_append_of_notMem hx, List.idxOf_eq_length hx]
      simp

theorem length_canonFrom (w s : List β) : (canonFrom s w).length = w.length := by
  rw [canonFrom_eq_map, List.length_map]

theorem idxOf_map_of_injOn {f : β → γ} {A : Set β} (hf : A.InjOn f) {x : β} (hx : x ∈ A) :
    ∀ s : List β, (∀ y ∈ s, y ∈ A) → (s.map f).idxOf (f x) = s.idxOf x
  | [], _ => rfl
  | y :: s, hs => by
    have ih := idxOf_map_of_injOn hf hx s fun z hz => hs z (List.mem_cons_of_mem y hz)
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    have : (f y == f x) = (y == x) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact hf.eq_iff (hs y List.mem_cons_self) hx
    rw [this]

omit [DecidableEq β] [DecidableEq γ] in
theorem mem_map_of_injOn {f : β → γ} {A : Set β} (hf : A.InjOn f) {x : β} (hx : x ∈ A)
    {s : List β} (hs : ∀ y ∈ s, y ∈ A) : f x ∈ s.map f ↔ x ∈ s := by
  rw [List.mem_map]
  exact ⟨fun ⟨y, hy, h⟩ => hf (hs y hy) hx h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

/-- Labels do not change under an injective renaming. -/
theorem canonFrom_map {f : β → γ} {A : Set β} (hf : A.InjOn f) : ∀ (w s : List β),
    (∀ y ∈ s, y ∈ A) → (∀ y ∈ w, y ∈ A) → canonFrom (s.map f) (w.map f) = canonFrom s w
  | [], _, _, _ => rfl
  | x :: w, s, hs, hw => by
    have hx := hw x List.mem_cons_self
    have hw' : ∀ y ∈ w, y ∈ A := fun y hy => hw y (List.mem_cons_of_mem x hy)
    rw [List.map_cons, canonFrom, canonFrom, idxOf_map_of_injOn hf hx s hs]
    simp only [mem_map_of_injOn hf hx hs]
    split_ifs with h
    · rw [canonFrom_map hf w s hs hw']
    · rw [← canonFrom_map hf w (s ++ [x]) (by simpa [or_imp, forall_and] using ⟨hs, hx⟩) hw',
        List.map_append, List.map_cons, List.map_nil]

theorem kval_map {f : β → γ} {A : Set β} (hf : A.InjOn f) (t : IntTree) (b u v : List β)
    (hb : ∀ x ∈ b, x ∈ A) (hu : ∀ x ∈ u, x ∈ A) (hv : ∀ y ∈ v, y ∈ A) :
    kval t (b.map f) (u.map f) (v.map f) = kval t b u v := by
  rw [kval, kval, ← List.map_append, canonFrom_map hf (u ++ v) b hb
    (fun x hx => (List.mem_append.mp hx).elim (hu x) (hv x)), List.length_map]

/-- Every label string is in the list. -/
theorem canonFrom_mem : ∀ (w s : List β), canonFrom s w ∈ rgsFrom w.length s.length
  | [], _ => by simp [canonFrom, rgsFrom]
  | x :: w, s => by
    rw [canonFrom, List.length_cons, rgsFrom, List.mem_flatMap]
    refine ⟨s.idxOf x, List.mem_range.mpr (Nat.lt_succ_of_le List.idxOf_le_length), ?_⟩
    refine List.mem_map_of_mem ?_
    have ih := canonFrom_mem w (if x ∈ s then s else s ++ [x])
    by_cases h : x ∈ s
    · simpa [h, List.idxOf_lt_length_iff] using ih
    · simpa [h, List.idxOf_lt_length_iff] using ih

theorem injOn_idxOf (s : List β) : Set.InjOn (fun x => s.idxOf x) {x | x ∈ s} :=
  fun _ hx _ _ h => (List.idxOf_inj hx).mp h

theorem map_idxOf_self : ∀ {s t : List β}, s.Nodup → s <+: t →
    s.map (fun x => t.idxOf x) = List.range s.length := by
  intro s t hs h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < s.length := by simpa using h1
  rw [List.getElem_map, List.getElem_range, idxOf_eq_of_prefix h (List.getElem_mem hi),
    hs.idxOf_getElem]

end RechtReAMGM.DegreeSix.Core
