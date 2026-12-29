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

Port of Bailian He's AutoMath/RechtReL7Core/WordOp.lean. Local module names.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import Mathlib.Data.Set.Finite.List
public import RechtReAMGM.DegreeSix.Core.RGS
public import RechtReAMGM.DegreeSix.Core.SDD

/-!
# Words in matrices

`wordOp A w` is the product of the matrices `A i` along the word `w`. Sums over words with
coefficients that depend only on the pattern are sums over restricted growth strings.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix

namespace RechtReAMGM.DegreeSix.Core

variable {γ : Type*} [Fintype γ] {d : ℕ}

/-- The words of length at most `L`. -/
noncomputable def words (γ : Type*) [Fintype γ] (L : ℕ) : Finset (List γ) :=
  (List.finite_length_le γ L).toFinset

@[simp] theorem mem_words {L : ℕ} {w : List γ} : w ∈ words γ L ↔ w.length ≤ L := by
  simp [words]

omit [Fintype γ] in
/-- The product of the matrices along a word. -/
def wordOp (A : γ → Mat d) (w : List γ) : Mat d := (w.map A).prod

section

omit [Fintype γ]

@[simp] theorem wordOp_nil (A : γ → Mat d) : wordOp A [] = 1 := rfl

theorem wordOp_cons (A : γ → Mat d) (x : γ) (w : List γ) :
    wordOp A (x :: w) = A x * wordOp A w := by
  rw [wordOp, List.map_cons, List.prod_cons, wordOp]

theorem wordOp_append (A : γ → Mat d) (u v : List γ) :
    wordOp A (u ++ v) = wordOp A u * wordOp A v := by
  rw [wordOp, List.map_append, List.prod_append, wordOp, wordOp]

/-- For Hermitian matrices the adjoint of a word is the reversed word. -/
theorem conjTranspose_wordOp {A : γ → Mat d} (hA : ∀ i, (A i)ᴴ = A i) :
    ∀ w : List γ, (wordOp A w)ᴴ = wordOp A w.reverse
  | [] => by simp
  | x :: w => by
    rw [wordOp_cons, Matrix.conjTranspose_mul, conjTranspose_wordOp hA w, hA, List.reverse_cons,
      wordOp_append, wordOp_cons, wordOp_nil, mul_one]

theorem wordOp_smul (r : ℝ) (A : γ → Mat d) :
    ∀ w : List γ, wordOp (fun i => r • A i) w = r ^ w.length • wordOp A w
  | [] => by simp
  | x :: w => by
    rw [wordOp_cons, wordOp_cons, wordOp_smul r A w, List.length_cons, smul_mul_smul_comm,
      pow_succ']

end

variable [DecidableEq γ]

/-- The sum of all words of length at most `L` with the pattern `ρ`. -/
noncomputable def patSum (A : γ → Mat d) (L : ℕ) (ρ : List ℕ) : Mat d :=
  ∑ w ∈ words γ L with canonFrom [] w = ρ, wordOp A w

/-- The restricted growth strings of length at most `L`. -/
def allRGSLe (L : ℕ) : Finset (List ℕ) :=
  (Finset.range (L + 1)).biUnion fun l => (allRGS l).toFinset

/-- A sum over words whose coefficients depend only on the pattern is a sum over patterns. -/
theorem expand_by_pattern (A : γ → Mat d) (L : ℕ) (f : List ℕ → ℝ) :
    ∑ w ∈ words γ L, f (canonFrom [] w) • wordOp A w =
      ∑ ρ ∈ allRGSLe L, f ρ • patSum A L ρ := by
  have hm : ∀ w ∈ words γ L, canonFrom [] w ∈ allRGSLe L := by
    intro w hw
    rw [allRGSLe, mem_biUnion]
    exact ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_words.mp hw)),
      List.mem_toFinset.mpr (canonFrom_mem w [])⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [patSum, smul_sum]
  exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]

end RechtReAMGM.DegreeSix.Core
