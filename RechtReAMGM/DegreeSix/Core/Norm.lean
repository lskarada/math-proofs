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

Port of Bailian He's AutoMath/RechtReL7Core/Norm.lean. Local module names.
Only the one-sided argument is retained. The module description reflects this scope.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import RechtReAMGM.DegreeSix.Core.SDD

/-!
# Ordered products and their normalized mean

Each injection from `Fin m` to `Fin n` contributes one product in list order. We divide
by the falling factorial to obtain `distinctMean`. Scaling each input by `r` multiplies
the mean by `r ^ m`, as needed when dividing the inputs by `n` in the certificate proof.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace RechtReAMGM.DegreeSix.Core

variable {n d : ℕ}

/-- The sum of the products of `m` matrices with pairwise distinct indices. -/
noncomputable def distinctSum (m : ℕ) (A : Fin n → Mat d) : Mat d :=
  ∑ f : Fin m ↪ Fin n, (List.ofFn fun i => A (f i)).prod

/-- The average of the products of `m` matrices with pairwise distinct indices. -/
noncomputable def distinctMean (m : ℕ) (A : Fin n → Mat d) : Mat d :=
  (n.descFactorial m : ℝ)⁻¹ • distinctSum m A

theorem prod_ofFn_smul (r : ℝ) : ∀ (m : ℕ) (B : Fin m → Mat d),
    (List.ofFn fun i => r • B i).prod = r ^ m • (List.ofFn B).prod
  | 0, _ => by simp
  | m + 1, B => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      prod_ofFn_smul r m fun i => B i.succ, smul_mul_smul_comm, pow_succ']

theorem distinctMean_smul (r : ℝ) (m : ℕ) (A : Fin n → Mat d) :
    distinctMean m (fun i => r • A i) = r ^ m • distinctMean m A := by
  simp only [distinctMean, distinctSum, prod_ofFn_smul]
  rw [← smul_sum, smul_comm]

end RechtReAMGM.DegreeSix.Core
