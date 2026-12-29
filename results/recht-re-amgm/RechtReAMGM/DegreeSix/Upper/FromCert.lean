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

Local application of Bailian He's one-sided certificate theorem.
Upstream project https://github.com/HABAI182/recht-re-m4
Revision 36cd145e87dd2099d10a62d882464832fb299ac5
-/

public import RechtReAMGM.DegreeSix.Upper.Transfer
public import RechtReAMGM.DegreeSix.Core.Certificate

/-!
# The degree-six upper bound from a signed certificate

The certificate gives positivity on the complex slice for sign `(-1)` and `n ≥ 7`.
Its sum uses the same injections and ordered list products as `distinctWordSum`.
Thus its normalized mean agrees by definition with the expression required by
`upper_of_complex_slice`, which transfers the inequality to any `RCLike` field.
No restriction on the dimension is necessary.
-/

@[expose] public section

open Matrix BigOperators
open scoped ComplexOrder MatrixOrder

namespace RechtReAMGM.DegreeSix.Upper

/-- A degree-six certificate with this sign and endpoint suffices for the upper bound.
All kernel and polynomial data are arbitrary subject to the certificate fields. -/
theorem upper_of_sideCert
    {t₀ t₁ : Core.IntTree} {Q R D₀ D₁ : Core.ZPoly} {F₀ F₁ : List Core.Fam}
    (C : Core.SideCert 6 7 3 (-1) t₀ t₁ Q R D₀ D₁ F₀ F₁)
    {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} (hn : 7 ≤ n)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i).PosSemidef) :
    ∀ v : Fin d → 𝕜,
      qForm (distinctWordSum 6 A) v ≤ (Nat.descFactorial n 6 : ℝ) * qForm 1 v := by
  refine upper_of_complex_slice hn ?_ A hA hsum
  intro B hB hslack
  exact Core.SideCert.posSemidef C (by decide) (by decide) (by decide) hn (A := B) hB hslack

end RechtReAMGM.DegreeSix.Upper
