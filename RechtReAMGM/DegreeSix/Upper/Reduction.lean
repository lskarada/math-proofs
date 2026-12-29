module

public import RechtReAMGM.DegreeSix.FiniteSound
public import RechtReAMGM.DegreeSix.Upper.FromCert
public import RechtReAMGM.DegreeSix.Upper.Witness

@[expose] public section

open Matrix BigOperators
open scoped ComplexOrder MatrixOrder

namespace RechtReAMGM.DegreeSix.Upper

/-- The remaining finite check suffices for the upper bound. -/
theorem upper_of_witness
    (h : CertData.witness.ok 7 (-1) = true)
    {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} (hn : 7 ≤ n)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i).PosSemidef) :
    ∀ v : Fin d → 𝕜,
      qForm (distinctWordSum 6 A) v ≤ (Nat.descFactorial n 6 : ℝ) * qForm 1 v :=
  upper_of_sideCert (Core.FiniteData.sound (W := CertData.witness) h) hn A hA hsum

end RechtReAMGM.DegreeSix.Upper
