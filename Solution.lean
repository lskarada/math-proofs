module

public import RechtReAMGM.Part4_Counterexamples
import RechtReAMGM.DegreeSix.Upper.Proof
import RechtReAMGM.DegreeSix.Lower.Proof

@[expose] public section

open Matrix BigOperators
open scoped ComplexOrder

namespace RechtReAMGM

/-- Upper inequality for ordered products of length six when `n ≥ 7`. -/
theorem recht_re_m6_upper {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 7 ≤ n)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i).PosSemidef) :
    ∀ v : Fin d → 𝕜,
      qForm (distinctWordSum 6 A) v ≤ (Nat.descFactorial n 6 : ℝ) * qForm 1 v := by
  exact DegreeSix.Upper.recht_re_m6_upper_impl hn A hA hsum

/-- Degree-six lower bound for every family of size at least eight. -/
theorem recht_re_m6_lower {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 8 ≤ n)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i).PosSemidef) :
    ∀ v : Fin d → 𝕜,
      -(Nat.descFactorial n 6 : ℝ) * qForm 1 v ≤ qForm (distinctWordSum 6 A) v := by
  exact DegreeSix.Lower.recht_re_m6_lower_impl hn A hA hsum

end RechtReAMGM
