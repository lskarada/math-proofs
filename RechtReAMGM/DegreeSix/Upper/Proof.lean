module

public import RechtReAMGM.Defs
import RechtReAMGM.DegreeSix.Upper.Reduction
import RechtReAMGM.DegreeSix.Upper.Elementary
import RechtReAMGM.DegreeSix.Upper.Seven
import RechtReAMGM.DegreeSix.Upper.OrdProof
import RechtReAMGM.DegreeSix.Upper.SpecialProof
import RechtReAMGM.DegreeSix.Upper.GridProof

open Matrix BigOperators
open scoped ComplexOrder

namespace RechtReAMGM.DegreeSix.Upper

namespace CertData

open RechtReAMGM.DegreeSix.Core

-- Prove the conjunction symbolically before specializing to the certificate.
private theorem remaining_of_checks (W : FiniteData) (n₀ : Nat)
    (a b c d e f g h : NamedFam)
    (ha : a.ok = true) (hb : b.ok = true) (hc : c.ok = true) (hd : d.ok = true)
    (he : e.ok = true) (hf : f.ok = true) (hg : g.ok = true) (hh : h.ok = true)
    (hw : wordGrid W.t₀ W.t₁ W.Q W.R = true)
    (h₀ : frameGrid W.t₀ W.D₀ (W.a.map NamedFam.fam) (Int.ofNat n₀) 0 = true)
    (h₁ : frameGrid W.t₁ W.D₁ (W.b.map NamedFam.fam) (Int.ofNat n₀) 1 = true) :
    remaining W n₀ [a, b, c, d] [e, f, g, h] = true := by
  simp only [remaining, List.all_cons, List.all_nil, ha, hb, hc, hd, he, hf, hg, hh,
    hw, h₀, h₁, Bool.true_and]

private theorem pending_ok : pending = true := by
  unfold pending
  exact remaining_of_checks witness 7
    f0_0 f0_1 f0_2 f0_11 f1_0 f1_1 f1_2 f1_11
    f0_0_ok f0_1_ok f0_2_ok f0_11_ok f1_0_ok f1_1_ok f1_2_ok f1_11_ok
    words_ok frame0_ok frame1_ok

end CertData

public theorem recht_re_m6_upper_impl {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 7 ≤ n)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i).PosSemidef) :
    ∀ v : Fin d → 𝕜,
      qForm (distinctWordSum 6 A) v ≤ (Nat.descFactorial n 6 : ℝ) * qForm 1 v := by
  exact upper_of_witness (CertData.ok_of_pending CertData.pending_ok) hn A hA hsum

end RechtReAMGM.DegreeSix.Upper
