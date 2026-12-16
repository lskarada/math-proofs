module

public import Stab3Purity.Defs
import Stab3Purity.Stab1080
import Stab3Purity.Proof

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Stab3Purity

theorem stab3_purity_threshold (ρ : Matrix (Fin 8) (Fin 8) ℂ)
    (hpsd : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hpurity : (ρ * ρ).trace.re ≤ 2 / 15) :
    ρ ∈ convexHull ℝ StabilizerStates3 :=
  stab3_purity_threshold_impl ρ hpsd htr hpurity

theorem stab3_purity_threshold_sharp :
    ∀ ε : ℝ, 0 < ε →
      ∃ ρ : Matrix (Fin 8) (Fin 8) ℂ,
        ρ.PosSemidef ∧ ρ.trace = 1 ∧
        (ρ * ρ).trace.re ≤ 2 / 15 + ε ∧
        ρ ∉ convexHull ℝ StabilizerStates3 :=
  stab3_purity_threshold_sharp_impl

end Stab3Purity
