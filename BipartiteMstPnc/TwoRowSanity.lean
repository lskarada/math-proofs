module

import BipartiteMstPnc.TwoRowDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace BipartiteMST.TwoRowSanity

def label : Fin 2 × (Fin 2 → Bool) := (0, fun _ => false)

noncomputable def exWeight (e : Bool × Fin 2) : ℝ :=
  if e.1 then (if e.2 = 0 then 2 else 3) else (if e.2 = 0 then 0 else 1)

/-- One strict cell of the smallest square. The column with the lower maximum is 0. -/
theorem test_square : twoRowCell label exWeight := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩
    cases a <;> cases b <;> fin_cases i <;> fin_cases j <;> norm_num [exWeight]
  · intro j
    fin_cases j <;> norm_num [exWeight, label]
  · intro k
    fin_cases k <;> norm_num [exWeight, label]

theorem target_not_trivial :
    ¬ ∃ ω : Fin 2 × (Fin 2 → Bool), twoRowCell ω (fun _ => 0) := by
  rintro ⟨ω, _, h, _⟩
  exact (lt_irrefl _) (h 0)

end BipartiteMST.TwoRowSanity
