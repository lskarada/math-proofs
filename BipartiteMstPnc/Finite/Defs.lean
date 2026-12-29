module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace MstDisjoint

/-- Remaining expected degree cost on components given by their left and right counts. -/
noncomputable def E (n : ℕ) : (k : ℕ) → (Fin k → ℕ × ℕ) → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | k + 2, v =>
    let s (i : Fin (k + 2)) : ℝ := ((v i).1 : ℝ) + (v i).2
    let pairs := Finset.univ.filter fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2
    let w (p : Fin (k + 2) × Fin (k + 2)) : ℝ :=
      ↑((v p.1).1 * (v p.2).2 + (v p.1).2 * (v p.2).1 : ℕ)
    let merge (i j : Fin (k + 2)) (r : Fin (k + 1)) :=
      if j.succAbove r = i then ((v i).1 + (v j).1, (v i).2 + (v j).2)
      else v (j.succAbove r)
    (2 * (∑ i, (2 * (n : ℝ) - s i) * (s i - 1)) +
      ∑ p ∈ pairs, w p * E n (k + 1) (merge p.1 p.2)) / (∑ p ∈ pairs, w p)

noncomputable def pDisj (n : ℕ) : ℝ :=
  if 1 ≤ n then
    let v : Fin (n + n) → ℕ × ℕ := fun i => if i.val < n then (1, 0) else (0, 1)
    ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) - E n (n + n) v) /
      ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2)
  else 0

noncomputable def p0 (n : ℕ) : ℝ := ((n : ℝ) + n - 1) / ((n : ℝ) * n)

end MstDisjoint
