module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace BipartiteMST

open scoped Classical

/-- Expected terminal statistic after t uniform draws from the remaining edge pool. -/
noncomputable def rankDraw (n : ℕ) (F : (Fin n × Fin n → ℝ) → ℝ) :
    ℕ → Finset (Fin n × Fin n) → (Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop) →
    (Fin n × Fin n → ℝ) → ℝ
  | 0, _, _, x => F x
  | t + 1, P, C, x =>
    (1 / (P.card : ℝ)) * ∑ e ∈ P,
      let a : Fin n ⊕ Fin n := .inl e.1
      let b : Fin n ⊕ Fin n := .inr e.2
      if C a b then rankDraw n F t (P.erase e) C x
      else rankDraw n F t (P.erase e)
        (fun u v => C u v ∨ C u a ∧ C v b ∨ C u b ∧ C v a)
        (fun f => x f + if f = e then 1 else 0)

/-- Expected indicator of a specified edge in random-order Kruskal. -/
noncomputable def kruskalMarg (n : ℕ) (e : Fin n × Fin n) : ℝ :=
  rankDraw n (fun x => x e) (Finset.univ : Finset (Fin n × Fin n)).card
    Finset.univ Eq (fun _ => 0)

/-- Expected product of the two indicators, using the very same draw sequence. -/
noncomputable def kruskalJoint (n : ℕ) (e f : Fin n × Fin n) : ℝ :=
  rankDraw n (fun x => x e * x f) (Finset.univ : Finset (Fin n × Fin n)).card
    Finset.univ Eq (fun _ => 0)

end BipartiteMST
