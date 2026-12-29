module

public import BipartiteMstPnc.RankBasic

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace RankMST
variable {n : ℕ}

/-- With no edges left to inspect, there are no crossings and the forest is one tree. -/
theorem terminal_total (hn : 1 ≤ n) {S : BipState n n} {L R : Fin n → Fin S.k}
    {x : X n} (H : Inv S L R ∅ x) : total x = 2 * (n : ℝ) - 1 := by
  let a : Fin n := ⟨0, hn⟩
  have all (i j : Fin n) : L i = R j := by
    by_contra h
    exact Finset.notMem_empty (i,j) (H.unseen (i,j) h)
  have hl (i : Fin n) : L i = L a := (all i a).trans (all a a).symm
  have hr (j : Fin n) : R j = L a := (all a j).symm
  rw [two_mul]
  calc
    total x = fiber L (L a) (row x) := by
      unfold total fiber
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => (ite_eq_left (hl i)).symm
    _ = _ := by
      rw [H.rows, ← H.left, ← H.right]
      unfold fiber
      simp only [ite_eq_left (hl _), ite_eq_left (hr _), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]

end RankMST
