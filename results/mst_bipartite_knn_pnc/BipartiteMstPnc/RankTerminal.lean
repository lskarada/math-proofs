module

public import BipartiteMstPnc.RankMerge
public import BipartiteMstPnc.RankStep
public import BipartiteMstPnc.RankDrift
public import BipartiteMstPnc.RankEnd
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace RankMST
variable {n : ℕ}

/-- A statistic constant on terminal trees has that same value after averaging all draws. -/
private theorem terminal_draw (hn : 1 ≤ n) (F : X n → ℝ) (c : ℝ)
    (hc : ∀ x : X n, (∀ e, x e * x e = x e) → total x = 2 * (n : ℝ) - 1 → F x = c)
    (t : ℕ) {S : BipState n n} {L R : Fin n → Fin S.k} {P : Finset (E n)} {x : X n}
    (H : Inv S L R P x) (ht : P.card = t) : rankDraw n F t P (conn L R) x = c := by
  induction t generalizing S P x with
  | zero =>
    have hp := Finset.card_eq_zero.mp ht
    subst P
    exact hc x H.binary (terminal_total hn H)
  | succ t ih =>
    rw [rankDraw]
    calc
      _ = (1 / (P.card : ℝ)) * ∑ _e ∈ P, c := by
        apply congrArg ((1 / (P.card : ℝ)) * ·)
        refine Finset.sum_congr rfl fun e he => ?_
        dsimp only
        have ht' : (P.erase e).card = t := by rw [Finset.card_erase_of_mem he, ht]; rfl
        by_cases h : L e.1 = R e.2
        · rw [ite_eq_left (show conn L R (.inl e.1) (.inr e.2) from h)]
          refine ih (S := S) ?_ ht'
          refine { H with unseen := ?_, empty := ?_ }
          · intro f hf
            refine Finset.mem_erase.mpr ⟨?_, H.unseen f hf⟩
            rintro rfl
            exact hf h
          · exact fun f hf => H.empty f (Finset.mem_erase.mp hf).2
        rw [ite_eq_right (show ¬ conn L R (.inl e.1) (.inr e.2) from h)]
        obtain ⟨i,j,hij,hw,hp⟩ := crossing_pair H e h
        obtain ⟨L',R',H',hconn⟩ := merge_inv H e he i j hij hw hp
        change rankDraw n F t (P.erase e) (joined (conn L R) e) (bump x e) = c
        rw [← hconn]
        exact ih H' ht'
      _ = c := by
        have hpos : (P.card : ℝ) ≠ 0 := by exact_mod_cast (show P.card ≠ 0 by omega)
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hpos, one_mul]

theorem terminal (n : ℕ) (hn : 1 ≤ n) :
    avg (total (n := n)) = 2 * (n : ℝ) - 1 ∧
    avg (distinct (n := n)) = (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) := by
  obtain ⟨L,R,H,hconn⟩ := init_inv n hn
  unfold avg
  rw [← hconn]
  constructor
  · exact terminal_draw hn _ _ (fun _ _ ht => ht) _ H rfl
  · refine terminal_draw hn _ _ ?_ _ H rfl
    intro x hb ht
    rw [distinct_eq x hb, ht]
    ring

end RankMST
