module

public import BipartiteMstPnc.RankBasic
public import BipartiteMstPnc.RankStep
import BipartiteMstPnc.RankMerge
import BipartiteMstPnc.RankDrift
import BipartiteMstPnc.Proof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace RankMST
variable {n : ℕ}

variable {S : BipState n n} {L R : Fin n → Fin S.k} {P : Finset (E n)} {x : X n}

/-- Change in current plus predicted future reward on seeing a given edge. -/
def gain (S : BipState n n) (L R : Fin n → Fin S.k) (x : X n) (e : E n) : ℝ :=
  (if L e.1 = R e.2 then 0 else delta x e) +
    cont S expectedPhi (L e.1) (R e.2) -
    (if L e.1 = R e.2 then (0 : ℝ) else 1) * expectedPhi S

private theorem no_gain (e : E n) (he : L e.1 = R e.2) :
    gain S L R x e = 0 := by
  simp [gain, he, cont_same]

theorem gain_sum (hn : 1 ≤ n) (H : Inv S L R P x) :
    ∑ e ∈ P, gain S L R x e = 0 := by
  by_cases hk : 2 ≤ S.k
  · have hz := BipartiteMSTProof.Z_pos hn hn S hk
    rw [Finset.sum_subset (Finset.subset_univ P) (f := gain S L R x)
      (fun e _ he => no_gain e (by by_contra h; exact he (H.unseen e h)))]
    unfold gain
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      crossing_count H, cont_sum H _ hz, delta_sum H hz]
    have hs : expectedPhi S = expectedDeltaPhi S + stepExpect expectedPhi S :=
      BipartiteMSTProof.coalescentExpect_step expectedDeltaPhi S hk
    rw [hs]
    ring
  refine Finset.sum_eq_zero fun e _ => no_gain e ?_
  exact Fin.ext (by have := (L e.1).isLt; have := (R e.2).isLt; omega)

private theorem no_future (hn : 1 ≤ n) (H : Inv S L R P x) (hP : P.card = 0) :
    expectedPhi S = 0 := by
  apply BipartiteMSTProof.coalescentExpect_of_k_eq_one
  have hk := S.hk
  by_contra hne
  have hz := BipartiteMSTProof.Z_pos hn hn S (by omega)
  have hzero : Z S = 0 := by
    rw [← crossing_count H]
    refine Finset.sum_eq_zero fun e _ => ite_eq_left ?_
    by_contra he
    have hmem := H.unseen e he
    rw [Finset.card_eq_zero.mp hP] at hmem
    exact Finset.notMem_empty _ hmem
  exact hz.ne' hzero


theorem phi_draw (hn : 1 ≤ n) (t : ℕ) (H : Inv S L R P x) (ht : P.card = t) :
    rankDraw n phi t P (conn L R) x = phi x + expectedPhi S := by
  induction t generalizing S L R P x with
  | zero => rw [rankDraw, no_future hn H ht, add_zero]
  | succ t ih =>
    rw [rankDraw]
    have hp : (P.card : ℝ) ≠ 0 := by rw [ht]; positivity
    have calcAvg : (1 / (P.card : ℝ)) *
        (∑ e ∈ P, (phi x + expectedPhi S + gain S L R x e)) = phi x + expectedPhi S := by
      rw [Finset.sum_add_distrib, gain_sum hn H, add_zero, Finset.sum_const, nsmul_eq_mul]
      field_simp
    refine Eq.trans ?_ calcAvg
    apply congrArg ((1 / (P.card : ℝ)) * ·)
    refine Finset.sum_congr rfl fun e he => ?_
    have ht' : (P.erase e).card = t := by rw [Finset.card_erase_of_mem he, ht]; rfl
    change (if conn L R (.inl e.1) (.inr e.2) then
      rankDraw n phi t (P.erase e) (conn L R) x
      else rankDraw n phi t (P.erase e) (joined (conn L R) e) (bump x e)) = _
    split
    next hab =>
      have hc : L e.1 = R e.2 := hab
      have H' : Inv S L R (P.erase e) x :=
        { H with
          unseen := fun f hf => Finset.mem_erase.mpr
            ⟨fun h => hf (h.symm ▸ hc), H.unseen f hf⟩
          empty := fun f hf => H.empty f (Finset.mem_of_mem_erase hf) }
      rw [ih H' ht', no_gain e hc, add_zero]
    next hab =>
      have hc : L e.1 ≠ R e.2 := hab
      obtain ⟨i,j,hij,hw,hpij⟩ := crossing_pair H e hc
      obtain ⟨L',R',H',hconn⟩ := merge_inv H e he i j hij hw hpij
      rw [← hconn, ih H' ht', phi_bump _ _ (H.empty e he)]
      unfold gain
      rw [ite_eq_right hc, ite_eq_right hc, cont_at _ _ _ _ i j hij hw hpij]
      ring

theorem phi_avg (n : ℕ) (hn : 1 ≤ n) :
    avg (phi (n:=n)) = expectedPhi (initState n n hn hn) := by
  obtain ⟨L,R,H,he⟩ := init_inv n hn
  unfold avg
  rw [← he, phi_draw hn _ H rfl]
  simp [phi]

end RankMST
