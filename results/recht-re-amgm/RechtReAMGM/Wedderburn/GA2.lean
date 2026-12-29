module

public import RechtReAMGM.Wedderburn.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
open Matrix BigOperators Finset
open scoped ComplexOrder

namespace RechtReAMGM

private def gaB2Chunk0 : List (List NP) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0, 0), (0, 48), (88, 0), (0, 48), (8, 0)],
  [(96, 0), (0, 176), (96, 0), (0, 16)],
  [(96, 0), (0, 176), (96, 0), (0, 16)],
  [(0, 96), (80, 0), (0, 16)],
  [(0, 48), (112, 0), (0, 92), (32, 0), (0, 4)],
  [(96, 0), (0, 128), (56, 0), (0, 8)],
  [(96, 0), (0, 128), (56, 0), (0, 8)],
  [(0, 96), (176, 0), (0, 120), (36, 0), (0, 4)],
  [(0, 48), (88, 0), (0, 60), (18, 0), (0, 2)],
  [(0, 48), (88, 0), (0, 60), (18, 0), (0, 2)],
  [(96, 0), (0, 80), (16, 0)],
  [(0, 96), (128, 0), (0, 56), (8, 0)],
  [(48, 0), (0, 40), (8, 0)],
  [(0, 96), (128, 0), (0, 56), (8, 0)],
  [(48, 0), (0, 40), (8, 0)],
  [(24, 0), (0, 20), (4, 0)],
  [(0, 0), (24, 0), (0, 20), (4, 0)],
  [(0, 48), (64, 0), (0, 28), (4, 0)],
  [(0, 0), (12, 0), (0, 10), (2, 0)],
  [(0, 48), (64, 0), (0, 28), (4, 0)],
  [(0, 48), (64, 0), (0, 28), (4, 0)],
  [(0, 0), (12, 0), (0, 10), (2, 0)],
  [(0, 48), (64, 0), (0, 28), (4, 0)],
  [(72, 0), (0, 120), (74, 0), (0, 20), (2, 0)],
  [(72, 0), (0, 120), (74, 0), (0, 20), (2, 0)],
  [(0, 48), (40, 0), (0, 8)],
  [(0, 48), (40, 0), (0, 8)],
  [(0, 48), (40, 0), (0, 8)],
  [(48, 0), (0, 64), (28, 0), (0, 4)],
  [(24, 0), (0, 32), (14, 0), (0, 2)],
  [(24, 0), (0, 32), (14, 0), (0, 2)],
  [(24, 0), (0, 20), (4, 0)]
]
set_option maxRecDepth 4096 in
private theorem gaB2Chunk0_ok :
    vec51EqOpt (accumBlockChunk51 0 4 monGaB2 TGaB2 oneMat1 peel3Dist (midXi0 3)) gaB2Chunk0 = true := rfl

private def gaB2Chunk1 : List (List NP) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []
]
set_option maxRecDepth 4096 in
private theorem gaB2Chunk1_ok :
    vec51EqOpt (accumBlockChunk51 4 8 monGaB2 TGaB2 oneMat1 peel3Dist (midXi0 3)) gaB2Chunk1 = true := rfl

private def gaB2Chunk2 : List (List NP) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []
]
set_option maxRecDepth 4096 in
private theorem gaB2Chunk2_ok :
    vec51EqOpt (accumBlockChunk51 8 12 monGaB2 TGaB2 oneMat1 peel3Dist (midXi0 3)) gaB2Chunk2 = true := rfl

private def gaB2Chunk3 : List (List NP) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []
]
set_option maxRecDepth 4096 in
private theorem gaB2Chunk3_ok :
    vec51EqOpt (accumBlockChunk51 12 17 monGaB2 TGaB2 oneMat1 peel3Dist (midXi0 3)) gaB2Chunk3 = true := rfl

private theorem gaB2Chunks_sum_ok :
    vec51Eq (vec51Add (vec51Add (vec51Add gaB2Chunk0 gaB2Chunk1) gaB2Chunk2) gaB2Chunk3) constVec_GA_b2 = true := rfl

lemma block_GA_b2_const_sound {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).IsHermitian)
    (Y : Fin 1 → Fin 1 → List NP) (v : Fin d → 𝕜) :
    (vec51ScalePoly (Y 0 0) constVec_GA_b2).length = 51 ∧
    evalVec51 (vec51ScalePoly (Y 0 0) constVec_GA_b2) (n : ℝ) (basisQF X v) =
      (peel3Dist.map fun pb => npVal pb.coeff *
        ∑ o : Fin pb.pAfter → Fin n,
          ∑ r : Fin 1, ∑ s : Fin 1,
            evalPolyNP (Y r s) (n : ℝ) *
            qForm ((∑ a : Fin 17, (evalPolyNP (TGaB2 r a) (n : ℝ) : 𝕜) •
                      evalOpenMon 3 (monGaB2 a).e (monGaB2 a).w X (o ∘ pb.subst))ᴴ *
                   evalMid (midXi0 3) X (o ∘ pb.subst) *
                   (∑ b : Fin 17, (evalPolyNP (TGaB2 s b) (n : ℝ) : 𝕜) •
                      evalOpenMon 3 (monGaB2 b).e (monGaB2 b).w X (o ∘ pb.subst))) v).sum := by
  let rowVal : Fin 17 → ℝ := fun a =>
    ∑ b : Fin 17, evalPolyNP (matTytEntry TGaB2 oneMat1 a b) (n : ℝ) *
      (peel3Dist.map fun pb => npVal pb.coeff *
        ∑ o : Fin pb.pAfter → Fin n,
          qForm ((evalOpenMon 3 (monGaB2 a).e (monGaB2 a).w X (o ∘ pb.subst))ᴴ *
            (List.map (fun mt => (npVal mt.coeff : 𝕜) •
              evalOpenMon 3 mt.eMid mt.wMid X (o ∘ pb.subst)) (midXi0 3)).sum *
            evalOpenMon 3 (monGaB2 b).e (monGaB2 b).w X (o ∘ pb.subst)) v).sum
  have hchunk : ∀ (lo hi : Nat) (cv : List (List NP)), cv.length = 51 →
      vec51EqOpt (accumBlockChunk51 lo hi monGaB2 TGaB2 oneMat1 peel3Dist (midXi0 3)) cv = true →
      evalVec51 cv (n : ℝ) (basisQF X v) = ∑ a : Fin 17, if lo ≤ a.1 ∧ a.1 < hi then rowVal a else 0 := by
    intro lo hi cv hcv hok
    unfold vec51EqOpt at hok
    cases hraw : accumBlockChunk51 lo hi monGaB2 TGaB2 oneMat1 peel3Dist (midXi0 3) with
    | none => rw [hraw] at hok; cases hok
    | some raw =>
      rw [hraw] at hok
      obtain ⟨hraw_l, hraw_e⟩ := accumBlockChunk51_foldA hX lo hi monGaB2
        (matTytEntry TGaB2 oneMat1) peel3Dist (midXi0 3) v 17 (fun a => a) vec51Zero raw List.length_replicate hraw
      rw [← evalVec51_eq_of_vec51Eq hraw_l hcv hok, hraw_e, evalVec51_zero, zero_add]
  have hc0 := hchunk 0 4 gaB2Chunk0 rfl gaB2Chunk0_ok
  have hc1 := hchunk 4 8 gaB2Chunk1 rfl gaB2Chunk1_ok
  have hc2 := hchunk 8 12 gaB2Chunk2 rfl gaB2Chunk2_ok
  have hc3 := hchunk 12 17 gaB2Chunk3 rfl gaB2Chunk3_ok
  have hl0 : gaB2Chunk0.length = 51 := rfl
  have hl1 : gaB2Chunk1.length = 51 := rfl
  have hl2 : gaB2Chunk2.length = 51 := rfl
  have hl3 : gaB2Chunk3.length = 51 := rfl
  have hclen : constVec_GA_b2.length = 51 := rfl
  have hla1 := vec51Add_length hl0 hl1
  have hla2 := vec51Add_length hla1 hl2
  have hla3 := vec51Add_length hla2 hl3
  have hconst_eval : evalVec51 constVec_GA_b2 (n : ℝ) (basisQF X v) = ∑ a : Fin 17, rowVal a := by
    rw [← evalVec51_eq_of_vec51Eq hla3 hclen gaB2Chunks_sum_ok,
      evalVec51_add hla2 hl3, evalVec51_add hla1 hl2, evalVec51_add hl0 hl1, hc0, hc1, hc2, hc3]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha := a.2
    simp only [Nat.zero_le, true_and, ha, and_true]
    split_ifs <;> first | omega | ring
  have hraw_eq : evalVec51 constVec_GA_b2 (n : ℝ) (basisQF X v) =
      (peel3Dist.map fun pb => npVal pb.coeff *
        ∑ o : Fin pb.pAfter → Fin n,
          ∑ r : Fin 1, ∑ s : Fin 1,
            evalPolyNP (oneMat1 r s) (n : ℝ) *
            qForm ((∑ a : Fin 17, (evalPolyNP (TGaB2 r a) (n : ℝ) : 𝕜) •
                      evalOpenMon 3 (monGaB2 a).e (monGaB2 a).w X (o ∘ pb.subst))ᴴ *
                   evalMid (midXi0 3) X (o ∘ pb.subst) *
                   (∑ b : Fin 17, (evalPolyNP (TGaB2 s b) (n : ℝ) : 𝕜) •
                      evalOpenMon 3 (monGaB2 b).e (monGaB2 b).w X (o ∘ pb.subst))) v).sum := by
    rw [hconst_eval]
    change (∑ a : Fin 17, ∑ b : Fin 17, evalPolyNP (matTytEntry TGaB2 oneMat1 a b) (n : ℝ) *
      (peel3Dist.map fun pb => npVal pb.coeff * ∑ o : Fin pb.pAfter → Fin n,
        qForm ((evalOpenMon 3 (monGaB2 a).e (monGaB2 a).w X (o ∘ pb.subst))ᴴ *
          evalMid (midXi0 3) X (o ∘ pb.subst) *
          evalOpenMon 3 (monGaB2 b).e (monGaB2 b).w X (o ∘ pb.subst)) v).sum) = _
    refine (accumBlock51_rearrange peel3Dist
      (fun a b => evalPolyNP (matTytEntry TGaB2 oneMat1 a b) (n : ℝ))
      (fun pb o a b =>
        qForm ((evalOpenMon 3 (monGaB2 a).e (monGaB2 a).w X (o ∘ pb.subst))ᴴ *
          evalMid (midXi0 3) X (o ∘ pb.subst) *
          evalOpenMon 3 (monGaB2 b).e (monGaB2 b).w X (o ∘ pb.subst)) v)).trans ?_
    refine congrArg List.sum (List.map_congr_left fun pb _ => ?_)
    refine congrArg (npVal pb.coeff * ·) (Finset.sum_congr rfl fun o _ => ?_)
    exact accumBlock51_step_o X monGaB2 TGaB2 oneMat1 (evalMid (midXi0 3) X (o ∘ pb.subst)) (o ∘ pb.subst) v
  refine ⟨by rw [vec51ScalePoly_length, hclen], ?_⟩
  rw [evalVec51_scalePoly hclen, hraw_eq]
  have hmul_list : ∀ (c : ℝ) (l : List ℝ), c * l.sum = (l.map (fun x => c * x)).sum := by
    intro c l; induction l with
    | nil => simp
    | cons x xs ih => simp [mul_add, ih]
  rw [hmul_list, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun pb _ => ?_)
  simp only [Function.comp_apply]
  have hone : evalPolyNP (oneMat1 0 0) (n : ℝ) = 1 := by simp [oneMat1, evalPolyNP, npVal]
  rw [← mul_assoc, mul_comm (evalPolyNP (Y 0 0) (n : ℝ)), mul_assoc, Finset.mul_sum]
  refine congrArg (npVal pb.coeff * ·) (Finset.sum_congr rfl fun o _ => ?_)
  simp only [Fin.sum_univ_one, hone, one_mul]

end RechtReAMGM
