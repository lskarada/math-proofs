module

public import RechtReAMGM.Wedderburn.SparseG0
public import RechtReAMGM.Wedderburn.SparseGA0
public import RechtReAMGM.Wedderburn.SparseGA1
public import RechtReAMGM.Wedderburn.SparseGB
public import RechtReAMGM.Wedderburn.GA2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
open Matrix BigOperators Finset
open scoped ComplexOrder

namespace RechtReAMGM

private theorem constVec_G0_b2_ok :
    vec51EqOpt (accumBlock51 monSnB2 TSnB2 oneMat1 peel2Dist (midOne 2)) constVec_G0_b2 = true := rfl
private theorem constVec_G0_b3_ok :
    vec51EqOpt (accumBlock51 monSnB3 TSnB3 oneMat1 peel2Free (midOne 2)) constVec_G0_b3 = true := rfl
set_option maxRecDepth 4096 in
private theorem constVec_GA_b3_ok :
    vec51EqOpt (accumBlock51 monGaB3 TGaB3 oneMat1 peel3Dist (midXi0 3)) constVec_GA_b3 = true := rfl
private theorem constVec_GB_b2_ok :
    vec51EqOpt (accumBlock51 monSnB2 TSnB2 oneMat1 peel2Dist (midB 2)) constVec_GB_b2 = true := rfl
private theorem constVec_GB_b3_ok :
    vec51EqOpt (accumBlock51 monSnB3 TSnB3 oneMat1 peel2Free (midB 2)) constVec_GB_b3 = true := rfl
private theorem constDW4_ok : vec51EqOpt (distinctWordVec51 4) constDW4 = true := rfl
set_option maxRecDepth 4096 in
private theorem constDW5_ok : vec51EqOpt (distinctWordVec51 5) constDW5 = true := rfl

def checkCertBlocksSym (cb : CertBlocks) : Bool :=
  checkSymPoly 4 cb.G0_b0 && checkSymPoly 4 cb.G0_b1 &&
  checkSymPoly 8 cb.GA_b0 && checkSymPoly 6 cb.GA_b1 &&
  checkSymPoly 4 cb.GB_b0 && checkSymPoly 4 cb.GB_b1

/-- Compute the total 51-bucket polynomial vector of a 12-block certificate
using ALL 97 precomputed sparse symmetric basis vectors + 6 precomputed `1×1` vectors (~100× faster!). -/
def sumCertBlocks51 (cb : CertBlocks) : List (List NP) :=
  let v0  := accumSymBasis51 4 cb.G0_b0 basisSparse_G0_b0
  let v1  := accumSymBasis51 4 cb.G0_b1 basisSparse_G0_b1
  let v2  := vec51ScalePoly (cb.G0_b2 0 0) constVec_G0_b2
  let v3  := vec51ScalePoly (cb.G0_b3 0 0) constVec_G0_b3
  let v4  := accumSymBasis51 8 cb.GA_b0 basisSparse_GA_b0
  let v5  := accumSymBasis51 6 cb.GA_b1 basisSparse_GA_b1
  let v6  := vec51ScalePoly (cb.GA_b2 0 0) constVec_GA_b2
  let v7  := vec51ScalePoly (cb.GA_b3 0 0) constVec_GA_b3
  let v8  := accumSymBasis51 4 cb.GB_b0 basisSparse_GB_b0
  let v9  := accumSymBasis51 4 cb.GB_b1 basisSparse_GB_b1
  let v10 := vec51ScalePoly (cb.GB_b2 0 0) constVec_GB_b2
  let v11 := vec51ScalePoly (cb.GB_b3 0 0) constVec_GB_b3
  let acc := vec51ScalePoly multSnB0 v0
  let acc := vec51Add acc (vec51ScalePoly multSnB1 v1)
  let acc := vec51Add acc (vec51ScalePoly multSnB2 v2)
  let acc := vec51Add acc (vec51ScalePoly multSnB3 v3)
  let acc := vec51Add acc (vec51ScalePoly multGaB0 v4)
  let acc := vec51Add acc (vec51ScalePoly multGaB1 v5)
  let acc := vec51Add acc (vec51ScalePoly multGaB2 v6)
  let acc := vec51Add acc (vec51ScalePoly multGaB3 v7)
  let acc := vec51Add acc (vec51ScalePoly multSnB0 v8)
  let acc := vec51Add acc (vec51ScalePoly multSnB1 v9)
  let acc := vec51Add acc (vec51ScalePoly multSnB2 v10)
  vec51Add acc (vec51ScalePoly multSnB3 v11)

/-- Target 51-bucket vector for `m = 4`:
`polyLCM * D4 * F_0 - sign * (polyLCM * 720000 * n^5 * (n-1) * (n-2)) * distinctWordSum 4`. -/
def polyD4 : List NP :=
  polyScale (720000, 0) (polyMul pN2 (polyMul (pSq pNm1) (polyMul (pSq pNm2) pNm3)))

def polyC4 : List NP :=
  polyMul polyLCM (polyScale (720000, 0) (polyMul pN (polyMul pNm1 pNm2)))

def targetVec51Deg4 (sign : NP) : List (List NP) :=
  let scaleDw := polyScale (npNeg sign) (polyMul polyC4 pN4)
  let base := vec51ScalePoly scaleDw constDW4
  listAddPolyAt 0 (polyMul polyLCM polyD4) base

def checkCertIdentityDeg4 (sign : NP) (cb : CertBlocks) : Bool :=
  checkCertBlocksSym cb && vec51Eq (sumCertBlocks51 cb) (targetVec51Deg4 sign)

/-- Target 51-bucket vector for `m = 5`:
`polyLCM * D5 * F_0 - sign * (polyLCM * 1440000 * n^6 * (n-1) * (n-2)) * distinctWordSum 5`. -/
def polyD5 : List NP :=
  polyScale (1440000, 0) (polyMul pN2 (polyMul (pSq pNm1) (polyMul (pSq pNm2) (polyMul pNm3 pNm4))))

def polyC5 : List NP :=
  polyMul polyLCM (polyScale (1440000, 0) (polyMul pN (polyMul pNm1 pNm2)))

def targetVec51Deg5 (sign : NP) : List (List NP) :=
  let pN5 := polyMul pN pN4
  let scaleDw := polyScale (npNeg sign) (polyMul polyC5 pN5)
  let base := vec51ScalePoly scaleDw constDW5
  listAddPolyAt 0 (polyMul polyLCM polyD5) base

def checkCertIdentityDeg5 (sign : NP) (cb : CertBlocks) : Bool :=
  checkCertBlocksSym cb && vec51Eq (sumCertBlocks51 cb) (targetVec51Deg5 sign)

private lemma block_nonneg_free {d n p k m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜)
    (pe : List (PeelBranch p)) (hpe : pe = [⟨(1, 0), p, id⟩])
    (mons : Fin m → OpenMonDesc p) (T : Fin k → Fin m → List NP) (Y : Fin k → Fin k → List NP)
    (mids : List (MidTerm p))
    (hH : ∀ o : Fin p → Fin n,
      ((mids.map fun mt => (npVal mt.coeff : 𝕜) • evalOpenMon p mt.eMid mt.wMid X o).sum).PosSemidef)
    (hY : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin k → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin k, ∑ s : Fin k, evalPolyNP (Y r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v) :
    0 ≤ (pe.map fun pb => npVal pb.coeff *
      ∑ o : Fin pb.pAfter → Fin n,
        ∑ r : Fin k, ∑ s : Fin k,
          evalPolyNP (Y r s) (n : ℝ) *
          qForm ((∑ a : Fin m, (evalPolyNP (T r a) (n : ℝ) : 𝕜) •
                    evalOpenMon p (mons a).e (mons a).w X (o ∘ pb.subst))ᴴ *
                 (mids.map fun mt => (npVal mt.coeff : 𝕜) •
                    evalOpenMon p mt.eMid mt.wMid X (o ∘ pb.subst)).sum *
                 (∑ b : Fin m, (evalPolyNP (T s b) (n : ℝ) : 𝕜) •
                    evalOpenMon p (mons b).e (mons b).w X (o ∘ pb.subst))) v).sum := by
  rw [hpe]
  simp only [List.map_singleton, List.sum_singleton, Function.comp_id]
  have h1 : npVal (1, 0) = 1 := by unfold npVal; simp
  rw [h1, one_mul]
  exact Finset.sum_nonneg fun o _ => hY (hH o) _ v

private lemma block_nonneg_dist2 {d n k m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜)
    (mons : Fin m → OpenMonDesc 2) (T : Fin k → Fin m → List NP) (Y : Fin k → Fin k → List NP)
    (mids : List (MidTerm 2))
    (hH : ∀ o : Fin 2 → Fin n,
      ((mids.map fun mt => (npVal mt.coeff : 𝕜) • evalOpenMon 2 mt.eMid mt.wMid X o).sum).PosSemidef)
    (hY : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin k → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin k, ∑ s : Fin k, evalPolyNP (Y r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v) :
    0 ≤ (peel2Dist.map fun pb => npVal pb.coeff *
      ∑ o : Fin pb.pAfter → Fin n,
        ∑ r : Fin k, ∑ s : Fin k,
          evalPolyNP (Y r s) (n : ℝ) *
          qForm ((∑ a : Fin m, (evalPolyNP (T r a) (n : ℝ) : 𝕜) •
                    evalOpenMon 2 (mons a).e (mons a).w X (o ∘ pb.subst))ᴴ *
                 (mids.map fun mt => (npVal mt.coeff : 𝕜) •
                    evalOpenMon 2 mt.eMid mt.wMid X (o ∘ pb.subst)).sum *
                 (∑ b : Fin m, (evalPolyNP (T s b) (n : ℝ) : 𝕜) •
                    evalOpenMon 2 (mons b).e (mons b).w X (o ∘ pb.subst))) v).sum := by
  let g : (Fin 2 → Fin n) → ℝ := fun o =>
    ∑ r : Fin k, ∑ s : Fin k,
      evalPolyNP (Y r s) (n : ℝ) *
      qForm ((∑ a : Fin m, (evalPolyNP (T r a) (n : ℝ) : 𝕜) •
                evalOpenMon 2 (mons a).e (mons a).w X o)ᴴ *
             (mids.map fun mt => (npVal mt.coeff : 𝕜) •
                evalOpenMon 2 mt.eMid mt.wMid X o).sum *
             (∑ b : Fin m, (evalPolyNP (T s b) (n : ℝ) : 𝕜) •
                evalOpenMon 2 (mons b).e (mons b).w X o)) v
  let mk2 : Fin n → Fin n → (Fin 2 → Fin n) := fun i j t => if t.1 = 0 then i else j
  have hf_nn : 0 ≤ ∑ i : Fin n, ∑ j ∈ (univ : Finset (Fin n)).erase i, g (mk2 i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hY (hH (mk2 i j)) _ v
  rw [sum_distinct2 (fun i j => g (mk2 i j))] at hf_nn
  change 0 ≤ (peel2Dist.map fun pb => npVal pb.coeff * ∑ o : Fin pb.pAfter → Fin n, g (o ∘ pb.subst)).sum
  simp only [peel2Dist, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hc1 : npVal (1, 0) = 1 := by unfold npVal; simp
  have hcm1 : npVal (0, 1) = -1 := by unfold npVal; simp
  rw [hc1, hcm1]
  have hs0 : (∑ o : Fin 2 → Fin n, g (o ∘ id)) = ∑ o : Fin 2 → Fin n, g (mk2 (o 0) (o 1)) :=
    Finset.sum_congr rfl fun o _ => congrArg g (by funext t; fin_cases t <;> rfl)
  have hs1 : (∑ o : Fin 1 → Fin n, g (o ∘ fun _ : Fin 2 => (0 : Fin 1))) =
      ∑ o : Fin 1 → Fin n, g (mk2 (o 0) (o 0)) :=
    Finset.sum_congr rfl fun o _ => congrArg g (by funext t; fin_cases t <;> rfl)
  rw [hs0, hs1]; linarith

private lemma block_nonneg_dist3 {d n k m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Fin n → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜)
    (mons : Fin m → OpenMonDesc 3) (T : Fin k → Fin m → List NP) (Y : Fin k → Fin k → List NP)
    (mids : List (MidTerm 3))
    (hH : ∀ o : Fin 3 → Fin n,
      ((mids.map fun mt => (npVal mt.coeff : 𝕜) • evalOpenMon 3 mt.eMid mt.wMid X o).sum).PosSemidef)
    (hY : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin k → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin k, ∑ s : Fin k, evalPolyNP (Y r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v) :
    0 ≤ (peel3Dist.map fun pb => npVal pb.coeff *
      ∑ o : Fin pb.pAfter → Fin n,
        ∑ r : Fin k, ∑ s : Fin k,
          evalPolyNP (Y r s) (n : ℝ) *
          qForm ((∑ a : Fin m, (evalPolyNP (T r a) (n : ℝ) : 𝕜) •
                    evalOpenMon 3 (mons a).e (mons a).w X (o ∘ pb.subst))ᴴ *
                 (mids.map fun mt => (npVal mt.coeff : 𝕜) •
                    evalOpenMon 3 mt.eMid mt.wMid X (o ∘ pb.subst)).sum *
                 (∑ b : Fin m, (evalPolyNP (T s b) (n : ℝ) : 𝕜) •
                    evalOpenMon 3 (mons b).e (mons b).w X (o ∘ pb.subst))) v).sum := by
  let g : (Fin 3 → Fin n) → ℝ := fun o =>
    ∑ r : Fin k, ∑ s : Fin k,
      evalPolyNP (Y r s) (n : ℝ) *
      qForm ((∑ a : Fin m, (evalPolyNP (T r a) (n : ℝ) : 𝕜) •
                evalOpenMon 3 (mons a).e (mons a).w X o)ᴴ *
             (mids.map fun mt => (npVal mt.coeff : 𝕜) •
                evalOpenMon 3 mt.eMid mt.wMid X o).sum *
             (∑ b : Fin m, (evalPolyNP (T s b) (n : ℝ) : 𝕜) •
                evalOpenMon 3 (mons b).e (mons b).w X o)) v
  let mk3 : Fin n → Fin n → Fin n → (Fin 3 → Fin n) :=
    fun i j l t => if t.1 = 0 then i else if t.1 = 1 then j else l
  have hf_nn : 0 ≤ ∑ i0 : Fin n, ∑ j ∈ (univ : Finset (Fin n)).erase i0,
      ∑ l ∈ ((univ : Finset (Fin n)).erase i0).erase j, g (mk3 i0 j l) :=
    Finset.sum_nonneg fun i0 _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun l _ => hY (hH (mk3 i0 j l)) _ v
  rw [sum_distinct3 (fun i j l => g (mk3 i j l))] at hf_nn
  change 0 ≤ (peel3Dist.map fun pb => npVal pb.coeff * ∑ o : Fin pb.pAfter → Fin n, g (o ∘ pb.subst)).sum
  simp only [peel3Dist, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hc1 : npVal (1, 0) = 1 := by unfold npVal; simp
  have hcm1 : npVal (0, 1) = -1 := by unfold npVal; simp
  have hc2 : npVal (2, 0) = 2 := by unfold npVal; simp
  rw [hc1, hcm1, hc2]
  have hs0 : (∑ o : Fin 3 → Fin n, g (o ∘ id)) = ∑ o : Fin 3 → Fin n, g (mk3 (o 0) (o 1) (o 2)) :=
    Finset.sum_congr rfl fun o _ => congrArg g (by funext t; fin_cases t <;> rfl)
  have hs1 : (∑ o : Fin 2 → Fin n, g (o ∘ fun i : Fin 3 => if i.1 = 2 then (1 : Fin 2) else 0)) =
      ∑ o : Fin 2 → Fin n, g (mk3 (o 0) (o 0) (o 1)) :=
    Finset.sum_congr rfl fun o _ => congrArg g (by funext t; fin_cases t <;> rfl)
  have hs2 : (∑ o : Fin 2 → Fin n, g (o ∘ fun i : Fin 3 => if i.1 = 1 then (1 : Fin 2) else 0)) =
      ∑ o : Fin 2 → Fin n, g (mk3 (o 0) (o 1) (o 0)) :=
    Finset.sum_congr rfl fun o _ => congrArg g (by funext t; fin_cases t <;> rfl)
  have hs3 : (∑ o : Fin 2 → Fin n, g (o ∘ fun i : Fin 3 => if i.1 = 0 then (0 : Fin 2) else 1)) =
      ∑ o : Fin 2 → Fin n, g (mk3 (o 0) (o 1) (o 1)) :=
    Finset.sum_congr rfl fun o _ => congrArg g (by funext t; fin_cases t <;> rfl)
  have hs4 : (∑ o : Fin 1 → Fin n, g (o ∘ fun _ : Fin 3 => (0 : Fin 1))) =
      ∑ o : Fin 1 → Fin n, g (mk3 (o 0) (o 0) (o 0)) :=
    Finset.sum_congr rfl fun o _ => congrArg g (by funext t; fin_cases t <;> rfl)
  rw [hs0, hs1, hs2, hs3, hs4]; linarith

/-- Helper: every `12`-block certificate whose 12 blocks are PSD gives `0 ≤ evalVec51 lhs n (basisQF X v)`. -/
lemma sumCertBlocks51_nonneg {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : Fin n → Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ i, (X i).PosSemidef)
    (hB : ((1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, X i).PosSemidef)
    (cb : CertBlocks)
    (hsym : checkCertBlocksSym cb = true)
    (h0  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 4 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 4, ∑ s : Fin 4, evalPolyNP (cb.G0_b0 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h1  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 4 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 4, ∑ s : Fin 4, evalPolyNP (cb.G0_b1 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h2  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.G0_b2 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h3  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.G0_b3 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h4  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 8 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 8, ∑ s : Fin 8, evalPolyNP (cb.GA_b0 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h5  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 6 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 6, ∑ s : Fin 6, evalPolyNP (cb.GA_b1 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h6  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.GA_b2 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h7  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.GA_b3 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h8  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 4 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 4, ∑ s : Fin 4, evalPolyNP (cb.GB_b0 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h9  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 4 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 4, ∑ s : Fin 4, evalPolyNP (cb.GB_b1 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h10 : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.GB_b2 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h11 : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.GB_b3 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (v : Fin d → 𝕜) :
    (sumCertBlocks51 cb).length = 51 ∧ 0 ≤ evalVec51 (sumCertBlocks51 cb) (n : ℝ) (basisQF X v) := by
  have hXh : ∀ i, (X i).IsHermitian := fun i => (hX i).1
  have h1_psd : (1 : Matrix (Fin d) (Fin d) 𝕜).PosSemidef := Matrix.PosSemidef.one
  unfold checkCertBlocksSym at hsym
  simp only [Bool.and_eq_true] at hsym
  obtain ⟨⟨⟨⟨⟨hsym0, hsym1⟩, hsym4⟩, hsym5⟩, hsym8⟩, hsym9⟩ := hsym
  unfold sumCertBlocks51
  let v0  := accumSymBasis51 4 cb.G0_b0 basisSparse_G0_b0
  let v1  := accumSymBasis51 4 cb.G0_b1 basisSparse_G0_b1
  let v2  := vec51ScalePoly (cb.G0_b2 0 0) constVec_G0_b2
  let v3  := vec51ScalePoly (cb.G0_b3 0 0) constVec_G0_b3
  let v4  := accumSymBasis51 8 cb.GA_b0 basisSparse_GA_b0
  let v5  := accumSymBasis51 6 cb.GA_b1 basisSparse_GA_b1
  let v6  := vec51ScalePoly (cb.GA_b2 0 0) constVec_GA_b2
  let v7  := vec51ScalePoly (cb.GA_b3 0 0) constVec_GA_b3
  let v8  := accumSymBasis51 4 cb.GB_b0 basisSparse_GB_b0
  let v9  := accumSymBasis51 4 cb.GB_b1 basisSparse_GB_b1
  let v10 := vec51ScalePoly (cb.GB_b2 0 0) constVec_GB_b2
  let v11 := vec51ScalePoly (cb.GB_b3 0 0) constVec_GB_b3
  obtain ⟨hl0, he0⟩   := block_sym_basis_sound hXh monSnB0 TSnB0 cb.G0_b0 (checkSymPoly_spec hsym0 (n : ℝ)) peel0 (midOne 0) basisSparse_G0_b0 basisSparse_G0_b0_ok v
  obtain ⟨hl1, he1⟩   := block_sym_basis_sound hXh monSnB1 TSnB1 cb.G0_b1 (checkSymPoly_spec hsym1 (n : ℝ)) peel1 (midOne 1) basisSparse_G0_b1 basisSparse_G0_b1_ok v
  obtain ⟨hl2, he2⟩   := block_1x1_const_sound hXh monSnB2 TSnB2 cb.G0_b2 peel2Dist (midOne 2) constVec_G0_b2 rfl constVec_G0_b2_ok v
  obtain ⟨hl3, he3⟩   := block_1x1_const_sound hXh monSnB3 TSnB3 cb.G0_b3 peel2Free (midOne 2) constVec_G0_b3 rfl constVec_G0_b3_ok v
  obtain ⟨hl4, he4⟩   := block_sym_basis_sound hXh monGaB0 TGaB0 cb.GA_b0 (checkSymPoly_spec hsym4 (n : ℝ)) peel1 (midXi0 1) basisSparse_GA_b0 basisSparse_GA_b0_ok v
  obtain ⟨hl5, he5⟩   := block_sym_basis_sound hXh monGaB1 TGaB1 cb.GA_b1 (checkSymPoly_spec hsym5 (n : ℝ)) peel2Dist (midXi0 2) basisSparse_GA_b1 basisSparse_GA_b1_ok v
  obtain ⟨hl6, he6⟩   := block_GA_b2_const_sound hXh cb.GA_b2 v
  obtain ⟨hl7, he7⟩   := block_1x1_const_sound hXh monGaB3 TGaB3 cb.GA_b3 peel3Dist (midXi0 3) constVec_GA_b3 rfl constVec_GA_b3_ok v
  obtain ⟨hl8, he8⟩   := block_sym_basis_sound hXh monSnB0 TSnB0 cb.GB_b0 (checkSymPoly_spec hsym8 (n : ℝ)) peel0 (midB 0) basisSparse_GB_b0 basisSparse_GB_b0_ok v
  obtain ⟨hl9, he9⟩   := block_sym_basis_sound hXh monSnB1 TSnB1 cb.GB_b1 (checkSymPoly_spec hsym9 (n : ℝ)) peel1 (midB 1) basisSparse_GB_b1 basisSparse_GB_b1_ok v
  obtain ⟨hl10, he10⟩ := block_1x1_const_sound hXh monSnB2 TSnB2 cb.GB_b2 peel2Dist (midB 2) constVec_GB_b2 rfl constVec_GB_b2_ok v
  obtain ⟨hl11, he11⟩ := block_1x1_const_sound hXh monSnB3 TSnB3 cb.GB_b3 peel2Free (midB 2) constVec_GB_b3 rfl constVec_GB_b3_ok v
  -- Middle matrix simplification lemmas
  have hmidOne : ∀ (p : ℕ) (o : Fin p → Fin n),
      ((midOne p).map fun mt => (npVal mt.coeff : 𝕜) • evalOpenMon p mt.eMid mt.wMid X o).sum = 1 := by
    intro p o
    simp only [midOne, List.map_singleton, List.sum_singleton, evalOpenMon, List.map_nil,
      List.prod_nil, Fintype.sum_unique]
    unfold npVal; simp
  have hmidB : ∀ (p : ℕ) (o : Fin p → Fin n),
      ((midB p).map fun mt => (npVal mt.coeff : 𝕜) • evalOpenMon p mt.eMid mt.wMid X o).sum =
      (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, X i := by
    intro p o
    simp only [midB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      evalOpenMon, List.prod_nil, Fintype.sum_unique, List.prod_singleton, Sum.elim_inr]
    have hsum1 : (∑ g : Fin 1 → Fin n, X (g 0)) = ∑ i : Fin n, X i := by
      let e1 : (Fin 1 → Fin n) ≃ Fin n :=
        { toFun := fun g => g 0, invFun := fun i _ => i,
          left_inv := fun g => by funext j; fin_cases j; rfl, right_inv := fun _ => rfl }
      exact Fintype.sum_equiv e1 _ _ fun _ => rfl
    rw [hsum1]
    unfold npVal; simp [sub_eq_add_neg]
  have hmidXi0 : ∀ (p : ℕ) (hp : 0 < p) (o : Fin p → Fin n),
      ((midXi0 p hp).map fun mt => (npVal mt.coeff : 𝕜) • evalOpenMon p mt.eMid mt.wMid X o).sum =
      X (o ⟨0, hp⟩) := by
    intro p hp o
    simp only [midXi0, List.map_singleton, List.sum_singleton, evalOpenMon, List.map_singleton,
      List.prod_singleton, Sum.elim_inl, Fintype.sum_unique]
    unfold npVal; simp
  -- Nonnegativity of all 8 multipliers (products of squares!)
  have hm_nn : ∀ p : List NP, 0 ≤ evalPolyNP (pSq p) (n : ℝ) := fun p => by
    unfold pSq; rw [evalPolyNP_mul]; exact mul_self_nonneg _
  have hmN2 : 0 ≤ evalPolyNP pN2 (n : ℝ) := by
    have h : evalPolyNP pN2 (n : ℝ) = (n : ℝ) ^ 2 := by
      simp only [pN2, evalPolyNP, npVal]; norm_num; ring
    rw [h]; positivity
  have hmN4 : 0 ≤ evalPolyNP pN4 (n : ℝ) := by
    have h : evalPolyNP pN4 (n : ℝ) = (n : ℝ) ^ 4 := by
      simp only [pN4, evalPolyNP, npVal]; norm_num; ring
    rw [h]; positivity
  have hmSnB0 : 0 ≤ evalPolyNP multSnB0 (n : ℝ) := by
    unfold multSnB0; rw [evalPolyNP_scale, evalPolyNP_mul, evalPolyNP_mul, evalPolyNP_mul]
    have h4 : (0 : ℝ) ≤ npVal (4, 0) := by unfold npVal; simp
    exact mul_nonneg h4 (mul_nonneg hmN2 (mul_nonneg (hm_nn _) (mul_nonneg (hm_nn _) (hm_nn _))))
  have hmSnB1 : 0 ≤ evalPolyNP multSnB1 (n : ℝ) := by
    unfold multSnB1; rw [evalPolyNP_mul, evalPolyNP_mul, evalPolyNP_mul]
    exact mul_nonneg hmN2 (mul_nonneg (hm_nn _) (mul_nonneg (hm_nn _) (hm_nn _)))
  have hmSnB2 : 0 ≤ evalPolyNP multSnB2 (n : ℝ) := by
    unfold multSnB2; rw [evalPolyNP_mul]; exact mul_nonneg hmN4 (hm_nn _)
  have hmGaB0 : 0 ≤ evalPolyNP multGaB0 (n : ℝ) := by
    unfold multGaB0; rw [evalPolyNP_scale, evalPolyNP_mul, evalPolyNP_mul]
    have h4 : (0 : ℝ) ≤ npVal (4, 0) := by unfold npVal; simp
    exact mul_nonneg h4 (mul_nonneg (hm_nn _) (mul_nonneg (hm_nn _) (hm_nn _)))
  have hmGaB1 : 0 ≤ evalPolyNP multGaB1 (n : ℝ) := by
    unfold multGaB1; rw [evalPolyNP_mul, evalPolyNP_mul]
    exact mul_nonneg hmN4 (mul_nonneg (hm_nn _) (hm_nn _))
  have hmGaB2 : 0 ≤ evalPolyNP multGaB2 (n : ℝ) := by
    unfold multGaB2; rw [evalPolyNP_mul]; exact mul_nonneg hmN4 (hm_nn _)
  have hv0_nn  : 0 ≤ evalVec51 v0  (n : ℝ) (basisQF X v) := he0 ▸ block_nonneg_free X v peel0 rfl _ _ _ _ (fun o => by rw [hmidOne]; exact h1_psd) h0
  have hv1_nn  : 0 ≤ evalVec51 v1  (n : ℝ) (basisQF X v) := he1 ▸ block_nonneg_free X v peel1 rfl _ _ _ _ (fun o => by rw [hmidOne]; exact h1_psd) h1
  have hv2_nn  : 0 ≤ evalVec51 v2  (n : ℝ) (basisQF X v) := he2 ▸ block_nonneg_dist2 X v _ _ _ _ (fun o => by rw [hmidOne]; exact h1_psd) h2
  have hv3_nn  : 0 ≤ evalVec51 v3  (n : ℝ) (basisQF X v) := he3 ▸ block_nonneg_free X v peel2Free rfl _ _ _ _ (fun o => by rw [hmidOne]; exact h1_psd) h3
  have hv4_nn  : 0 ≤ evalVec51 v4  (n : ℝ) (basisQF X v) := he4 ▸ block_nonneg_free X v peel1 rfl _ _ _ _ (fun o => by rw [hmidXi0]; exact hX _) h4
  have hv5_nn  : 0 ≤ evalVec51 v5  (n : ℝ) (basisQF X v) := he5 ▸ block_nonneg_dist2 X v _ _ _ _ (fun o => by rw [hmidXi0]; exact hX _) h5
  have hv6_nn  : 0 ≤ evalVec51 v6  (n : ℝ) (basisQF X v) := he6 ▸ block_nonneg_dist3 X v _ _ _ _ (fun o => by rw [hmidXi0]; exact hX _) h6
  have hv7_nn  : 0 ≤ evalVec51 v7  (n : ℝ) (basisQF X v) := he7 ▸ block_nonneg_dist3 X v _ _ _ _ (fun o => by rw [hmidXi0]; exact hX _) h7
  have hv8_nn  : 0 ≤ evalVec51 v8  (n : ℝ) (basisQF X v) := he8 ▸ block_nonneg_free X v peel0 rfl _ _ _ _ (fun o => by rw [hmidB]; exact hB) h8
  have hv9_nn  : 0 ≤ evalVec51 v9  (n : ℝ) (basisQF X v) := he9 ▸ block_nonneg_free X v peel1 rfl _ _ _ _ (fun o => by rw [hmidB]; exact hB) h9
  have hv10_nn : 0 ≤ evalVec51 v10 (n : ℝ) (basisQF X v) := he10 ▸ block_nonneg_dist2 X v _ _ _ _ (fun o => by rw [hmidB]; exact hB) h10
  have hv11_nn : 0 ≤ evalVec51 v11 (n : ℝ) (basisQF X v) := he11 ▸ block_nonneg_free X v peel2Free rfl _ _ _ _ (fun o => by rw [hmidB]; exact hB) h11
  -- Length & nonnegativity of the 12-term sum
  have ls0  : (vec51ScalePoly multSnB0 v0).length = 51  := by rw [vec51ScalePoly_length, hl0]
  have ls1  : (vec51ScalePoly multSnB1 v1).length = 51  := by rw [vec51ScalePoly_length, hl1]
  have ls2  : (vec51ScalePoly multSnB2 v2).length = 51  := by rw [vec51ScalePoly_length, hl2]
  have ls3  : (vec51ScalePoly multSnB3 v3).length = 51  := by rw [vec51ScalePoly_length, hl3]
  have ls4  : (vec51ScalePoly multGaB0 v4).length = 51  := by rw [vec51ScalePoly_length, hl4]
  have ls5  : (vec51ScalePoly multGaB1 v5).length = 51  := by rw [vec51ScalePoly_length, hl5]
  have ls6  : (vec51ScalePoly multGaB2 v6).length = 51  := by rw [vec51ScalePoly_length, hl6]
  have ls7  : (vec51ScalePoly multGaB3 v7).length = 51  := by rw [vec51ScalePoly_length, hl7]
  have ls8  : (vec51ScalePoly multSnB0 v8).length = 51  := by rw [vec51ScalePoly_length, hl8]
  have ls9  : (vec51ScalePoly multSnB1 v9).length = 51  := by rw [vec51ScalePoly_length, hl9]
  have ls10 : (vec51ScalePoly multSnB2 v10).length = 51 := by rw [vec51ScalePoly_length, hl10]
  have ls11 : (vec51ScalePoly multSnB3 v11).length = 51 := by rw [vec51ScalePoly_length, hl11]
  have la1  := vec51Add_length ls0 ls1
  have la2  := vec51Add_length la1 ls2
  have la3  := vec51Add_length la2 ls3
  have la4  := vec51Add_length la3 ls4
  have la5  := vec51Add_length la4 ls5
  have la6  := vec51Add_length la5 ls6
  have la7  := vec51Add_length la6 ls7
  have la8  := vec51Add_length la7 ls8
  have la9  := vec51Add_length la8 ls9
  have la10 := vec51Add_length la9 ls10
  have la11 := vec51Add_length la10 ls11
  refine ⟨la11, ?_⟩
  rw [evalVec51_add la10 ls11, evalVec51_add la9 ls10, evalVec51_add la8 ls9,
    evalVec51_add la7 ls8, evalVec51_add la6 ls7, evalVec51_add la5 ls6,
    evalVec51_add la4 ls5, evalVec51_add la3 ls4, evalVec51_add la2 ls3,
    evalVec51_add la1 ls2, evalVec51_add ls0 ls1,
    evalVec51_scalePoly hl0, evalVec51_scalePoly hl1, evalVec51_scalePoly hl2,
    evalVec51_scalePoly hl3, evalVec51_scalePoly hl4, evalVec51_scalePoly hl5,
    evalVec51_scalePoly hl6, evalVec51_scalePoly hl7, evalVec51_scalePoly hl8,
    evalVec51_scalePoly hl9, evalVec51_scalePoly hl10, evalVec51_scalePoly hl11]
  have t0  := mul_nonneg hmSnB0 hv0_nn
  have t1  := mul_nonneg hmSnB1 hv1_nn
  have t2  := mul_nonneg hmSnB2 hv2_nn
  have t3  := mul_nonneg hmSnB1 hv3_nn
  have t4  := mul_nonneg hmGaB0 hv4_nn
  have t5  := mul_nonneg hmGaB1 hv5_nn
  have t6  := mul_nonneg hmGaB2 hv6_nn
  have t7  := mul_nonneg hmGaB1 hv7_nn
  have t8  := mul_nonneg hmSnB0 hv8_nn
  have t9  := mul_nonneg hmSnB1 hv9_nn
  have t10 := mul_nonneg hmSnB2 hv10_nn
  have t11 := mul_nonneg hmSnB1 hv11_nn
  dsimp only [multSnB3, multGaB3]
  linarith

/-- Scaling helper: `distinctWordSum m A = ((n : ℝ)^m : 𝕜) • distinctWordSum m ((n⁻¹ : 𝕜) • A)`. -/
lemma distinctWordSum_smul_inv {d n m : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 1 ≤ n)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜) :
    let X : Fin n → Matrix (Fin d) (Fin d) 𝕜 := fun i => (((n : ℝ)⁻¹ : ℝ) : 𝕜) • A i
    distinctWordSum m A = (((n : ℝ) ^ m : ℝ) : 𝕜) • distinctWordSum m X := by
  intro X
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk : ((n : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hnr
  have hAX : ∀ i, A i = ((n : ℝ) : 𝕜) • X i := by
    intro i; dsimp only [X]; rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hnr]; simp
  unfold distinctWordSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : ∀ (k : ℕ) (f : Fin k → Matrix (Fin d) (Fin d) 𝕜),
      (List.ofFn fun i => ((n : ℝ) : 𝕜) • f i).prod =
      (((n : ℝ) ^ k : ℝ) : 𝕜) • (List.ofFn f).prod := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro f
      rw [List.ofFn_succ, List.prod_cons, ih (fun i => f i.succ),
        List.ofFn_succ, List.prod_cons, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← RCLike.ofReal_mul, pow_succ']
  simp_rw [hAX]
  exact hprod m (fun k => X (σ k))

lemma posSemidef_smul_nonneg {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin d) (Fin d) 𝕜} (hM : M.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    ((r : 𝕜) • M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, hM.1.eq]
  · intro x
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hrk : (0 : 𝕜) ≤ (r : 𝕜) := RCLike.ofReal_nonneg.mpr hr
    exact mul_nonneg hrk (hM.dotProduct_mulVec_nonneg x)

/-- Master Theorem for `m = 4` (`n ≥ 4`): ONE `rfl` (`checkCertIdentityDeg4`) + 12 block PSD proofs! -/
theorem cert_deg4_bound {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 4 ≤ n)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i).PosSemidef)
    (sign : NP) (cb : CertBlocks)
    (hid : checkCertIdentityDeg4 sign cb = true)
    (h0  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 4 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 4, ∑ s : Fin 4, evalPolyNP (cb.G0_b0 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h1  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 4 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 4, ∑ s : Fin 4, evalPolyNP (cb.G0_b1 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h2  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.G0_b2 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h3  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.G0_b3 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h4  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 8 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 8, ∑ s : Fin 8, evalPolyNP (cb.GA_b0 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h5  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 6 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 6, ∑ s : Fin 6, evalPolyNP (cb.GA_b1 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h6  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.GA_b2 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h7  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.GA_b3 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h8  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 4 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 4, ∑ s : Fin 4, evalPolyNP (cb.GB_b0 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h9  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 4 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 4, ∑ s : Fin 4, evalPolyNP (cb.GB_b1 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h10 : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.GB_b2 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h11 : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.GB_b3 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (v : Fin d → 𝕜) :
    0 ≤ (Nat.descFactorial n 4 : ℝ) * qForm 1 v - npVal sign * qForm (distinctWordSum 4 A) v := by
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hnr)
  let X : Fin n → Matrix (Fin d) (Fin d) 𝕜 := fun i => (((n : ℝ)⁻¹ : ℝ) : 𝕜) • A i
  have hX : ∀ i, (X i).PosSemidef := fun i => posSemidef_smul_nonneg (hA i) hinv_nn
  have hB : ((1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, X i).PosSemidef := by
    have hBeq : (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, X i =
        (((n : ℝ)⁻¹ : ℝ) : 𝕜) • ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i) := by
      rw [smul_sub, smul_smul, Finset.smul_sum]
      have h1 : (((n : ℝ)⁻¹ : ℝ) : 𝕜) * (n : 𝕜) = 1 := by
        have hcast : ((n : ℝ) : 𝕜) = (n : 𝕜) := by simp
        rw [← hcast, ← RCLike.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hnr)]; simp
      rw [h1, one_smul]
    rw [hBeq]
    exact posSemidef_smul_nonneg hsum hinv_nn
  unfold checkCertIdentityDeg4 at hid
  simp only [Bool.and_eq_true] at hid
  obtain ⟨hsym, hid_eq⟩ := hid
  obtain ⟨hlhs_len, hlhs_nn⟩ :=
    sumCertBlocks51_nonneg hX hB cb hsym h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 v
  have hdw_ok : vec51EqOpt (distinctWordVec51 4) constDW4 = true := constDW4_ok
  unfold vec51EqOpt at hdw_ok
  cases hdw : distinctWordVec51 4 with
  | none => rw [hdw] at hdw_ok; cases hdw_ok
  | some dw =>
    rw [hdw] at hdw_ok
    obtain ⟨hdw_len, hdw_eval⟩ := distinctWordVec51_sound (fun i => (hX i).1) v hdw
    have hcdw_len : constDW4.length = 51 := rfl
    have hcdw_eval : evalVec51 constDW4 (n : ℝ) (basisQF X v) = qForm (distinctWordSum 4 X) v := by
      rw [← evalVec51_eq_of_vec51Eq hdw_len hcdw_len hdw_ok, hdw_eval]
    have hbase_len : (vec51ScalePoly (polyScale (npNeg sign) (polyMul polyC4 pN4)) constDW4).length = 51 := by
      rw [vec51ScalePoly_length, hcdw_len]
    have hrhs_len : (targetVec51Deg4 sign).length = 51 := by
      unfold targetVec51Deg4; rw [listAddPolyAt_length, hbase_len]
    have heq := evalVec51_eq_of_vec51Eq hlhs_len hrhs_len hid_eq (n : ℝ) (basisQF X v)
    rw [heq] at hlhs_nn
    unfold targetVec51Deg4 at hlhs_nn
    rw [evalVec51_addAt ⟨0, by omega⟩ _ _ hbase_len,
      evalVec51_scalePoly hcdw_len, hcdw_eval] at hlhs_nn
    -- Identify `basisQF X v 0 = qForm 1 v` and `evalPolyNP (polyMul polyLCM polyD4) n`
    have hF0 : basisQF X v ⟨0, by omega⟩ = qForm 1 v := by
      change qF ([] : List (Fin 0)) X v = qForm 1 v
      unfold qF freeSum
      rw [Fintype.sum_unique]; simp
    have hdwA : qForm (distinctWordSum 4 A) v = (n : ℝ) ^ 4 * qForm (distinctWordSum 4 X) v := by
      rw [distinctWordSum_smul_inv (by omega) A, qForm_smul_real]
    have hdesc4 : (Nat.descFactorial n 4 : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
      have h4 : Nat.descFactorial n 4 = n * (n - 1) * (n - 2) * (n - 3) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      rw [h4]
      have hn1 : 1 ≤ n := by omega
      have hn2 : 2 ≤ n := by omega
      have hn3 : 3 ≤ n := by omega
      push_cast [Nat.cast_sub hn1, Nat.cast_sub hn2, Nat.cast_sub hn3]; ring
    have hD4_eq : evalPolyNP (polyMul polyLCM polyD4) (n : ℝ) =
        evalPolyNP polyC4 (n : ℝ) * (Nat.descFactorial n 4 : ℝ) := by
      rw [hdesc4]
      unfold polyC4 polyD4 pSq pN pN2 pNm1 pNm2 pNm3
      simp only [evalPolyNP_mul, evalPolyNP_scale, evalPolyNP, npVal]
      norm_num; ring
    have hpN4_eq : evalPolyNP pN4 (n : ℝ) = (n : ℝ) ^ 4 := by
      simp only [pN4, evalPolyNP, npVal]; norm_num; ring
    have hC4_pos : 0 < evalPolyNP polyC4 (n : ℝ) := by
      have hC4_form : evalPolyNP polyC4 (n : ℝ) =
          2880000 * (n : ℝ) ^ 5 * ((n : ℝ) - 1) ^ 3 * ((n : ℝ) - 2) ^ 3 * ((n : ℝ) - 3) ^ 2 := by
        unfold polyC4 polyLCM pSq pN pN4 pNm1 pNm2 pNm3
        simp only [evalPolyNP_mul, evalPolyNP_scale, evalPolyNP, npVal]
        norm_num; ring
      rw [hC4_form]
      have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have h3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
      positivity
    rw [hF0, hD4_eq, evalPolyNP_scale, evalPolyNP_mul, npVal_neg, hpN4_eq] at hlhs_nn
    have hfact :
        evalPolyNP polyC4 (n : ℝ) * (Nat.descFactorial n 4 : ℝ) * qForm 1 v +
        -(npVal sign) * (evalPolyNP polyC4 (n : ℝ) * (n : ℝ) ^ 4) * qForm (distinctWordSum 4 X) v =
        evalPolyNP polyC4 (n : ℝ) *
          ((Nat.descFactorial n 4 : ℝ) * qForm 1 v - npVal sign * qForm (distinctWordSum 4 A) v) := by
      rw [hdwA]; ring
    rw [hfact] at hlhs_nn
    exact nonneg_of_mul_nonneg_right hlhs_nn hC4_pos
/-- Master Theorem for `m = 5` (`n ≥ 5`): ONE `rfl` (`checkCertIdentityDeg5`) + 12 block PSD proofs! -/
theorem cert_deg5_bound {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 5 ≤ n)
    (A : Fin n → Matrix (Fin d) (Fin d) 𝕜)
    (hA : ∀ i, (A i).PosSemidef)
    (hsum : ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i).PosSemidef)
    (sign : NP) (cb : CertBlocks)
    (hid : checkCertIdentityDeg5 sign cb = true)
    (h0  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 4 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 4, ∑ s : Fin 4, evalPolyNP (cb.G0_b0 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h1  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 4 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 4, ∑ s : Fin 4, evalPolyNP (cb.G0_b1 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h2  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.G0_b2 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h3  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.G0_b3 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h4  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 8 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 8, ∑ s : Fin 8, evalPolyNP (cb.GA_b0 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h5  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 6 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 6, ∑ s : Fin 6, evalPolyNP (cb.GA_b1 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h6  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.GA_b2 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h7  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.GA_b3 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h8  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 4 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 4, ∑ s : Fin 4, evalPolyNP (cb.GB_b0 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h9  : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 4 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 4, ∑ s : Fin 4, evalPolyNP (cb.GB_b1 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h10 : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.GB_b2 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (h11 : ∀ {H : Matrix (Fin d) (Fin d) 𝕜}, H.PosSemidef →
      ∀ (Q : Fin 1 → Matrix (Fin d) (Fin d) 𝕜) (v : Fin d → 𝕜),
      0 ≤ ∑ r : Fin 1, ∑ s : Fin 1, evalPolyNP (cb.GB_b3 r s) (n : ℝ) * qForm ((Q r)ᴴ * H * Q s) v)
    (v : Fin d → 𝕜) :
    0 ≤ (Nat.descFactorial n 5 : ℝ) * qForm 1 v - npVal sign * qForm (distinctWordSum 5 A) v := by
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hnr)
  let X : Fin n → Matrix (Fin d) (Fin d) 𝕜 := fun i => (((n : ℝ)⁻¹ : ℝ) : 𝕜) • A i
  have hX : ∀ i, (X i).PosSemidef := fun i => posSemidef_smul_nonneg (hA i) hinv_nn
  have hB : ((1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, X i).PosSemidef := by
    have hBeq : (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, X i =
        (((n : ℝ)⁻¹ : ℝ) : 𝕜) • ((n : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) - ∑ i, A i) := by
      rw [smul_sub, smul_smul, Finset.smul_sum]
      have h1 : (((n : ℝ)⁻¹ : ℝ) : 𝕜) * (n : 𝕜) = 1 := by
        have hcast : ((n : ℝ) : 𝕜) = (n : 𝕜) := by simp
        rw [← hcast, ← RCLike.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hnr)]; simp
      rw [h1, one_smul]
    rw [hBeq]
    exact posSemidef_smul_nonneg hsum hinv_nn
  unfold checkCertIdentityDeg5 at hid
  simp only [Bool.and_eq_true] at hid
  obtain ⟨hsym, hid_eq⟩ := hid
  obtain ⟨hlhs_len, hlhs_nn⟩ :=
    sumCertBlocks51_nonneg hX hB cb hsym h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 v
  have hdw_ok : vec51EqOpt (distinctWordVec51 5) constDW5 = true := constDW5_ok
  unfold vec51EqOpt at hdw_ok
  cases hdw : distinctWordVec51 5 with
  | none => rw [hdw] at hdw_ok; cases hdw_ok
  | some dw =>
    rw [hdw] at hdw_ok
    obtain ⟨hdw_len, hdw_eval⟩ := distinctWordVec51_sound (fun i => (hX i).1) v hdw
    have hcdw_len : constDW5.length = 51 := rfl
    have hcdw_eval : evalVec51 constDW5 (n : ℝ) (basisQF X v) = qForm (distinctWordSum 5 X) v := by
      rw [← evalVec51_eq_of_vec51Eq hdw_len hcdw_len hdw_ok, hdw_eval]
    have hbase_len : (vec51ScalePoly (polyScale (npNeg sign) (polyMul polyC5 (polyMul pN pN4))) constDW5).length = 51 := by
      rw [vec51ScalePoly_length, hcdw_len]
    have hrhs_len : (targetVec51Deg5 sign).length = 51 := by
      unfold targetVec51Deg5; rw [listAddPolyAt_length, hbase_len]
    have heq := evalVec51_eq_of_vec51Eq hlhs_len hrhs_len hid_eq (n : ℝ) (basisQF X v)
    rw [heq] at hlhs_nn
    unfold targetVec51Deg5 at hlhs_nn
    rw [evalVec51_addAt ⟨0, by omega⟩ _ _ hbase_len,
      evalVec51_scalePoly hcdw_len, hcdw_eval] at hlhs_nn
    have hF0 : basisQF X v ⟨0, by omega⟩ = qForm 1 v := by
      change qF ([] : List (Fin 0)) X v = qForm 1 v
      unfold qF freeSum
      rw [Fintype.sum_unique]; simp
    have hdwA : qForm (distinctWordSum 5 A) v = (n : ℝ) ^ 5 * qForm (distinctWordSum 5 X) v := by
      rw [distinctWordSum_smul_inv (by omega) A, qForm_smul_real]
    have hdesc5 : (Nat.descFactorial n 5 : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) := by
      have h5' : Nat.descFactorial n 5 = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      rw [h5']
      have hn1 : 1 ≤ n := by omega
      have hn2 : 2 ≤ n := by omega
      have hn3 : 3 ≤ n := by omega
      have hn4 : 4 ≤ n := by omega
      push_cast [Nat.cast_sub hn1, Nat.cast_sub hn2, Nat.cast_sub hn3, Nat.cast_sub hn4]; ring
    have hD5_eq : evalPolyNP (polyMul polyLCM polyD5) (n : ℝ) =
        evalPolyNP polyC5 (n : ℝ) * (Nat.descFactorial n 5 : ℝ) := by
      rw [hdesc5]
      unfold polyC5 polyD5 pSq pN pN2 pNm1 pNm2 pNm3 pNm4
      simp only [evalPolyNP_mul, evalPolyNP_scale, evalPolyNP, npVal]
      norm_num; ring
    have hpN5_eq : evalPolyNP (polyMul pN pN4) (n : ℝ) = (n : ℝ) ^ 5 := by
      rw [evalPolyNP_mul]; simp only [pN, pN4, evalPolyNP, npVal]; norm_num; ring
    have hC5_pos : 0 < evalPolyNP polyC5 (n : ℝ) := by
      have hC5_form : evalPolyNP polyC5 (n : ℝ) =
          5760000 * (n : ℝ) ^ 5 * ((n : ℝ) - 1) ^ 3 * ((n : ℝ) - 2) ^ 3 * ((n : ℝ) - 3) ^ 2 := by
        unfold polyC5 polyLCM pSq pN pN4 pNm1 pNm2 pNm3
        simp only [evalPolyNP_mul, evalPolyNP_scale, evalPolyNP, npVal]
        norm_num; ring
      rw [hC5_form]
      have hn5r : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have h3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
      positivity
    rw [hF0, hD5_eq, evalPolyNP_scale, evalPolyNP_mul, npVal_neg, hpN5_eq] at hlhs_nn
    have hfact :
        evalPolyNP polyC5 (n : ℝ) * (Nat.descFactorial n 5 : ℝ) * qForm 1 v +
        -(npVal sign) * (evalPolyNP polyC5 (n : ℝ) * (n : ℝ) ^ 5) * qForm (distinctWordSum 5 X) v =
        evalPolyNP polyC5 (n : ℝ) *
          ((Nat.descFactorial n 5 : ℝ) * qForm 1 v - npVal sign * qForm (distinctWordSum 5 A) v) := by
      rw [hdwA]; ring
    rw [hfact] at hlhs_nn
    exact nonneg_of_mul_nonneg_right hlhs_nn hC5_pos

end RechtReAMGM
