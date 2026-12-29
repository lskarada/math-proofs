module

public import DxzUnitaryDecomp63.Defs
import DxzUnitaryDecomp63.Sanity
import DxzUnitaryDecomp63.Kramers
import DxzUnitaryDecomp63.Proof

@[expose] public section

namespace DxzUnitaryDecomp63

private abbrev Mat6 := Matrix (Fin 6) (Fin 6) ℂ
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

private def piece (M : Mat6) (a b : Fin 3) : Mat2 :=
  Matrix.of fun r s => M (blockIdx a r) (blockIdx b s)

private theorem piece_star (M : Mat6) (a b : Fin 3) :
    piece (star M) a b = star (piece M b a) := rfl

private theorem piece_zero {M : Mat6} (h : IsBlockDiag2 M) {a b : Fin 3} (hab : a ≠ b) :
    piece M a b = 0 :=
  Matrix.ext fun r s => h a b r s hab

private theorem piece_mul (M N : Mat6) (a b : Fin 3) :
    piece (M * N) a b = ∑ c : Fin 3, piece M a c * piece N c b := by
  ext r s
  simp only [piece, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply]
  exact DxzUnitaryDecomp63.sum_fin6_blockIdx
    (fun i => M (blockIdx a r) i * N i (blockIdx b s))

private theorem piece_mul_left {M : Mat6} (h : IsBlockDiag2 M) (N : Mat6) (a b : Fin 3) :
    piece (M * N) a b = piece M a a * piece N a b := by
  rw [piece_mul, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  intro c _ hc
  rw [piece_zero h hc.symm, zero_mul]

private theorem piece_mul_right (M : Mat6) {N : Mat6} (h : IsBlockDiag2 N) (a b : Fin 3) :
    piece (M * N) a b = piece M a b * piece N b b := by
  rw [piece_mul, Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  intro c _ hc
  rw [piece_zero h hc, mul_zero]

private theorem diag_mul {M N : Mat6} (hM : IsBlockDiag2 M) (hN : IsBlockDiag2 N) :
    IsBlockDiag2 (M * N) := by
  intro a b r s hab
  change piece (M * N) a b r s = 0
  rw [piece_mul_left hM, piece_zero hN hab, mul_zero]
  rfl

private theorem block_sums (X : Mat6) :
    IsBlockBistochastic2 X ↔
      (∀ a, ∑ b, piece X a b = 1) ∧ (∀ b, ∑ a, piece X a b = 1) := by
  have entries (M : Mat2) : M = 1 ↔ ∀ r s, M r s = (1 : Mat2) r s :=
    ⟨fun h r s => congrFun (congrFun h r) s, fun h => Matrix.ext h⟩
  simp only [IsBlockBistochastic2, entries, Matrix.sum_apply, piece, Matrix.of_apply]

/-- Conjugating all nine blocks by the same unitary preserves both families of sums. -/
private theorem uniform_conjugation {B X : Mat6} {W : Mat2}
    (hB : IsBlockDiag2 B) (hBs : IsBlockDiag2 (star B))
    (hBW : ∀ a, piece B a a = W) (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hX : IsBlockBistochastic2 X) : IsBlockBistochastic2 (star B * X * B) := by
  have hp (a b : Fin 3) :
      piece (star B * X * B) a b = star W * piece X a b * W := by
    rw [piece_mul_right _ hB, piece_mul_left hBs, piece_star, hBW, hBW]
  obtain ⟨hrow, hcol⟩ := (block_sums X).mp hX
  rw [block_sums]
  constructor
  · intro a
    simp_rw [hp, ← Finset.sum_mul, ← Finset.mul_sum, hrow, mul_one]
    exact Matrix.mem_unitaryGroup_iff'.mp hW
  · intro b
    simp_rw [hp, ← Finset.sum_mul, ← Finset.mul_sum, hcol, mul_one]
    exact Matrix.mem_unitaryGroup_iff'.mp hW

theorem dxz_unitary_decomp_6_3_normalized_impl
    (U : Matrix (Fin 6) (Fin 6) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) :
    ∃ D X Z : Matrix (Fin 6) (Fin 6) ℂ,
      D ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      X ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      Z ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      IsBlockDiag2 D ∧
      IsBlockDiag2 Z ∧
      IsBlockBistochastic2 X ∧
      (∀ r s : Fin 2,
        Z (blockIdx 0 r) (blockIdx 0 s) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r s) ∧
      U = D * X * Z := by
  obtain ⟨D, X, Z, hD, hX, hZ, hDd, hZd, hXb, hDXZ⟩ :=
    DxzUnitaryDecomp63.dxz_unitary_decomp_6_3_impl U hU
  let W := piece Z 0 0
  have hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    have hp := piece_mul_left hZd (star Z) 0 0
    rw [Matrix.mem_unitaryGroup_iff.mp hZ, piece_star] at hp
    rw [Matrix.mem_unitaryGroup_iff, show W = piece Z 0 0 from rfl, ← hp]
    exact Matrix.ext one_leading_block
  let B := DxzUnitaryDecomp63.blockDiagMat (fun _ => W)
  have hB : B ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
    DxzUnitaryDecomp63.blockDiagMat_mem_unitaryGroup (fun _ => hW)
  have hBd : IsBlockDiag2 B := DxzUnitaryDecomp63.isBlockDiag2_blockDiagMat (fun _ => W)
  have hBsd : IsBlockDiag2 (star B) := by
    intro a b r s hab
    rw [Matrix.star_apply, hBd b a s r hab.symm, star_zero]
  have hBW (a : Fin 3) : piece B a a = W := by
    ext r s
    exact (DxzUnitaryDecomp63.blockDiagMat_apply (fun _ => W) a a r s).trans (ite_eq_left rfl)
  refine ⟨D * B, star B * X * B, star B * Z, mul_mem hD hB,
    mul_mem (mul_mem (Unitary.star_mem hB) hX) hB, mul_mem (Unitary.star_mem hB) hZ,
    diag_mul hDd hBd, diag_mul hBsd hZd, uniform_conjugation hBd hBsd hBW hW hXb, ?_, ?_⟩
  · have hlead : piece (star B * Z) 0 0 = 1 := by
      rw [piece_mul_left hBsd, piece_star, hBW]
      exact Matrix.mem_unitaryGroup_iff'.mp hW
    exact fun r s => congrFun (congrFun hlead r) s
  · have cancel (Y : Mat6) : B * (star B * Y) = Y := by
      rw [← mul_assoc, Matrix.mem_unitaryGroup_iff.mp hB, one_mul]
    simp only [hDXZ, mul_assoc, cancel]

end DxzUnitaryDecomp63
