module

public import DxzUnitaryDecomp63.Defs

@[expose] public section

namespace DxzUnitaryDecomp63

theorem blockIdx_bijective : Function.Bijective (Function.uncurry blockIdx) := by
  constructor
  · intro ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ h
    have hval : 2 * a₁.1 + r₁.1 = 2 * a₂.1 + r₂.1 := by
      simpa [Function.uncurry, blockIdx] using congrArg Fin.val h
    have ha : a₁ = a₂ := Fin.ext (by omega)
    have hr : r₁ = r₂ := Fin.ext (by omega)
    exact Prod.ext ha hr
  · intro i
    refine ⟨(⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩), ?_⟩
    apply Fin.ext
    simp only [Function.uncurry, blockIdx]
    omega

noncomputable def blockIdxEquiv : Fin 3 × Fin 2 ≃ Fin 6 :=
  Equiv.ofBijective (Function.uncurry blockIdx) blockIdx_bijective

theorem blockIdx_eq_iff (a b : Fin 3) (r s : Fin 2) :
    blockIdx a r = blockIdx b s ↔ a = b ∧ r = s := by
  constructor
  · intro h
    have hprod : (a, r) = (b, s) := blockIdx_bijective.1 h
    exact Prod.mk.inj hprod
  · rintro ⟨rfl, rfl⟩
    rfl

theorem isBlockDiag2_unitary_blocks
    {D : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : D ∈ Matrix.unitaryGroup (Fin 6) ℂ)
    (hD : IsBlockDiag2 D) (a : Fin 3) :
    (Matrix.of fun r s : Fin 2 => D (blockIdx a r) (blockIdx a s)) ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext r t
  have hEntry := congrFun (congrFun hU (blockIdx a r)) (blockIdx a t)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, blockIdx_eq_iff,
    true_and] at hEntry
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
  rw [← hEntry]
  symm
  rw [← Equiv.sum_comp blockIdxEquiv]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rfl
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro s _
    have hzero : D (blockIdx a r) (blockIdx b s) = 0 := hD a b r s (Ne.symm hb)
    simp [blockIdxEquiv, Function.uncurry, hzero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

def permMat (σ : Equiv.Perm (Fin 6)) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j => if σ i = j then 1 else 0

theorem permMat_mem_unitaryGroup (σ : Equiv.Perm (Fin 6)) :
    permMat σ ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i k
  simp only [Matrix.mul_apply, Matrix.star_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp [σ.injective.eq_iff, eq_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_univ (σ i)) h

theorem isBlockDiag2_one : IsBlockDiag2 (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  intro a b r s hab
  simp [blockIdx_eq_iff, hab]

theorem isBlockBistochastic2_one :
    IsBlockBistochastic2 (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  constructor
  · intro a r s
    rw [Finset.sum_eq_single a]
    · simp [Matrix.one_apply, blockIdx_eq_iff]
    · intro b _ hb
      simp [blockIdx_eq_iff, Ne.symm hb]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · intro b r s
    rw [Finset.sum_eq_single b]
    · simp [Matrix.one_apply, blockIdx_eq_iff]
    · intro a _ ha
      simp [blockIdx_eq_iff, ha]
    · intro hb
      exact absurd (Finset.mem_univ b) hb

/-- Known positive case 1: `U = 1` admits the DXZ decomposition `1 = 1 * 1 * 1`. -/
theorem sanity_one :
    ∃ D X Z : Matrix (Fin 6) (Fin 6) ℂ,
      D ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      X ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      Z ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      IsBlockDiag2 D ∧
      IsBlockDiag2 Z ∧
      IsBlockBistochastic2 X ∧
      (1 : Matrix (Fin 6) (Fin 6) ℂ) = D * X * Z :=
  ⟨1, 1, 1, one_mem _, one_mem _, one_mem _, isBlockDiag2_one, isBlockDiag2_one,
    isBlockBistochastic2_one, by simp⟩

def blockShiftEquiv : Equiv.Perm (Fin 6) where
  toFun i := ⟨(i.1 + 2) % 6, by omega⟩
  invFun i := ⟨(i.1 + 4) % 6, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

def blockShift : Matrix (Fin 6) (Fin 6) ℂ :=
  permMat blockShiftEquiv

theorem blockShiftEquiv_blockIdx (a : Fin 3) (r : Fin 2) :
    blockShiftEquiv (blockIdx a r) = blockIdx (a + 1) r := by
  apply Fin.ext
  simp only [blockShiftEquiv, Equiv.coe_fn_mk, blockIdx, Fin.val_add]
  have h1 : (1 : Fin 3).1 = 1 := rfl
  rw [h1]
  omega

theorem blockShift_mem_unitaryGroup : blockShift ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
  permMat_mem_unitaryGroup blockShiftEquiv

theorem blockShift_isBlockBistochastic2 : IsBlockBistochastic2 blockShift := by
  constructor
  · intro a r s
    rw [Finset.sum_eq_single (a + 1)]
    · simp [blockShift, permMat, blockShiftEquiv_blockIdx, blockIdx_eq_iff, Matrix.one_apply]
    · intro b _ hb
      simp [blockShift, permMat, blockShiftEquiv_blockIdx, blockIdx_eq_iff, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ (a + 1)) h
  · intro b r s
    rw [Finset.sum_eq_single (b - 1)]
    · simp [blockShift, permMat, blockShiftEquiv_blockIdx, blockIdx_eq_iff, Matrix.one_apply]
    · intro a _ ha
      have hne : a + 1 ≠ b := by
        intro h
        apply ha
        exact eq_sub_of_add_eq h
      simp [blockShift, permMat, blockShiftEquiv_blockIdx, blockIdx_eq_iff, hne]
    · intro h
      exact absurd (Finset.mem_univ (b - 1)) h

theorem blockShift_not_isBlockDiag2 : ¬ IsBlockDiag2 blockShift := by
  intro h
  have hzero := h 0 1 0 0 (by decide)
  have hone : blockShift (blockIdx 0 0) (blockIdx 1 0) = 1 := by
    simp [blockShift, permMat, blockShiftEquiv_blockIdx]
  rw [hone] at hzero
  exact one_ne_zero hzero

/-- Known positive case 2a: the non-block-diagonal block-cyclic shift `0 → 1 → 2 → 0`
admits the DXZ decomposition `blockShift = 1 * blockShift * 1`. -/
theorem sanity_blockShift :
    ∃ D X Z : Matrix (Fin 6) (Fin 6) ℂ,
      D ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      X ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      Z ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      IsBlockDiag2 D ∧
      IsBlockDiag2 Z ∧
      IsBlockBistochastic2 X ∧
      blockShift = D * X * Z :=
  ⟨1, blockShift, 1, one_mem _, blockShift_mem_unitaryGroup, one_mem _,
    isBlockDiag2_one, isBlockDiag2_one, blockShift_isBlockBistochastic2, by simp⟩

theorem neg_one_mem_unitaryGroup :
    (-1 : Matrix (Fin 6) (Fin 6) ℂ) ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simp

theorem neg_one_isBlockDiag2 : IsBlockDiag2 (-1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  intro a b r s hab
  simp [blockIdx_eq_iff, hab]

theorem neg_one_not_isBlockBistochastic2 :
    ¬ IsBlockBistochastic2 (-1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  intro h
  have hrow := h.1 0 0 0
  rw [Finset.sum_eq_single (0 : Fin 3)] at hrow
  · simp at hrow
    have hre : (-1 : ℝ) = 1 := by
      have := congrArg Complex.re hrow
      simpa using this
    linarith
  · intro b _ hb
    simp [blockIdx_eq_iff, Ne.symm hb]
  · intro h0
    exact absurd (Finset.mem_univ (0 : Fin 3)) h0

/-- Known positive case 2b: the non-bistochastic unitary `-1` admits `-1 = (-1) * 1 * 1`. -/
theorem sanity_neg_one :
    ∃ D X Z : Matrix (Fin 6) (Fin 6) ℂ,
      D ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      X ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      Z ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      IsBlockDiag2 D ∧
      IsBlockDiag2 Z ∧
      IsBlockBistochastic2 X ∧
      (-1 : Matrix (Fin 6) (Fin 6) ℂ) = D * X * Z :=
  ⟨-1, 1, 1, neg_one_mem_unitaryGroup, one_mem _, one_mem _,
    neg_one_isBlockDiag2, isBlockDiag2_one, isBlockBistochastic2_one, by simp⟩

/-- Explicit transposition matrix swapping coordinates `0` and `2` (blocks `0` and `1`). -/
def swap02 : Matrix (Fin 6) (Fin 6) ℂ :=
  permMat (Equiv.swap (0 : Fin 6) 2)

theorem swap02_mem_unitaryGroup : swap02 ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
  permMat_mem_unitaryGroup (Equiv.swap (0 : Fin 6) 2)

theorem swap02_not_isBlockDiag2 : ¬ IsBlockDiag2 swap02 := by
  intro h
  have hzero := h 0 1 0 0 (by decide)
  have hone : swap02 (blockIdx 0 0) (blockIdx 1 0) = 1 := by
    have h0 : blockIdx 0 0 = (0 : Fin 6) := rfl
    have h2 : blockIdx 1 0 = (2 : Fin 6) := rfl
    simp [swap02, permMat, h0, h2]
  rw [hone] at hzero
  exact one_ne_zero hzero

/-- Non-triviality guard: neither `IsBlockBistochastic2` nor `IsBlockDiag2` holds for
all unitary `6 × 6` matrices. -/
theorem target_not_trivial :
    ((-1 : Matrix (Fin 6) (Fin 6) ℂ) ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      ¬ IsBlockBistochastic2 (-1)) ∧
    (∃ U : Matrix (Fin 6) (Fin 6) ℂ,
      U ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧ ¬ IsBlockDiag2 U) :=
  ⟨⟨neg_one_mem_unitaryGroup, neg_one_not_isBlockBistochastic2⟩,
    ⟨swap02, swap02_mem_unitaryGroup, swap02_not_isBlockDiag2⟩⟩

theorem one_leading_block (r s : Fin 2) :
    (1 : Matrix (Fin 6) (Fin 6) ℂ) (blockIdx 0 r) (blockIdx 0 s) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) r s := by
  simp [Matrix.one_apply, blockIdx_eq_iff]

/-- Known positive case 1: `U = 1` admits the normalized DXZ decomposition `1 = 1 * 1 * 1`. -/
theorem sanity_normalized_one :
    ∃ D X Z : Matrix (Fin 6) (Fin 6) ℂ,
      D ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      X ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      Z ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      IsBlockDiag2 D ∧
      IsBlockDiag2 Z ∧
      IsBlockBistochastic2 X ∧
      (∀ r s : Fin 2,
        Z (blockIdx 0 r) (blockIdx 0 s) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r s) ∧
      (1 : Matrix (Fin 6) (Fin 6) ℂ) = D * X * Z :=
  ⟨1, 1, 1, one_mem _, one_mem _, one_mem _, isBlockDiag2_one, isBlockDiag2_one,
    isBlockBistochastic2_one, one_leading_block, by simp⟩

/-- Known positive case 2a: the non-block-diagonal block-cyclic shift `0 → 1 → 2 → 0`
admits the normalized DXZ decomposition `blockShift = 1 * blockShift * 1`. -/
theorem sanity_normalized_blockShift :
    ∃ D X Z : Matrix (Fin 6) (Fin 6) ℂ,
      D ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      X ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      Z ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      IsBlockDiag2 D ∧
      IsBlockDiag2 Z ∧
      IsBlockBistochastic2 X ∧
      (∀ r s : Fin 2,
        Z (blockIdx 0 r) (blockIdx 0 s) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r s) ∧
      blockShift = D * X * Z :=
  ⟨1, blockShift, 1, one_mem _, blockShift_mem_unitaryGroup, one_mem _,
    isBlockDiag2_one, isBlockDiag2_one, blockShift_isBlockBistochastic2, one_leading_block, by simp⟩

/-- Known positive case 2b: the non-bistochastic unitary `-1` admits `-1 = (-1) * 1 * 1`. -/
theorem sanity_normalized_neg_one :
    ∃ D X Z : Matrix (Fin 6) (Fin 6) ℂ,
      D ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      X ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      Z ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      IsBlockDiag2 D ∧
      IsBlockDiag2 Z ∧
      IsBlockBistochastic2 X ∧
      (∀ r s : Fin 2,
        Z (blockIdx 0 r) (blockIdx 0 s) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r s) ∧
      (-1 : Matrix (Fin 6) (Fin 6) ℂ) = D * X * Z :=
  ⟨-1, 1, 1, neg_one_mem_unitaryGroup, one_mem _, one_mem _,
    neg_one_isBlockDiag2, isBlockDiag2_one, isBlockBistochastic2_one, one_leading_block, by simp⟩

/-- Dropping the input unitarity hypothesis fails already for the zero matrix. -/
theorem normalized_target_not_trivial :
    ¬ ∃ D X Z : Matrix (Fin 6) (Fin 6) ℂ,
      D ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      X ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      Z ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      IsBlockDiag2 D ∧
      IsBlockDiag2 Z ∧
      IsBlockBistochastic2 X ∧
      (∀ r s : Fin 2,
        Z (blockIdx 0 r) (blockIdx 0 s) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r s) ∧
      (0 : Matrix (Fin 6) (Fin 6) ℂ) = D * X * Z := by
  rintro ⟨D, X, Z, hD, hX, hZ, _, _, _, _, h⟩
  have hU : D * X * Z ∈ Matrix.unitaryGroup (Fin 6) ℂ := mul_mem (mul_mem hD hX) hZ
  rw [← h, Matrix.mem_unitaryGroup_iff] at hU
  have h00 := congrFun (congrFun hU 0) 0
  simp at h00

end DxzUnitaryDecomp63
