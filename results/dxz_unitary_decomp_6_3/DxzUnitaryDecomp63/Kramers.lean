module

public import DxzUnitaryDecomp63.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace DxzUnitaryDecomp63

open Matrix

/-- The DXZ decomposition property for a `6 × 6` complex unitary matrix. -/
def DXZDecomp (U : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  ∃ D X Z : Matrix (Fin 6) (Fin 6) ℂ,
    D ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
    X ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
    Z ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
    IsBlockDiag2 D ∧
    IsBlockDiag2 Z ∧
    IsBlockBistochastic2 X ∧
    U = D * X * Z

/-! ### Block indexing helpers -/

theorem blockIdx_bijective' : Function.Bijective (Function.uncurry blockIdx) := by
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

noncomputable def blockIdxEquiv' : Fin 3 × Fin 2 ≃ Fin 6 :=
  Equiv.ofBijective (Function.uncurry blockIdx) blockIdx_bijective'

theorem blockIdx_eq_iff' (a b : Fin 3) (r s : Fin 2) :
    blockIdx a r = blockIdx b s ↔ a = b ∧ r = s := by
  constructor
  · intro h
    exact Prod.mk.inj (blockIdx_bijective'.1 h)
  · rintro ⟨rfl, rfl⟩
    rfl

theorem sum_fin6_blockIdx {α : Type*} [AddCommMonoid α] (f : Fin 6 → α) :
    ∑ i : Fin 6, f i = ∑ a : Fin 3, ∑ r : Fin 2, f (blockIdx a r) := by
  rw [← Equiv.sum_comp blockIdxEquiv', Fintype.sum_prod_type]
  rfl

/-- Assemble three `2 × 2` blocks into a `2 × 2` block-diagonal `6 × 6` matrix. -/
def blockDiagMat (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    if i.1 / 2 = j.1 / 2 then
      B ⟨i.1 / 2, by omega⟩ ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
    else 0

@[simp]
theorem blockDiagMat_apply (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (a b : Fin 3) (r s : Fin 2) :
    blockDiagMat B (blockIdx a r) (blockIdx b s) = if a = b then B a r s else 0 := by
  have h1 : (blockIdx a r).1 / 2 = a.1 := by simp [blockIdx]; omega
  have h2 : (blockIdx b s).1 / 2 = b.1 := by simp [blockIdx]; omega
  have h3 : (blockIdx a r).1 % 2 = r.1 := by simp [blockIdx]; omega
  have h4 : (blockIdx b s).1 % 2 = s.1 := by simp [blockIdx]; omega
  simp only [blockDiagMat, Matrix.of_apply, h1, h2]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Fin.eta]
    congr 1
    · exact Fin.ext h3
    · exact Fin.ext h4
  · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    simp [hab, hne]

theorem isBlockDiag2_blockDiagMat (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    IsBlockDiag2 (blockDiagMat B) := by
  intro a b r s hab
  simp [hab]

@[simp]
theorem blockDiagMat_one :
    blockDiagMat (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext i j
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
  change blockDiagMat (fun _ => 1) (blockIdx a r) (blockIdx b s) =
    (1 : Matrix (Fin 6) (Fin 6) ℂ) (blockIdx a r) (blockIdx b s)
  simp only [blockDiagMat_apply, Matrix.one_apply, blockIdx_eq_iff']
  by_cases hab : a = b <;> simp [hab]

@[simp]
theorem star_blockDiagMat (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    star (blockDiagMat B) = blockDiagMat (fun a => star (B a)) := by
  ext i j
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
  change star (blockDiagMat B (blockIdx b s) (blockIdx a r)) =
    blockDiagMat (fun c => star (B c)) (blockIdx a r) (blockIdx b s)
  simp only [blockDiagMat_apply]
  by_cases hab : a = b
  · subst hab; simp [Matrix.star_apply]
  · simp [hab, Ne.symm hab]

@[simp]
theorem map_star_blockDiagMat (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    (blockDiagMat B).map star = blockDiagMat (fun a => (B a).map star) := by
  ext i j
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
  change star (blockDiagMat B (blockIdx a r) (blockIdx b s)) =
    blockDiagMat (fun c => (B c).map star) (blockIdx a r) (blockIdx b s)
  simp only [blockDiagMat_apply]
  by_cases hab : a = b <;> simp [hab]

@[simp]
theorem blockDiagMat_mul (A B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagMat A * blockDiagMat B = blockDiagMat (fun a => A a * B a) := by
  ext i j
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
  change (blockDiagMat A * blockDiagMat B) (blockIdx a r) (blockIdx b s) =
    blockDiagMat (fun c => A c * B c) (blockIdx a r) (blockIdx b s)
  rw [Matrix.mul_apply, sum_fin6_blockIdx]
  rw [Finset.sum_eq_single a]
  · simp only [blockDiagMat_apply, ↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp [Matrix.mul_apply]
    · simp [hab]
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro t _
    simp [Ne.symm hc]
  · intro ha; exact absurd (Finset.mem_univ a) ha

theorem blockDiagMat_mem_unitaryGroup {B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hB : ∀ a, B a ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    blockDiagMat B ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_blockDiagMat, blockDiagMat_mul]
  have h1 : (fun a => B a * star (B a)) = fun _ => 1 := funext fun a =>
    Matrix.mem_unitaryGroup_iff.mp (hB a)
  rw [h1, blockDiagMat_one]

theorem det_blockDiagMat (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    (blockDiagMat B).det = ∏ a : Fin 3, (B a).det := by
  let e : Fin 2 × Fin 3 ≃ Fin 6 := (Equiv.prodComm (Fin 2) (Fin 3)).trans blockIdxEquiv'
  have hEq : blockDiagMat B = Matrix.reindex e e (Matrix.blockDiagonal B) := by
    ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    change blockDiagMat B (blockIdx a r) (blockIdx b s) =
      Matrix.reindex e e (Matrix.blockDiagonal B) (blockIdx a r) (blockIdx b s)
    have he1 : e.symm (blockIdx a r) = (r, a) := by
      apply e.injective
      simp [e, blockIdxEquiv', Function.uncurry]
    have he2 : e.symm (blockIdx b s) = (s, b) := by
      apply e.injective
      simp [e, blockIdxEquiv', Function.uncurry]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, he1, he2,
      Matrix.blockDiagonal_apply, blockDiagMat_apply]
  rw [hEq, Matrix.det_reindex_self, Matrix.det_blockDiagonal]

theorem trace_blockDiagMat (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (blockDiagMat B) = ∑ a : Fin 3, Matrix.trace (B a) := by
  simp only [Matrix.trace, Matrix.diag, sum_fin6_blockIdx, blockDiagMat_apply, ↓reduceIte]

/-- Vertically stack three `2 × 2` blocks into a `6 × 2` matrix. -/
def blockStack (W : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 6) (Fin 2) ℂ :=
  Matrix.of fun i s => W ⟨i.1 / 2, by omega⟩ ⟨i.1 % 2, by omega⟩ s

@[simp]
theorem blockStack_apply (W : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin 3) (r s : Fin 2) :
    blockStack W (blockIdx a r) s = W a r s := by
  have h1 : (blockIdx a r).1 / 2 = a.1 := by simp [blockIdx]; omega
  have h2 : (blockIdx a r).1 % 2 = r.1 := by simp [blockIdx]; omega
  simp only [blockStack, Matrix.of_apply]
  congr 1
  · exact Fin.ext h1
  · exact Fin.ext h2

theorem blockDiagMat_mul_blockStack (A W : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagMat A * blockStack W = blockStack (fun a => A a * W a) := by
  ext i s
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  change (blockDiagMat A * blockStack W) (blockIdx a r) s =
    blockStack (fun c => A c * W c) (blockIdx a r) s
  rw [Matrix.mul_apply, sum_fin6_blockIdx, Finset.sum_eq_single a]
  · simp [Matrix.mul_apply]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro t _
    simp [Ne.symm hb]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-! ### Lemma 1: Vector-block reformulation -/

theorem dxz_of_blockStack {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ)
    (W D : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ b, W b ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hD : ∀ a, D a ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hEq : U * blockStack W = blockStack D) :
    DXZDecomp U := by
  let Dmat : Matrix (Fin 6) (Fin 6) ℂ := blockDiagMat D
  let Zmat : Matrix (Fin 6) (Fin 6) ℂ := blockDiagMat (fun b => star (W b))
  let Xmat : Matrix (Fin 6) (Fin 6) ℂ := star Dmat * U * star Zmat
  have hDmat : Dmat ∈ Matrix.unitaryGroup (Fin 6) ℂ := blockDiagMat_mem_unitaryGroup hD
  have hZmat : Zmat ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
    blockDiagMat_mem_unitaryGroup fun b => Unitary.star_mem (hW b)
  have hXmat : Xmat ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hDmat) hU) (Unitary.star_mem hZmat)
  have hDXZ : U = Dmat * Xmat * Zmat := by
    have hD1 : Dmat * star Dmat = 1 := Matrix.mem_unitaryGroup_iff.mp hDmat
    have hZ1 : star Zmat * Zmat = 1 := Matrix.mem_unitaryGroup_iff'.mp hZmat
    calc
      U = 1 * U * 1 := by simp
      _ = (Dmat * star Dmat) * U * (star Zmat * Zmat) := by rw [hD1, hZ1]
      _ = Dmat * (star Dmat * U * star Zmat) * Zmat := by simp [Matrix.mul_assoc]
  let J : Matrix (Fin 6) (Fin 2) ℂ := blockStack (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hXJ : Xmat * J = J := by
    have hZstarJ : star Zmat * J = blockStack W := by
      simp only [Zmat, J, star_blockDiagMat, star_star, blockDiagMat_mul_blockStack, mul_one]
    have hDstarD : star Dmat * blockStack D = J := by
      simp only [Dmat, J, star_blockDiagMat, blockDiagMat_mul_blockStack]
      congr 1
      funext a
      exact Matrix.mem_unitaryGroup_iff'.mp (hD a)
    calc
      Xmat * J = star Dmat * U * (star Zmat * J) := by simp [Xmat, Matrix.mul_assoc]
      _ = star Dmat * (U * blockStack W) := by rw [hZstarJ, Matrix.mul_assoc]
      _ = star Dmat * blockStack D := by rw [hEq]
      _ = J := hDstarD
  have hXstarJ : star Xmat * J = J := by
    calc
      star Xmat * J = star Xmat * (Xmat * J) := by rw [hXJ]
      _ = (star Xmat * Xmat) * J := by rw [← Matrix.mul_assoc]
      _ = (1 : Matrix (Fin 6) (Fin 6) ℂ) * J := by rw [Matrix.mem_unitaryGroup_iff'.mp hXmat]
      _ = J := Matrix.one_mul J
  have hBist : IsBlockBistochastic2 Xmat := by
    constructor
    · intro a r s
      have hEntry := congrFun (congrFun hXJ (blockIdx a r)) s
      rw [Matrix.mul_apply, sum_fin6_blockIdx] at hEntry
      simpa [J, Matrix.one_apply] using hEntry
    · intro b r s
      have hEntry := congrFun (congrFun hXstarJ (blockIdx b s)) r
      rw [Matrix.mul_apply, sum_fin6_blockIdx] at hEntry
      have hStar : star (∑ a : Fin 3, Xmat (blockIdx a r) (blockIdx b s)) =
          star ((1 : Matrix (Fin 2) (Fin 2) ℂ) r s) := by
        have hLHS : (∑ a : Fin 3, ∑ t : Fin 2,
            (star Xmat) (blockIdx b s) (blockIdx a t) * J (blockIdx a t) r) =
            star (∑ a : Fin 3, Xmat (blockIdx a r) (blockIdx b s)) := by
          simp only [Matrix.star_apply, J, blockStack_apply, Matrix.one_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            star_sum]
        have hRHS : J (blockIdx b s) r = star ((1 : Matrix (Fin 2) (Fin 2) ℂ) r s) := by
          simp only [J, blockStack_apply, Matrix.one_apply, eq_comm]
          split_ifs <;> simp
        rw [← hLHS, ← hRHS]
        exact hEntry
      exact star_injective hStar
  exact ⟨Dmat, Xmat, Zmat, hDmat, hXmat, hZmat,
    isBlockDiag2_blockDiagMat D, isBlockDiag2_blockDiagMat _, hBist, hDXZ⟩

/-! ### Symplectic structure, sharp involution, and phase matrices -/

def Omega2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

def Omega : Matrix (Fin 6) (Fin 6) ℂ := blockDiagMat (fun _ => Omega2)

theorem Omega2_mul_self : Omega2 * Omega2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Omega2, Matrix.mul_apply, Fin.sum_univ_two]

theorem star_Omega2 : star Omega2 = -Omega2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Omega2, Matrix.star_apply]

theorem map_star_Omega2 : Omega2.map star = Omega2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Omega2]

theorem det_Omega2 : Omega2.det = 1 := by
  simp [Omega2, Matrix.det_fin_two]

theorem Omega2_mem_unitaryGroup : Omega2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_Omega2, Matrix.mul_neg, Omega2_mul_self, neg_neg]

theorem Omega_mul_self : Omega * Omega = -1 := by
  rw [Omega, blockDiagMat_mul]
  have h : (fun _ : Fin 3 => Omega2 * Omega2) = fun _ => -(1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext fun _ => Omega2_mul_self
  rw [h]
  ext i j
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
  change blockDiagMat (fun _ => -1) (blockIdx a r) (blockIdx b s) =
    (-1 : Matrix (Fin 6) (Fin 6) ℂ) (blockIdx a r) (blockIdx b s)
  simp only [blockDiagMat_apply, Matrix.neg_apply, Matrix.one_apply, blockIdx_eq_iff']
  by_cases hab : a = b <;> simp [hab]

theorem neg_Omega_mul_Omega : (-Omega) * Omega = 1 := by
  rw [Matrix.neg_mul, Omega_mul_self, neg_neg]

theorem Omega_mul_neg_Omega : Omega * (-Omega) = 1 := by
  rw [Matrix.mul_neg, Omega_mul_self, neg_neg]

theorem star_Omega : star Omega = -Omega := by
  rw [Omega, star_blockDiagMat]
  ext i j
  obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
  obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
  change blockDiagMat (fun _ => star Omega2) (blockIdx a r) (blockIdx b s) =
    (-blockDiagMat (fun _ => Omega2)) (blockIdx a r) (blockIdx b s)
  simp only [star_Omega2, blockDiagMat_apply, Matrix.neg_apply]
  by_cases hab : a = b <;> simp [hab]

theorem map_star_Omega : Omega.map star = Omega := by
  rw [Omega, map_star_blockDiagMat]
  congr 1
  funext _
  exact map_star_Omega2

theorem Omega_mem_unitaryGroup : Omega ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
  blockDiagMat_mem_unitaryGroup fun _ => Omega2_mem_unitaryGroup

theorem det_Omega : Omega.det = 1 := by
  simp [Omega, det_blockDiagMat, det_Omega2]

theorem map_star_mul {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

theorem map_star_neg {n : Type*} (A : Matrix n n ℂ) :
    (-A).map star = -A.map star := by
  ext i j; simp

theorem map_star_map_star {n : Type*} (A : Matrix n n ℂ) :
    (A.map star).map star = A := by
  ext i j; simp

/-- The quaternionic sharp operation `M♯ := -Ω * conj(M) * Ω`. -/
def matSharp (M : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  -Omega * M.map star * Omega

@[simp]
theorem matSharp_one : matSharp 1 = 1 := by
  have h1 : (1 : Matrix (Fin 6) (Fin 6) ℂ).map star = 1 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [matSharp, h1, mul_one, neg_Omega_mul_Omega]

@[simp]
theorem matSharp_mul (A B : Matrix (Fin 6) (Fin 6) ℂ) :
    matSharp (A * B) = matSharp A * matSharp B := by
  calc
    matSharp (A * B) = -Omega * (A.map star * B.map star) * Omega := by
      rw [matSharp, map_star_mul]
    _ = -Omega * A.map star * 1 * B.map star * Omega := by simp [Matrix.mul_assoc]
    _ = -Omega * A.map star * (Omega * (-Omega)) * B.map star * Omega := by
      rw [Omega_mul_neg_Omega]
    _ = (-Omega * A.map star * Omega) * (-Omega * B.map star * Omega) := by
      simp [Matrix.mul_assoc]

@[simp]
theorem matSharp_add (A B : Matrix (Fin 6) (Fin 6) ℂ) :
    matSharp (A + B) = matSharp A + matSharp B := by
  have hmap : (A + B).map star = A.map star + B.map star := by ext i j; simp
  rw [matSharp, hmap, Matrix.mul_add, Matrix.add_mul, matSharp, matSharp]

@[simp]
theorem matSharp_sub (A B : Matrix (Fin 6) (Fin 6) ℂ) :
    matSharp (A - B) = matSharp A - matSharp B := by
  have hmap : (A - B).map star = A.map star - B.map star := by ext i j; simp
  rw [matSharp, hmap, Matrix.mul_sub, Matrix.sub_mul, matSharp, matSharp]

@[simp]
theorem matSharp_neg (A : Matrix (Fin 6) (Fin 6) ℂ) :
    matSharp (-A) = -matSharp A := by
  rw [matSharp, map_star_neg, Matrix.mul_neg, Matrix.neg_mul, matSharp]

@[simp]
theorem matSharp_smul (c : ℂ) (A : Matrix (Fin 6) (Fin 6) ℂ) :
    matSharp (c • A) = star c • matSharp A := by
  have hmap : (c • A).map star = star c • A.map star := by ext i j; simp
  rw [matSharp, hmap, Matrix.mul_smul, Matrix.smul_mul, matSharp]

@[simp]
theorem star_matSharp (A : Matrix (Fin 6) (Fin 6) ℂ) :
    star (matSharp A) = matSharp (star A) := by
  have h1 : star (A.map star) = (star A).map star := by
    ext i j; simp [Matrix.star_apply]
  simp only [matSharp, star_mul, star_neg, star_Omega, neg_neg, h1, Matrix.mul_assoc,
    Matrix.neg_mul, Matrix.mul_neg]

@[simp]
theorem map_star_matSharp (A : Matrix (Fin 6) (Fin 6) ℂ) :
    (matSharp A).map star = -Omega * A * Omega := by
  rw [matSharp, map_star_mul, map_star_mul, map_star_neg, map_star_Omega, map_star_map_star]

@[simp]
theorem matSharp_matSharp (A : Matrix (Fin 6) (Fin 6) ℂ) :
    matSharp (matSharp A) = A := by
  calc
    matSharp (matSharp A) = -Omega * (-Omega * A * Omega) * Omega := by
      rw [matSharp, map_star_matSharp]
    _ = ((-Omega) * (-Omega)) * A * (Omega * Omega) := by simp [Matrix.mul_assoc]
    _ = (-1) * A * (-1) := by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Omega_mul_self]
    _ = A := by simp

theorem matSharp_mem_unitaryGroup {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) :
    matSharp U ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_matSharp, ← matSharp_mul,
    Matrix.mem_unitaryGroup_iff.mp hU, matSharp_one]

theorem det_matSharp (M : Matrix (Fin 6) (Fin 6) ℂ) :
    (matSharp M).det = star M.det := by
  have hneg : (-Omega).det = 1 := by
    rw [Matrix.det_neg, Fintype.card_fin]
    norm_num [det_Omega]
  have hmap : (M.map star).det = star M.det := by
    simpa [RingHom.mapMatrix_apply] using ((starRingEnd ℂ).map_det M).symm
  rw [matSharp, Matrix.det_mul, Matrix.det_mul, hneg, det_Omega, hmap, one_mul, mul_one]

/-- Block-scalar phase diagonal matrix `diag(e^{i θ₀} I₂, e^{i θ₁} I₂, e^{i θ₂} I₂)`. -/
noncomputable def phaseDiag (θ : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  blockDiagMat (fun a => Complex.exp (Complex.I * (θ a : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem star_exp_I_mul_ofReal (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) := by
  rw [RCLike.star_def, ← Complex.exp_conj]
  simp [Complex.conj_I, Complex.conj_ofReal]

theorem exp_I_mul_ofReal_mul_star (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) * star (Complex.exp (Complex.I * (t : ℂ))) = 1 := by
  rw [star_exp_I_mul_ofReal, ← Complex.exp_add]
  simp

theorem phaseDiag_mem_unitaryGroup (θ : Fin 3 → ℝ) :
    phaseDiag θ ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
  apply blockDiagMat_mem_unitaryGroup
  intro a
  rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_one, exp_I_mul_ofReal_mul_star, one_smul]

@[simp]
theorem star_phaseDiag (θ : Fin 3 → ℝ) :
    star (phaseDiag θ) = phaseDiag (-θ) := by
  simp only [phaseDiag, star_blockDiagMat, star_smul, star_one, Pi.neg_apply,
    star_exp_I_mul_ofReal]

@[simp]
theorem map_star_phaseDiag (θ : Fin 3 → ℝ) :
    (phaseDiag θ).map star = phaseDiag (-θ) := by
  simp only [phaseDiag, map_star_blockDiagMat]
  congr 1
  funext a
  ext r s
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    star_exp_I_mul_ofReal, Pi.neg_apply, Matrix.one_apply]
  split_ifs <;> simp

@[simp]
theorem phaseDiag_mul (θ₁ θ₂ : Fin 3 → ℝ) :
    phaseDiag θ₁ * phaseDiag θ₂ = phaseDiag (θ₁ + θ₂) := by
  simp only [phaseDiag, blockDiagMat_mul, Matrix.mul_smul, smul_smul, mul_one,
    ← Complex.exp_add, Pi.add_apply, Complex.ofReal_add, mul_add]
  congr 1
  funext a
  congr 2
  ring

@[simp]
theorem phaseDiag_zero : phaseDiag 0 = 1 := by
  simp [phaseDiag]

theorem phaseDiag_comm_Omega (θ : Fin 3 → ℝ) :
    phaseDiag θ * Omega = Omega * phaseDiag θ := by
  simp only [phaseDiag, Omega, blockDiagMat_mul, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one]

theorem det_phaseDiag (θ : Fin 3 → ℝ) :
    (phaseDiag θ).det = Complex.exp (2 * Complex.I * ∑ a : Fin 3, (θ a : ℂ)) := by
  rw [phaseDiag, det_blockDiagMat]
  have h1 : ∀ a : Fin 3,
      (Complex.exp (Complex.I * (θ a : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
        Complex.exp (2 * Complex.I * (θ a : ℂ)) := fun a => by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Complex.exp_nat_mul]
    ring_nf
  simp_rw [h1, ← Complex.exp_sum, Finset.mul_sum]

/-! ### Lemma 2: Quaternionic reduction, Kramers operator, and diagonalization -/

/-- The unitary Kramers operator `T_U(φ, ψ) = Uᴴ Ψ(ψ) U♯ Φ(φ)ᴴ`. -/
noncomputable def T_op (U : Matrix (Fin 6) (Fin 6) ℂ) (φ ψ : Fin 3 → ℝ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  star U * phaseDiag ψ * matSharp U * star (phaseDiag φ)

theorem T_op_mem_unitaryGroup {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (φ ψ : Fin 3 → ℝ) :
    T_op U φ ψ ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (Unitary.star_mem hU) (phaseDiag_mem_unitaryGroup ψ)) (matSharp_mem_unitaryGroup hU))
    (Unitary.star_mem (phaseDiag_mem_unitaryGroup φ))

theorem det_T_op (U : Matrix (Fin 6) (Fin 6) ℂ) (φ ψ : Fin 3 → ℝ) :
    (T_op U φ ψ).det =
      (star U.det) ^ 2 * Complex.exp (2 * Complex.I * (∑ a : Fin 3, (ψ a : ℂ) -
        ∑ b : Fin 3, (φ b : ℂ))) := by
  rw [T_op, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, det_matSharp,
    star_phaseDiag, det_phaseDiag, det_phaseDiag]
  have hneg : ∑ b : Fin 3, ((-φ) b : ℂ) = -∑ b : Fin 3, (φ b : ℂ) := by
    simp [Finset.sum_neg_distrib]
  rw [hneg]
  have hExp : Complex.exp (2 * Complex.I * ∑ a : Fin 3, (ψ a : ℂ)) *
      Complex.exp (2 * Complex.I * -∑ b : Fin 3, (φ b : ℂ)) =
      Complex.exp (2 * Complex.I * (∑ a : Fin 3, (ψ a : ℂ) - ∑ b : Fin 3, (φ b : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    star U.det * Complex.exp (2 * Complex.I * ∑ a : Fin 3, (ψ a : ℂ)) * star U.det *
        Complex.exp (2 * Complex.I * -∑ b : Fin 3, (φ b : ℂ))
      = (star U.det) ^ 2 * (Complex.exp (2 * Complex.I * ∑ a : Fin 3, (ψ a : ℂ)) *
        Complex.exp (2 * Complex.I * -∑ b : Fin 3, (φ b : ℂ))) := by ring
    _ = _ := by rw [hExp]

/-- The anti-linear Kramers involution `K_φ(v) = Φ(φ) Ω conj(v)`. -/
noncomputable def K_op (φ : Fin 3 → ℝ) (v : Fin 6 → ℂ) : Fin 6 → ℂ :=
  phaseDiag φ *ᵥ (Omega *ᵥ star v)

theorem K_op_add (φ : Fin 3 → ℝ) (v w : Fin 6 → ℂ) :
    K_op φ (v + w) = K_op φ v + K_op φ w := by
  simp [K_op, Matrix.mulVec_add]

theorem K_op_smul (φ : Fin 3 → ℝ) (c : ℂ) (v : Fin 6 → ℂ) :
    K_op φ (c • v) = star c • K_op φ v := by
  simp [K_op, star_smul, Matrix.mulVec_smul]

theorem star_mulVec (M : Matrix (Fin 6) (Fin 6) ℂ) (v : Fin 6 → ℂ) :
    star (M *ᵥ v) = M.map star *ᵥ star v := by
  ext i
  simp [Matrix.mulVec, dotProduct, star_sum]

/-- Lemma 2(a): `K_φ² = -id`. -/
theorem K_op_K_op (φ : Fin 3 → ℝ) (v : Fin 6 → ℂ) :
    K_op φ (K_op φ v) = -v := by
  simp only [K_op, star_mulVec, map_star_phaseDiag, map_star_Omega, star_star]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hM : phaseDiag φ * Omega * phaseDiag (-φ) * Omega = -1 := by
    calc
      phaseDiag φ * Omega * phaseDiag (-φ) * Omega
        = phaseDiag φ * (Omega * phaseDiag (-φ)) * Omega := by simp [Matrix.mul_assoc]
      _ = phaseDiag φ * (phaseDiag (-φ) * Omega) * Omega := by rw [← phaseDiag_comm_Omega]
      _ = (phaseDiag φ * phaseDiag (-φ)) * (Omega * Omega) := by
          rw [← Matrix.mul_assoc (phaseDiag φ), Matrix.mul_assoc]
      _ = phaseDiag (φ + (-φ)) * (-1) := by rw [phaseDiag_mul, Omega_mul_self]
      _ = -1 := by simp
  rw [hM, Matrix.neg_mulVec, Matrix.one_mulVec]

theorem dotProduct_star_mulVec_left (M : Matrix (Fin 6) (Fin 6) ℂ) (v w : Fin 6 → ℂ) :
    dotProduct (star (M *ᵥ v)) w = dotProduct (star v) (star M *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.star_apply, Pi.star_apply, star_sum,
    star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem dotProduct_star_unitary {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (v w : Fin 6 → ℂ) :
    dotProduct (star (U *ᵥ v)) (U *ᵥ w) = dotProduct (star v) w := by
  rw [dotProduct_star_mulVec_left, Matrix.mulVec_mulVec,
    Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mulVec]

/-- Anti-unitarity of `K_φ`: `⟪K_φ v, K_φ w⟫ = ⟪w, v⟫`. -/
theorem dotProduct_star_K_op (φ : Fin 3 → ℝ) (v w : Fin 6 → ℂ) :
    dotProduct (star (K_op φ v)) (K_op φ w) = dotProduct (star w) v := by
  rw [K_op, K_op, dotProduct_star_unitary (phaseDiag_mem_unitaryGroup φ),
    dotProduct_star_unitary Omega_mem_unitaryGroup]
  simp only [dotProduct, Pi.star_apply, star_star]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Lemma 2(a): `⟪v, K_φ v⟫ = 0`. -/
theorem dotProduct_star_self_K_op (φ : Fin 3 → ℝ) (v : Fin 6 → ℂ) :
    dotProduct (star v) (K_op φ v) = 0 := by
  have h1 := dotProduct_star_K_op φ v (K_op φ v)
  rw [K_op_K_op] at h1
  have h2 : dotProduct (star (K_op φ v)) (-v) = -dotProduct (star (K_op φ v)) v := by
    simp [dotProduct]
  rw [h2] at h1
  have h3 : dotProduct (star (K_op φ v)) v = 0 := by
    have : (2 : ℂ) * dotProduct (star (K_op φ v)) v = 0 := by
      linear_combination -h1
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have h4 : star (dotProduct (star (K_op φ v)) v) = dotProduct (star v) (K_op φ v) := by
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← h4, h3, star_zero]

/-- Lemma 2(b) core operator identity: `T_U(φ, ψ) K_φ v = K_φ (T_U(φ, ψ)ᴴ v)`. -/
theorem T_op_mulVec_K_op (U : Matrix (Fin 6) (Fin 6) ℂ) (φ ψ : Fin 3 → ℝ) (v : Fin 6 → ℂ) :
    T_op U φ ψ *ᵥ K_op φ v = K_op φ (star (T_op U φ ψ) *ᵥ v) := by
  simp only [K_op, star_mulVec]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  have hLHS : T_op U φ ψ * phaseDiag φ * Omega =
      star U * phaseDiag ψ * Omega * U.map star := by
    calc
      T_op U φ ψ * phaseDiag φ * Omega
        = star U * phaseDiag ψ * (-Omega * U.map star * Omega) *
            (phaseDiag (-φ) * phaseDiag φ) * Omega := by
          simp [T_op, matSharp, Matrix.mul_assoc]
      _ = star U * phaseDiag ψ * (-Omega) * U.map star * (Omega * Omega) := by
          rw [phaseDiag_mul, neg_add_cancel, phaseDiag_zero, mul_one]
          simp [Matrix.mul_assoc]
      _ = star U * phaseDiag ψ * (-Omega) * U.map star * (-1) := by rw [Omega_mul_self]
      _ = star U * phaseDiag ψ * Omega * U.map star := by simp
  have hRHS : phaseDiag φ * Omega * (star (T_op U φ ψ)).map star =
      star U * phaseDiag ψ * Omega * U.map star := by
    have hTstar : star (T_op U φ ψ) =
        phaseDiag φ * matSharp (star U) * phaseDiag (-ψ) * U := by
      simp [T_op, star_mul, Matrix.mul_assoc]
    rw [hTstar, map_star_mul, map_star_mul, map_star_mul, map_star_phaseDiag,
      map_star_phaseDiag, neg_neg, map_star_matSharp]
    have h1 : phaseDiag φ * Omega * (phaseDiag (-φ) * (-Omega * star U * Omega) *
        phaseDiag ψ * U.map star) =
        (phaseDiag φ * phaseDiag (-φ)) * (Omega * (-Omega)) * star U *
          (Omega * phaseDiag ψ) * U.map star := by
      have hc : Omega * phaseDiag (-φ) = phaseDiag (-φ) * Omega :=
        (phaseDiag_comm_Omega (-φ)).symm
      calc
        phaseDiag φ * Omega * (phaseDiag (-φ) * (-Omega * star U * Omega) *
            phaseDiag ψ * U.map star)
          = phaseDiag φ * (Omega * phaseDiag (-φ)) * (-Omega) * star U *
              (Omega * phaseDiag ψ) * U.map star := by simp only [Matrix.mul_assoc]
        _ = phaseDiag φ * (phaseDiag (-φ) * Omega) * (-Omega) * star U *
              (Omega * phaseDiag ψ) * U.map star := by rw [hc]
        _ = (phaseDiag φ * phaseDiag (-φ)) * (Omega * (-Omega)) * star U *
              (Omega * phaseDiag ψ) * U.map star := by simp only [Matrix.mul_assoc]
    rw [h1, phaseDiag_mul, add_neg_cancel, phaseDiag_zero, Omega_mul_neg_Omega,
      ← phaseDiag_comm_Omega ψ]
    simp [Matrix.mul_assoc]
  rw [hLHS, hRHS]

/-- Lemma 2(b): If `T_U(φ, ψ) u = λ u`, then `U K_φ u = conj(λ) K_ψ (U u)`. -/
theorem eigenvector_U_K_op {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) {φ ψ : Fin 3 → ℝ} {lam : ℂ} {u : Fin 6 → ℂ}
    (heig : T_op U φ ψ *ᵥ u = lam • u) :
    U *ᵥ K_op φ u = star lam • K_op ψ (U *ᵥ u) := by
  have h1 : phaseDiag (-ψ) *ᵥ (U *ᵥ (T_op U φ ψ *ᵥ u)) =
      lam • (phaseDiag (-ψ) *ᵥ (U *ᵥ u)) := by
    rw [heig, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hLHS1 : phaseDiag (-ψ) *ᵥ (U *ᵥ (T_op U φ ψ *ᵥ u)) =
      (-Omega * U.map star * Omega * phaseDiag (-φ)) *ᵥ u := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    calc
      phaseDiag (-ψ) * U * T_op U φ ψ
        = phaseDiag (-ψ) * (U * star U) * phaseDiag ψ * matSharp U * phaseDiag (-φ) := by
          simp [T_op, Matrix.mul_assoc]
      _ = (phaseDiag (-ψ) * phaseDiag ψ) * matSharp U * phaseDiag (-φ) := by
          rw [Matrix.mem_unitaryGroup_iff.mp hU, mul_one]
      _ = -Omega * U.map star * Omega * phaseDiag (-φ) := by
          rw [phaseDiag_mul, neg_add_cancel, phaseDiag_zero, one_mul, matSharp]
  rw [hLHS1] at h1
  have h2 := congrArg star h1
  simp only [star_mulVec, star_smul, map_star_mul, map_star_neg, map_star_Omega,
    map_star_map_star, map_star_phaseDiag, neg_neg] at h2
  have h3 := congrArg (Omega *ᵥ ·) h2
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h3
  have hL : Omega * (-Omega * U * Omega * phaseDiag φ) = U * phaseDiag φ * Omega := by
    calc
      Omega * (-Omega * U * Omega * phaseDiag φ)
        = (Omega * (-Omega)) * U * (Omega * phaseDiag φ) := by simp [Matrix.mul_assoc]
      _ = U * (phaseDiag φ * Omega) := by
          rw [Omega_mul_neg_Omega, one_mul, ← phaseDiag_comm_Omega φ]
      _ = U * phaseDiag φ * Omega := by simp [Matrix.mul_assoc]
  have hR : Omega * phaseDiag ψ = phaseDiag ψ * Omega := (phaseDiag_comm_Omega ψ).symm
  rw [hL, hR] at h3
  rw [K_op, K_op, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, star_mulVec,
    Matrix.mulVec_mulVec]
  simpa only [Matrix.mul_assoc] using h3

/-- For a unitary matrix `T`, any nonzero eigenvector `T u = λ u` has `|λ| = 1`, `Tᴴ u = conj(λ) u`,
and (when `T` commutes with `K_φ` in the Kramers sense) `T (K_φ u) = λ (K_φ u)`. -/
theorem unitary_eigenvector_props {T : Matrix (Fin 6) (Fin 6) ℂ}
    (hT : T ∈ Matrix.unitaryGroup (Fin 6) ℂ) {lam : ℂ} {u : Fin 6 → ℂ}
    (heig : T *ᵥ u = lam • u) (hu : u ≠ 0) :
    ‖lam‖ = 1 ∧ star lam * lam = 1 ∧ star T *ᵥ u = star lam • u := by
  have hnorm_pos : dotProduct (star u) u ≠ 0 := by
    intro h0
    apply hu
    ext i
    have hre : (dotProduct (star u) u).re = 0 := by rw [h0]; simp
    have hsum : ∑ j : Fin 6, ‖u j‖ ^ 2 = 0 := by
      simpa [dotProduct, Complex.mul_re, Complex.normSq_apply, Complex.sq_norm] using hre
    have hi : ‖u i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖u j‖)).mp hsum i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  have h1 := dotProduct_star_unitary hT u u
  rw [heig, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc] at h1
  have hstar_mul : star lam * lam = 1 := by
    have hdiff : (star lam * lam - 1) * dotProduct (star u) u = 0 := by
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hnorm_pos)
  have hnorm : ‖lam‖ = 1 := by
    have hsq : ‖lam‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hstar_mul
      simpa [Complex.mul_re, Complex.normSq_apply, Complex.sq_norm] using hre
    nlinarith [norm_nonneg lam]
  have hstar_eig : star T *ᵥ u = star lam • u := by
    have hT1 : star T *ᵥ (T *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, Matrix.mem_unitaryGroup_iff'.mp hT, Matrix.one_mulVec]
    rw [heig, Matrix.mulVec_smul] at hT1
    calc
      star T *ᵥ u = (star lam * lam) • (star T *ᵥ u) := by rw [hstar_mul, one_smul]
      _ = star lam • (lam • (star T *ᵥ u)) := by rw [mul_smul]
      _ = star lam • u := by rw [hT1]
  exact ⟨hnorm, hstar_mul, hstar_eig⟩

/-! ### Kramers Unitary Diagonalization -/

private theorem dotProduct_star_eq_inner (v w : Fin 6 → ℂ) :
    inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 w) = dotProduct (star v) w := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem exists_kramers_step {T : Matrix (Fin 6) (Fin 6) ℂ}
    (hT : T ∈ Matrix.unitaryGroup (Fin 6) ℂ) (φ : Fin 3 → ℝ)
    (hTK : ∀ v, T *ᵥ K_op φ v = K_op φ (star T *ᵥ v))
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin 6)))
    (hW_T : ∀ x ∈ W, WithLp.toLp 2 (T *ᵥ x.ofLp) ∈ W)
    (hW_K : ∀ x ∈ W, WithLp.toLp 2 (K_op φ x.ofLp) ∈ W)
    (hpos : 0 < Module.finrank ℂ W) :
    ∃ (lam : ℂ) (u : Fin 6 → ℂ) (W' : Submodule ℂ (EuclideanSpace ℂ (Fin 6))),
      W' ≤ W ∧
      WithLp.toLp 2 u ∈ W ∧
      WithLp.toLp 2 (K_op φ u) ∈ W ∧
      dotProduct (star u) u = 1 ∧
      ‖lam‖ = 1 ∧
      T *ᵥ u = lam • u ∧
      T *ᵥ K_op φ u = lam • K_op φ u ∧
      (∀ x ∈ W', dotProduct (star u) x.ofLp = 0 ∧
        dotProduct (star (K_op φ u)) x.ofLp = 0) ∧
      (∀ x ∈ W', WithLp.toLp 2 (T *ᵥ x.ofLp) ∈ W') ∧
      (∀ x ∈ W', WithLp.toLp 2 (K_op φ x.ofLp) ∈ W') ∧
      Module.finrank ℂ W ≤ Module.finrank ℂ W' + 2 := by
  let Tlin : Module.End ℂ (EuclideanSpace ℂ (Fin 6)) :=
    { toFun := fun x => WithLp.toLp 2 (T *ᵥ x.ofLp)
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
  have hInv : ∀ x ∈ W, Tlin x ∈ W := hW_T
  let f : Module.End ℂ W := Tlin.restrict hInv
  have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨lam, hlam⟩ := f.exists_eigenvalue
  obtain ⟨⟨v, hvW⟩, hv_mem, hv_ne⟩ := hlam.exists_hasEigenvector
  have hv0 : v ≠ 0 := fun h => hv_ne (Subtype.ext h)
  have hfv : T *ᵥ v.ofLp = lam • v.ofLp := by
    have h1 := Module.End.mem_eigenspace_iff.mp hv_mem
    have h2 := congrArg (fun x : W => x.1.ofLp) h1
    simpa [f, Tlin] using h2
  have hv_norm_pos : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv0
  let c : ℂ := ((‖v‖ : ℝ) : ℂ)⁻¹
  let u : Fin 6 → ℂ := c • v.ofLp
  have huW : WithLp.toLp 2 u ∈ W := by
    have : WithLp.toLp 2 u = c • v := by ext i; simp [u]
    rw [this]
    exact W.smul_mem c hvW
  have hKuW : WithLp.toLp 2 (K_op φ u) ∈ W := hW_K _ huW
  have hu_norm : dotProduct (star u) u = 1 := by
    have h1 : inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 u) = (1 : ℂ) := by
      have hv_eq : WithLp.toLp 2 u = c • v := by ext i; simp [u]
      rw [hv_eq, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hv_norm_pos)
      simp only [c, Complex.coe_algebraMap, map_inv₀, Complex.conj_ofReal]
      field_simp [hne]
    rw [← dotProduct_star_eq_inner]
    exact h1
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0] at hu_norm
    simp only [star_zero, dotProduct_zero] at hu_norm
    exact zero_ne_one hu_norm
  have hu_eig : T *ᵥ u = lam • u := by
    dsimp only [u]
    rw [Matrix.mulVec_smul, hfv, smul_comm]
  obtain ⟨hlam_norm, _, hu_star_eig⟩ := unitary_eigenvector_props hT hu_eig hu_ne
  have hKu_eig : T *ᵥ K_op φ u = lam • K_op φ u := by
    rw [hTK u, hu_star_eig, K_op_smul, star_star]
  have hKu_ne : K_op φ u ≠ 0 := by
    intro h0
    have h1 := K_op_K_op φ u
    rw [h0] at h1
    have hK0 : K_op φ 0 = 0 := by simp [K_op]
    rw [hK0] at h1
    exact hu_ne (neg_eq_zero.mp h1.symm)
  obtain ⟨_, _, hKu_star_eig⟩ := unitary_eigenvector_props hT hKu_eig hKu_ne
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin 6)) :=
    Submodule.span ℂ ({WithLp.toLp 2 u, WithLp.toLp 2 (K_op φ u)} : Set _)
  let W' : Submodule ℂ (EuclideanSpace ℂ (Fin 6)) := W ⊓ Sᗮ
  have hSW : S ≤ W := by
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact huW
    · exact hKuW
  have hW'_orth : ∀ x ∈ W', dotProduct (star u) x.ofLp = 0 ∧
      dotProduct (star (K_op φ u)) x.ofLp = 0 := by
    intro x hx
    have hxS : x ∈ Sᗮ := hx.2
    have h1 : inner ℂ (WithLp.toLp 2 u) x = 0 :=
      (Submodule.mem_orthogonal S x).mp hxS _ (Submodule.subset_span (by simp))
    have h2 : inner ℂ (WithLp.toLp 2 (K_op φ u)) x = 0 :=
      (Submodule.mem_orthogonal S x).mp hxS _ (Submodule.subset_span (by simp))
    rw [← dotProduct_star_eq_inner, WithLp.toLp_ofLp]
    rw [← dotProduct_star_eq_inner, WithLp.toLp_ofLp]
    exact ⟨h1, h2⟩
  have hW'_T : ∀ x ∈ W', WithLp.toLp 2 (T *ᵥ x.ofLp) ∈ W' := by
    intro x hx
    refine ⟨hW_T x hx.1, ?_⟩
    change WithLp.toLp 2 (T *ᵥ x.ofLp) ∈ Sᗮ
    rw [Submodule.mem_orthogonal]
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rw [dotProduct_star_eq_inner]
        have hEq : dotProduct (star u) (T *ᵥ x.ofLp) =
            dotProduct (star (star T *ᵥ u)) x.ofLp := by
          rw [dotProduct_star_mulVec_left, star_star]
        rw [hEq, hu_star_eig, star_smul, star_star, smul_dotProduct, (hW'_orth x hx).1, smul_zero]
      · rw [dotProduct_star_eq_inner]
        have hEq : dotProduct (star (K_op φ u)) (T *ᵥ x.ofLp) =
            dotProduct (star (star T *ᵥ K_op φ u)) x.ofLp := by
          rw [dotProduct_star_mulVec_left, star_star]
        rw [hEq, hKu_star_eig, star_smul, star_star, smul_dotProduct, (hW'_orth x hx).2, smul_zero]
    · simp
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
  have hW'_K : ∀ x ∈ W', WithLp.toLp 2 (K_op φ x.ofLp) ∈ W' := by
    intro x hx
    refine ⟨hW_K x hx.1, ?_⟩
    change WithLp.toLp 2 (K_op φ x.ofLp) ∈ Sᗮ
    rw [Submodule.mem_orthogonal]
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rw [dotProduct_star_eq_inner]
        have h1 := dotProduct_star_K_op φ (K_op φ u) x.ofLp
        rw [K_op_K_op] at h1
        have h2 : dotProduct (star (-u)) (K_op φ x.ofLp) =
            -dotProduct (star u) (K_op φ x.ofLp) := by simp [dotProduct]
        rw [h2] at h1
        have h3 : dotProduct (star x.ofLp) (K_op φ u) = 0 := by
          have hs := congrArg star (hW'_orth x hx).2
          have hst : star (dotProduct (star (K_op φ u)) x.ofLp) =
              dotProduct (star x.ofLp) (K_op φ u) := by
            simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [hst, star_zero] at hs
          exact hs
        rw [h3] at h1
        exact neg_eq_zero.mp h1
      · rw [dotProduct_star_eq_inner, dotProduct_star_K_op]
        have hs := congrArg star (hW'_orth x hx).1
        have hst : star (dotProduct (star u) x.ofLp) = dotProduct (star x.ofLp) u := by
          simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hst, star_zero] at hs
        exact hs
    · simp
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
  have hdim : Module.finrank ℂ W ≤ Module.finrank ℂ W' + 2 := by
    have hsup : W ⊔ Sᗮ = ⊤ := eq_top_iff.mpr <| by
      rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := S)]
      exact sup_le_sup_right hSW Sᗮ
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W Sᗮ
    rw [hsup, finrank_top] at h1
    have h2 := Submodule.finrank_add_finrank_orthogonal S
    have hS : Module.finrank ℂ S ≤ 2 := by
      calc
        Module.finrank ℂ S ≤ ({WithLp.toLp 2 u, WithLp.toLp 2 (K_op φ u)} :
            Finset (EuclideanSpace ℂ (Fin 6))).card := by
          simpa [S, Finset.coe_insert, Finset.coe_singleton] using
            finrank_span_le_card ({WithLp.toLp 2 u, WithLp.toLp 2 (K_op φ u)} : Set _)
        _ ≤ 2 := Finset.card_le_two
    change Module.finrank ℂ W ≤ Module.finrank ℂ (↥(W ⊓ Sᗮ)) + 2
    omega
  exact ⟨lam, u, W', inf_le_left, huW, hKuW, hu_norm, hlam_norm, hu_eig, hKu_eig,
    hW'_orth, hW'_T, hW'_K, hdim⟩

private theorem fin2_eq_zero_or_one (r : Fin 2) : r = 0 ∨ r = 1 := by
  fin_cases r <;> simp

private theorem dotProduct_star_comm (v w : Fin 6 → ℂ) :
    dotProduct (star v) w = star (dotProduct (star w) v) := by
  simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Full Kramers Unitary Diagonalization: any unitary matrix `T ∈ U(6)` satisfying
`T (K_φ v) = K_φ (Tᴴ v)` admits a `K_φ`-paired unitary diagonalization
`T = Q * blockDiagMat (fun k => lam k • 1) * Qᴴ` with `Q ∈ U(6)` whose columns are
`(u 0, K_φ (u 0), u 1, K_φ (u 1), u 2, K_φ (u 2))`. -/
theorem exists_kramers_orthonormal_eigenvectors {T : Matrix (Fin 6) (Fin 6) ℂ}
    (hT : T ∈ Matrix.unitaryGroup (Fin 6) ℂ) (φ : Fin 3 → ℝ)
    (hTK : ∀ v, T *ᵥ K_op φ v = K_op φ (star T *ᵥ v)) :
    ∃ (lam : Fin 3 → ℂ) (u : Fin 3 → (Fin 6 → ℂ)) (Q : Matrix (Fin 6) (Fin 6) ℂ),
      Q ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      (∀ k i, Q i (blockIdx k 0) = u k i) ∧
      (∀ k i, Q i (blockIdx k 1) = K_op φ (u k) i) ∧
      (∀ k, ‖lam k‖ = 1) ∧
      (∀ k, T *ᵥ u k = lam k • u k) ∧
      (∀ k, T *ᵥ K_op φ (u k) = lam k • K_op φ (u k)) ∧
      T = Q * blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q := by
  have htop_dim : Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 6))) = 6 := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨lam0, u0, W1, _, _, _, hu0_n, hlam0, hu0_e, hKu0_e, hW1_o, hW1_T, hW1_K, hdim1⟩ :=
    exists_kramers_step hT φ hTK ⊤ (fun _ _ => trivial) (fun _ _ => trivial) (by omega)
  obtain ⟨lam1, u1, W2, hW2_le, hu1_W1, hKu1_W1, hu1_n, hlam1, hu1_e, hKu1_e,
      hW2_o, hW2_T, hW2_K, hdim2⟩ :=
    exists_kramers_step hT φ hTK W1 hW1_T hW1_K (by omega)
  obtain ⟨lam2, u2, _, _, hu2_W2, hKu2_W2, hu2_n, hlam2, hu2_e, hKu2_e, _, _, _, _⟩ :=
    exists_kramers_step hT φ hTK W2 hW2_T hW2_K (by omega)
  let lam : Fin 3 → ℂ := ![lam0, lam1, lam2]
  let u : Fin 3 → (Fin 6 → ℂ) := ![u0, u1, u2]
  let col : Fin 3 → Fin 2 → (Fin 6 → ℂ) := fun k r => if r = 0 then u k else K_op φ (u k)
  let Q : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i j =>
    col ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, by omega⟩ i
  have hQ_col : ∀ k r i, Q i (blockIdx k r) = col k r i := by
    intro k r i
    have h1 : (blockIdx k r).1 / 2 = k.1 := by simp [blockIdx]; omega
    have h2 : (blockIdx k r).1 % 2 = r.1 := by simp [blockIdx]; omega
    simp only [Q, Matrix.of_apply]
    congr 1
    · exact Fin.ext h1
    · exact Fin.ext h2
  have hQ0 : ∀ k i, Q i (blockIdx k 0) = u k i := fun k i => by simp [hQ_col, col]
  have hQ1 : ∀ k i, Q i (blockIdx k 1) = K_op φ (u k) i := fun k i => by simp [hQ_col, col]
  have hlam_norm : ∀ k, ‖lam k‖ = 1 := fun k => by fin_cases k <;> assumption
  have hu_eig : ∀ k, T *ᵥ u k = lam k • u k := fun k => by fin_cases k <;> assumption
  have hKu_eig : ∀ k, T *ᵥ K_op φ (u k) = lam k • K_op φ (u k) := fun k => by
    fin_cases k <;> assumption
  have hu_n : ∀ k, dotProduct (star (u k)) (u k) = 1 := fun k => by fin_cases k <;> assumption
  have hcol_orth : ∀ (a b : Fin 3) (r s : Fin 2),
      dotProduct (star (col a r)) (col b s) = if a = b ∧ r = s then 1 else 0 := by
    have hlt : ∀ (a b : Fin 3) (r s : Fin 2), a < b →
        dotProduct (star (col a r)) (col b s) = 0 := by
      intro a b r s hab
      have hu2_W1 : WithLp.toLp 2 u2 ∈ W1 := hW2_le hu2_W2
      have hKu2_W1 : WithLp.toLp 2 (K_op φ u2) ∈ W1 := hW2_le hKu2_W2
      fin_cases a <;> fin_cases b <;> try (exfalso; revert hab; decide)
      · -- a = 0, b = 1
        rcases fin2_eq_zero_or_one r with rfl | rfl <;>
          rcases fin2_eq_zero_or_one s with rfl | rfl
        · exact (hW1_o _ hu1_W1).1
        · exact (hW1_o _ hKu1_W1).1
        · exact (hW1_o _ hu1_W1).2
        · exact (hW1_o _ hKu1_W1).2
      · -- a = 0, b = 2
        rcases fin2_eq_zero_or_one r with rfl | rfl <;>
          rcases fin2_eq_zero_or_one s with rfl | rfl
        · exact (hW1_o _ hu2_W1).1
        · exact (hW1_o _ hKu2_W1).1
        · exact (hW1_o _ hu2_W1).2
        · exact (hW1_o _ hKu2_W1).2
      · -- a = 1, b = 2
        rcases fin2_eq_zero_or_one r with rfl | rfl <;>
          rcases fin2_eq_zero_or_one s with rfl | rfl
        · exact (hW2_o _ hu2_W2).1
        · exact (hW2_o _ hKu2_W2).1
        · exact (hW2_o _ hu2_W2).2
        · exact (hW2_o _ hKu2_W2).2
    intro a b r s
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hne : a ≠ b := ne_of_lt hab
      simp [hne, hlt a b r s hab]
    · rcases fin2_eq_zero_or_one r with rfl | rfl <;>
        rcases fin2_eq_zero_or_one s with rfl | rfl
      · simp [col, hu_n a]
      · simp [col, dotProduct_star_self_K_op]
      · simp [col]
        rw [dotProduct_star_comm, dotProduct_star_self_K_op, star_zero]
      · simp [col, dotProduct_star_K_op, hu_n a]
    · have hne : a ≠ b := ne_of_gt hba
      simp only [hne, false_and, ↓reduceIte]
      rw [dotProduct_star_comm, hlt b a s r hba, star_zero]
  have hQ_mem : Q ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    change (star Q * Q) (blockIdx a r) (blockIdx b s) =
      (1 : Matrix (Fin 6) (Fin 6) ℂ) (blockIdx a r) (blockIdx b s)
    have hmul : (star Q * Q) (blockIdx a r) (blockIdx b s) =
        dotProduct (star (col a r)) (col b s) := by
      simp only [Matrix.mul_apply, Matrix.star_apply, hQ_col, dotProduct, Pi.star_apply]
    rw [hmul, hcol_orth, Matrix.one_apply]
    simp [blockIdx_eq_iff']
  have hTQ : T * Q = Q * blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    change (T * Q) i (blockIdx b s) =
      (Q * blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ))) i (blockIdx b s)
    have hLHS : (T * Q) i (blockIdx b s) = lam b * col b s i := by
      have hcol_eig : T *ᵥ col b s = lam b • col b s := by
        fin_cases s
        · exact hu_eig b
        · exact hKu_eig b
      have := congrFun hcol_eig i
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ_col, Pi.smul_apply,
        smul_eq_mul] using this
    have hRHS : (Q * blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ))) i
        (blockIdx b s) = lam b * col b s i := by
      rw [Matrix.mul_apply, sum_fin6_blockIdx, Finset.sum_eq_single b]
      · simp only [hQ_col, blockDiagMat_apply, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
        ring
      · intro c _ hc
        apply Finset.sum_eq_zero
        intro t _
        simp [hc]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hLHS, hRHS]
  have hT_eq : T = Q * blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q := by
    calc
      T = T * 1 := (mul_one T).symm
      _ = T * (Q * star Q) := by rw [Matrix.mem_unitaryGroup_iff.mp hQ_mem]
      _ = (T * Q) * star Q := by rw [Matrix.mul_assoc]
      _ = Q * blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q := by
        rw [hTQ]
  exact ⟨lam, u, Q, hQ_mem, hQ0, hQ1, hlam_norm, hu_eig, hKu_eig, hT_eq⟩

/-! ### Spectral corollaries of Kramers diagonalization -/

theorem blockDiagMat_scalar_pow (lam : Fin 3 → ℂ) (m : ℕ) :
    (blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ^ m =
      blockDiagMat (fun k => (lam k ^ m) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, blockDiagMat_mul]
    congr 1
    funext k
    simp [smul_smul, pow_succ, mul_comm]

theorem unitary_conj_pow {Q D : Matrix (Fin 6) (Fin 6) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin 6) ℂ) (m : ℕ) :
    (Q * D * star Q) ^ m = Q * D ^ m * star Q := by
  induction m with
  | zero => simp [Matrix.mem_unitaryGroup_iff.mp hQ]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      Q * D ^ m * star Q * (Q * D * star Q)
        = Q * D ^ m * (star Q * Q) * D * star Q := by simp [Matrix.mul_assoc]
      _ = Q * (D ^ m * D) * star Q := by
        rw [Matrix.mem_unitaryGroup_iff'.mp hQ]
        simp [Matrix.mul_assoc]

theorem kramers_trace_pow {T Q : Matrix (Fin 6) (Fin 6) ℂ} {lam : Fin 3 → ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin 6) ℂ)
    (hT : T = Q * blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q)
    (m : ℕ) :
    Matrix.trace (T ^ m) = 2 * ∑ k : Fin 3, lam k ^ m := by
  rw [hT, unitary_conj_pow hQ, blockDiagMat_scalar_pow]
  rw [Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp hQ, one_mul, trace_blockDiagMat]
  have h2 : ∀ k : Fin 3,
      Matrix.trace ((lam k ^ m) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 2 * lam k ^ m := fun k => by
    simp [Matrix.trace]
  simp_rw [h2, ← Finset.mul_sum]

theorem kramers_det {T Q : Matrix (Fin 6) (Fin 6) ℂ} {lam : Fin 3 → ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin 6) ℂ)
    (hT : T = Q * blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q) :
    T.det = (∏ k : Fin 3, lam k) ^ 2 := by
  rw [hT, Matrix.det_mul, Matrix.det_mul, mul_comm Q.det, mul_assoc,
    ← Matrix.det_mul, Matrix.mem_unitaryGroup_iff.mp hQ, Matrix.det_one, mul_one,
    det_blockDiagMat]
  have h2 : ∀ k : Fin 3,
      (lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = lam k ^ 2 := fun k => by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  simp_rw [h2, Finset.prod_pow]

theorem kramers_char_factor {T Q : Matrix (Fin 6) (Fin 6) ℂ} {lam : Fin 3 → ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin 6) ℂ)
    (hT : T = Q * blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Q) :
    (T - lam 0 • 1) * (T - lam 1 • 1) * (T - lam 2 • 1) = 0 := by
  let D := blockDiagMat (fun k => lam k • (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hsub : ∀ c : ℂ, T - c • 1 = Q * (D - c • 1) * star Q := fun c => by
    rw [hT, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, Matrix.mem_unitaryGroup_iff.mp hQ]
  rw [hsub (lam 0), hsub (lam 1), hsub (lam 2)]
  have hQ1 : star Q * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  have hprod : Q * (D - lam 0 • 1) * star Q * (Q * (D - lam 1 • 1) * star Q) *
      (Q * (D - lam 2 • 1) * star Q) =
      Q * ((D - lam 0 • 1) * (D - lam 1 • 1) * (D - lam 2 • 1)) * star Q := by
    calc
      Q * (D - lam 0 • 1) * star Q * (Q * (D - lam 1 • 1) * star Q) *
          (Q * (D - lam 2 • 1) * star Q)
        = Q * (D - lam 0 • 1) * (star Q * Q) * (D - lam 1 • 1) * (star Q * Q) *
          (D - lam 2 • 1) * star Q := by simp [Matrix.mul_assoc]
      _ = Q * ((D - lam 0 • 1) * (D - lam 1 • 1) * (D - lam 2 • 1)) * star Q := by
        rw [hQ1]; simp [Matrix.mul_assoc]
  rw [hprod]
  have hDsub : ∀ c : ℂ, D - c • 1 =
      blockDiagMat (fun k => (lam k - c) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := fun c => by
    ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    change (D - c • (1 : Matrix (Fin 6) (Fin 6) ℂ)) (blockIdx a r) (blockIdx b s) =
      blockDiagMat (fun k => (lam k - c) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (blockIdx a r) (blockIdx b s)
    simp only [D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, blockDiagMat_apply,
      blockIdx_eq_iff', smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      by_cases hrs : r = s <;> simp [hrs]
    · simp [hab]
  rw [hDsub, hDsub, hDsub, blockDiagMat_mul, blockDiagMat_mul]
  have hzero : blockDiagMat (fun k =>
      (lam k - lam 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      ((lam k - lam 1) • 1) * ((lam k - lam 2) • 1)) = 0 := by
    ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    obtain ⟨⟨b, s⟩, rfl⟩ := blockIdx_bijective'.2 j
    change blockDiagMat _ (blockIdx a r) (blockIdx b s) = 0
    simp only [blockDiagMat_apply]
    split_ifs
    · fin_cases a <;> simp
    · rfl
  rw [hzero, Matrix.mul_zero, Matrix.zero_mul]

/-! ### Lemma 2(c): `U(2)` block reconstruction from equal-block-norm eigenvector -/

/-- Build a `2 × 2` matrix `√3 * [x, α Ω₂ conj(x)]` from a `ℂ²` vector `x` and phase `α`. -/
noncomputable def u2Block (x : Fin 2 → ℂ) (α : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt 3 : ℂ) * x 0, (Real.sqrt 3 : ℂ) * α * (-star (x 1));
     (Real.sqrt 3 : ℂ) * x 1, (Real.sqrt 3 : ℂ) * α * star (x 0)]

theorem u2Block_mem_unitaryGroup {x : Fin 2 → ℂ} {α : ℂ}
    (hx : ∑ r : Fin 2, ‖x r‖ ^ 2 = 1 / 3) (hα : star α * α = 1) :
    u2Block x α ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hsum : star (x 0) * x 0 + star (x 1) * x 1 = (1 / 3 : ℂ) := by
    have h0 : star (x 0) * x 0 = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have h1 : star (x 1) * x 1 = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [h0, h1, ← Complex.ofReal_add]
    have hx' : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 / 3 := by
      simpa [Fin.sum_univ_two] using hx
    rw [hx']
    push_cast
    rfl
  have hsq3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hstar_sq3 : star (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal]
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Matrix.star_apply, u2Block, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Matrix.one_apply, ↓reduceIte, Fin.zero_ne_one, (by decide : (1 : Fin 2) ≠ 0),
      star_mul', star_neg, star_star, hstar_sq3]
  · have hcalc : (Real.sqrt 3 : ℂ) * star (x 0) * ((Real.sqrt 3 : ℂ) * x 0) +
        (Real.sqrt 3 : ℂ) * star (x 1) * ((Real.sqrt 3 : ℂ) * x 1) =
        ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) * (star (x 0) * x 0 + star (x 1) * x 1) := by
      ring
    rw [hcalc, hsq3, hsum]; norm_num
  · ring
  · ring
  · have hcalc : (Real.sqrt 3 : ℂ) * star α * -x 1 * ((Real.sqrt 3 : ℂ) * α * -star (x 1)) +
        (Real.sqrt 3 : ℂ) * star α * x 0 * ((Real.sqrt 3 : ℂ) * α * star (x 0)) =
        ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) * (star α * α) *
          (star (x 0) * x 0 + star (x 1) * x 1) := by
      ring
    rw [hcalc, hsq3, hα, hsum]; norm_num

private theorem K_op_apply_blockIdx (θ : Fin 3 → ℝ) (v : Fin 6 → ℂ) (a : Fin 3) :
    K_op θ v (blockIdx a 0) =
      Complex.exp (Complex.I * (θ a : ℂ)) * (-star (v (blockIdx a 1))) ∧
    K_op θ v (blockIdx a 1) =
      Complex.exp (Complex.I * (θ a : ℂ)) * star (v (blockIdx a 0)) := by
  have hOmega : ∀ r : Fin 2, (Omega *ᵥ star v) (blockIdx a r) =
      ∑ t : Fin 2, Omega2 r t * star (v (blockIdx a t)) := fun r => by
    rw [Matrix.mulVec, dotProduct, sum_fin6_blockIdx, Finset.sum_eq_single a]
    · simp [Omega]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro t _
      simp [Omega, Ne.symm hb]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hPhi : ∀ r : Fin 2, K_op θ v (blockIdx a r) =
      Complex.exp (Complex.I * (θ a : ℂ)) * (Omega *ᵥ star v) (blockIdx a r) := fun r => by
    rw [K_op, Matrix.mulVec, dotProduct, sum_fin6_blockIdx, Finset.sum_eq_single a]
    · simp [phaseDiag, Matrix.one_apply]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro t _
      simp [phaseDiag, Ne.symm hb]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  constructor
  · rw [hPhi 0, hOmega 0, Fin.sum_univ_two]
    simp [Omega2]
  · rw [hPhi 1, hOmega 1, Fin.sum_univ_two]
    simp [Omega2]

/-- Lemma 2(c): A Kramers eigenvector `u` of `T_U(φ, ψ)` whose `2`-blocks and `(U u)`'s
`2`-blocks all have squared norm `1/3` yields an explicit DXZ decomposition of `U`. -/
theorem dxz_of_kramers_equal_block_norms {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) {φ ψ : Fin 3 → ℝ} {lam : ℂ} {u : Fin 6 → ℂ}
    (heig : T_op U φ ψ *ᵥ u = lam • u)
    (hu_blocks : ∀ b : Fin 3, ∑ r : Fin 2, ‖u (blockIdx b r)‖ ^ 2 = 1 / 3)
    (hUu_blocks : ∀ a : Fin 3, ∑ r : Fin 2, ‖(U *ᵥ u) (blockIdx a r)‖ ^ 2 = 1 / 3) :
    DXZDecomp U := by
  have hu_ne : u ≠ 0 := by
    intro h0
    have hb := hu_blocks 0
    simp [h0] at hb
  obtain ⟨_, hlam_star, _⟩ := unitary_eigenvector_props (T_op_mem_unitaryGroup hU φ ψ) heig hu_ne
  let W : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun b =>
    u2Block (fun r => u (blockIdx b r)) (Complex.exp (Complex.I * (φ b : ℂ)))
  let D : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun a =>
    u2Block (fun r => (U *ᵥ u) (blockIdx a r)) (star lam * Complex.exp (Complex.I * (ψ a : ℂ)))
  have hW : ∀ b, W b ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun b => by
    apply u2Block_mem_unitaryGroup (hu_blocks b)
    rw [mul_comm]
    exact exp_I_mul_ofReal_mul_star (φ b)
  have hD : ∀ a, D a ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun a => by
    apply u2Block_mem_unitaryGroup (hUu_blocks a)
    calc
      star (star lam * Complex.exp (Complex.I * (ψ a : ℂ))) *
          (star lam * Complex.exp (Complex.I * (ψ a : ℂ)))
        = (star lam * lam) *
          (Complex.exp (Complex.I * (ψ a : ℂ)) * star (Complex.exp (Complex.I * (ψ a : ℂ)))) := by
          simp only [star_mul', star_star]; ring
      _ = 1 := by rw [hlam_star, exp_I_mul_ofReal_mul_star, mul_one]
  have hUK : U *ᵥ K_op φ u = star lam • K_op ψ (U *ᵥ u) := eigenvector_U_K_op hU heig
  have hEq : U * blockStack W = blockStack D := by
    ext i s
    obtain ⟨⟨a, r⟩, rfl⟩ := blockIdx_bijective'.2 i
    change (U * blockStack W) (blockIdx a r) s = blockStack D (blockIdx a r) s
    rcases fin2_eq_zero_or_one s with rfl | rfl
    · -- Column 0: `blockStack W _ 0 = √3 • u`
      have hcolW : (fun j => blockStack W j 0) = (Real.sqrt 3 : ℂ) • u := by
        ext j
        obtain ⟨⟨b, t⟩, rfl⟩ := blockIdx_bijective'.2 j
        change blockStack W (blockIdx b t) 0 = (Real.sqrt 3 : ℂ) * u (blockIdx b t)
        rcases fin2_eq_zero_or_one t with rfl | rfl <;> simp [W, u2Block]
      have hLHS : (U * blockStack W) (blockIdx a r) 0 =
          (Real.sqrt 3 : ℂ) * (U *ᵥ u) (blockIdx a r) := by
        change (U *ᵥ (fun j => blockStack W j 0)) (blockIdx a r) = _
        rw [hcolW, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [hLHS]
      rcases fin2_eq_zero_or_one r with rfl | rfl <;> simp [D, u2Block]
    · -- Column 1: `blockStack W _ 1 = √3 • K_op φ u`
      have hcolW : (fun j => blockStack W j 1) = (Real.sqrt 3 : ℂ) • K_op φ u := by
        ext j
        obtain ⟨⟨b, t⟩, rfl⟩ := blockIdx_bijective'.2 j
        change blockStack W (blockIdx b t) 1 = (Real.sqrt 3 : ℂ) * K_op φ u (blockIdx b t)
        obtain ⟨hK0, hK1⟩ := K_op_apply_blockIdx φ u b
        rcases fin2_eq_zero_or_one t with rfl | rfl
        · simp only [blockStack_apply, W, u2Block, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, hK0]
          ring
        · simp only [blockStack_apply, W, u2Block, Matrix.of_apply,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, hK1]
          ring
      have hLHS : (U * blockStack W) (blockIdx a r) 1 =
          (Real.sqrt 3 : ℂ) * (star lam * K_op ψ (U *ᵥ u) (blockIdx a r)) := by
        change (U *ᵥ (fun j => blockStack W j 1)) (blockIdx a r) = _
        rw [hcolW, Matrix.mulVec_smul, hUK, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      rw [hLHS]
      obtain ⟨hK0, hK1⟩ := K_op_apply_blockIdx ψ (U *ᵥ u) a
      rcases fin2_eq_zero_or_one r with rfl | rfl
      · simp only [blockStack_apply, D, u2Block, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hK0]
        ring
      · simp only [blockStack_apply, D, u2Block, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hK1]
        ring
  exact dxz_of_blockStack hU W D hW hD hEq

end DxzUnitaryDecomp63
