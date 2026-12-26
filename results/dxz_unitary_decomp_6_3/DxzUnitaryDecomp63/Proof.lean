module

public import DxzUnitaryDecomp63.Defs
import DxzUnitaryDecomp63.HellmannFeynman
import DxzUnitaryDecomp63.Density

@[expose] public section

namespace DxzUnitaryDecomp63

open Topology

private theorem isClosed_isBlockDiag2 :
    IsClosed {M : Matrix (Fin 6) (Fin 6) ℂ | IsBlockDiag2 M} := by
  have hEq : {M : Matrix (Fin 6) (Fin 6) ℂ | IsBlockDiag2 M} =
      ⋂ (a : Fin 3) (b : Fin 3) (r : Fin 2) (s : Fin 2) (_ : a ≠ b),
        {M : Matrix (Fin 6) (Fin 6) ℂ | M (blockIdx a r) (blockIdx b s) = 0} := by
    ext M; simp [IsBlockDiag2]
  rw [hEq]
  refine isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun r => isClosed_iInter fun s => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_apply (blockIdx b s)).comp (continuous_apply (blockIdx a r)))
    continuous_const

private theorem isClosed_isBlockBistochastic2 :
    IsClosed {X : Matrix (Fin 6) (Fin 6) ℂ | IsBlockBistochastic2 X} := by
  have hRow : IsClosed {X : Matrix (Fin 6) (Fin 6) ℂ |
      ∀ (a : Fin 3) (r s : Fin 2),
        ∑ b : Fin 3, X (blockIdx a r) (blockIdx b s) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r s} := by
    have hEq : {X : Matrix (Fin 6) (Fin 6) ℂ |
        ∀ (a : Fin 3) (r s : Fin 2),
          ∑ b : Fin 3, X (blockIdx a r) (blockIdx b s) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r s} =
        ⋂ (a : Fin 3) (r : Fin 2) (s : Fin 2),
          {X : Matrix (Fin 6) (Fin 6) ℂ |
            ∑ b : Fin 3, X (blockIdx a r) (blockIdx b s) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r s} := by
      ext X; simp
    rw [hEq]
    refine isClosed_iInter fun a => isClosed_iInter fun r => isClosed_iInter fun s => ?_
    have hcont : Continuous (fun X : Matrix (Fin 6) (Fin 6) ℂ =>
        ∑ b : Fin 3, X (blockIdx a r) (blockIdx b s)) := by fun_prop
    exact isClosed_eq hcont continuous_const
  have hCol : IsClosed {X : Matrix (Fin 6) (Fin 6) ℂ |
      ∀ (b : Fin 3) (r s : Fin 2),
        ∑ a : Fin 3, X (blockIdx a r) (blockIdx b s) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r s} := by
    have hEq : {X : Matrix (Fin 6) (Fin 6) ℂ |
        ∀ (b : Fin 3) (r s : Fin 2),
          ∑ a : Fin 3, X (blockIdx a r) (blockIdx b s) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r s} =
        ⋂ (b : Fin 3) (r : Fin 2) (s : Fin 2),
          {X : Matrix (Fin 6) (Fin 6) ℂ |
            ∑ a : Fin 3, X (blockIdx a r) (blockIdx b s) = (1 : Matrix (Fin 2) (Fin 2) ℂ) r s} := by
      ext X; simp
    rw [hEq]
    refine isClosed_iInter fun b => isClosed_iInter fun r => isClosed_iInter fun s => ?_
    have hcont : Continuous (fun X : Matrix (Fin 6) (Fin 6) ℂ =>
        ∑ a : Fin 3, X (blockIdx a r) (blockIdx b s)) := by fun_prop
    exact isClosed_eq hcont continuous_const
  exact hRow.inter hCol

theorem dxz_unitary_decomp_6_3_impl
    (U : Matrix (Fin 6) (Fin 6) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) :
    ∃ D X Z : Matrix (Fin 6) (Fin 6) ℂ,
      D ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      X ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      Z ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      IsBlockDiag2 D ∧
      IsBlockDiag2 Z ∧
      IsBlockBistochastic2 X ∧
      U = D * X * Z := by
  let K : Set (Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ) :=
    {t | t.1 ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
         t.2.1 ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
         t.2.2 ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
         IsBlockDiag2 t.1 ∧
         IsBlockDiag2 t.2.2 ∧
         IsBlockBistochastic2 t.2.1}
  have hU3_compact : IsCompact
      ((Matrix.unitaryGroup (Fin 6) ℂ : Set (Matrix (Fin 6) (Fin 6) ℂ)) ×ˢ
        ((Matrix.unitaryGroup (Fin 6) ℂ : Set (Matrix (Fin 6) (Fin 6) ℂ)) ×ˢ
          (Matrix.unitaryGroup (Fin 6) ℂ : Set (Matrix (Fin 6) (Fin 6) ℂ)))) :=
    isCompact_unitaryGroup6.prod (isCompact_unitaryGroup6.prod isCompact_unitaryGroup6)
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {t : Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ |
        t.1 ∈ Matrix.unitaryGroup (Fin 6) ℂ} :=
      isClosed_unitaryGroup6.preimage continuous_fst
    have h2 : IsClosed {t : Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ |
        t.2.1 ∈ Matrix.unitaryGroup (Fin 6) ℂ} :=
      isClosed_unitaryGroup6.preimage (continuous_fst.comp continuous_snd)
    have h3 : IsClosed {t : Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ |
        t.2.2 ∈ Matrix.unitaryGroup (Fin 6) ℂ} :=
      isClosed_unitaryGroup6.preimage (continuous_snd.comp continuous_snd)
    have h4 : IsClosed {t : Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ |
        IsBlockDiag2 t.1} :=
      isClosed_isBlockDiag2.preimage continuous_fst
    have h5 : IsClosed {t : Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ |
        IsBlockDiag2 t.2.2} :=
      isClosed_isBlockDiag2.preimage (continuous_snd.comp continuous_snd)
    have h6 : IsClosed {t : Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ |
        IsBlockBistochastic2 t.2.1} :=
      isClosed_isBlockBistochastic2.preimage (continuous_fst.comp continuous_snd)
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  have hK_compact : IsCompact K :=
    hU3_compact.of_isClosed_subset hK_closed fun t ht => ⟨ht.1, ht.2.1, ht.2.2.1⟩
  let mul3 :
      Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ →
      Matrix (Fin 6) (Fin 6) ℂ :=
    fun t => t.1 * t.2.1 * t.2.2
  have hmul3_cont : Continuous mul3 := by
    change Continuous (fun t i j => mul3 t i j)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have h : (fun t : Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ × Matrix (Fin 6) (Fin 6) ℂ =>
        mul3 t i j) =
        fun t => ∑ k : Fin 6, (∑ l : Fin 6, t.1 i l * t.2.1 l k) * t.2.2 k j := by
      funext t; simp [mul3, Matrix.mul_apply]
    rw [h]
    fun_prop
  have himg_closed : IsClosed (mul3 '' K) := (hK_compact.image hmul3_cont).isClosed
  have hsub : {V : Matrix (Fin 6) (Fin 6) ℂ |
      V ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧ IsNonDegen V} ⊆ mul3 '' K := by
    intro V hV
    obtain ⟨D, X, Z, hD, hX, hZ, hDd, hZd, hXb, hEq⟩ := dxz_of_isNonDegen hV.1 hV.2
    exact ⟨(D, X, Z), ⟨hD, hX, hZ, hDd, hZd, hXb⟩, hEq.symm⟩
  have hcl_sub : closure {V : Matrix (Fin 6) (Fin 6) ℂ |
      V ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧ IsNonDegen V} ⊆ mul3 '' K :=
    closure_minimal hsub himg_closed
  have hU_mem : U ∈ mul3 '' K := hcl_sub (isNonDegen_dense_in_unitaryGroup U hU)
  obtain ⟨⟨D, X, Z⟩, hDXZ, hEq⟩ := hU_mem
  exact ⟨D, X, Z, hDXZ.1, hDXZ.2.1, hDXZ.2.2.1,
    hDXZ.2.2.2.1, hDXZ.2.2.2.2.1, hDXZ.2.2.2.2.2, hEq.symm⟩

end DxzUnitaryDecomp63
