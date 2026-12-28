module

public import Stab3Purity.B0Cover000
public import Stab3Purity.B0Cover006
public import Stab3Purity.B0Cover012
public import Stab3Purity.B0Cover018
public import Stab3Purity.B0Cover024
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Stab3Purity.B0

/-! # B0 Kronecker Shard 0: Covering Vertices `[0, 25)` -/

lemma checkCoverVert_shard_0 (ci : ℕ) (hlo : 0 ≤ ci) (hhi : ci < 25) :
    checkCoverVert ci = true := by
  have hall : ∀ q : Fin 25, checkCoverVert (0 + q.1) = true := by
    intro q; fin_cases q
    · dsimp only [Fin.val_mk]; rw [show 0 + 0 = 0 from rfl]; exact checkCoverVert_0
    · dsimp only [Fin.val_mk]; rw [show 0 + 1 = 1 from rfl]; exact checkCoverVert_1
    · dsimp only [Fin.val_mk]; rw [show 0 + 2 = 2 from rfl]; exact checkCoverVert_2
    · dsimp only [Fin.val_mk]; rw [show 0 + 3 = 3 from rfl]; exact checkCoverVert_3
    · dsimp only [Fin.val_mk]; rw [show 0 + 4 = 4 from rfl]; exact checkCoverVert_4
    · dsimp only [Fin.val_mk]; rw [show 0 + 5 = 5 from rfl]; exact checkCoverVert_5
    · dsimp only [Fin.val_mk]; rw [show 0 + 6 = 6 from rfl]; exact checkCoverVert_6
    · dsimp only [Fin.val_mk]; rw [show 0 + 7 = 7 from rfl]; exact checkCoverVert_7
    · dsimp only [Fin.val_mk]; rw [show 0 + 8 = 8 from rfl]; exact checkCoverVert_8
    · dsimp only [Fin.val_mk]; rw [show 0 + 9 = 9 from rfl]; exact checkCoverVert_9
    · dsimp only [Fin.val_mk]; rw [show 0 + 10 = 10 from rfl]; exact checkCoverVert_10
    · dsimp only [Fin.val_mk]; rw [show 0 + 11 = 11 from rfl]; exact checkCoverVert_11
    · dsimp only [Fin.val_mk]; rw [show 0 + 12 = 12 from rfl]; exact checkCoverVert_12
    · dsimp only [Fin.val_mk]; rw [show 0 + 13 = 13 from rfl]; exact checkCoverVert_13
    · dsimp only [Fin.val_mk]; rw [show 0 + 14 = 14 from rfl]; exact checkCoverVert_14
    · dsimp only [Fin.val_mk]; rw [show 0 + 15 = 15 from rfl]; exact checkCoverVert_15
    · dsimp only [Fin.val_mk]; rw [show 0 + 16 = 16 from rfl]; exact checkCoverVert_16
    · dsimp only [Fin.val_mk]; rw [show 0 + 17 = 17 from rfl]; exact checkCoverVert_17
    · dsimp only [Fin.val_mk]; rw [show 0 + 18 = 18 from rfl]; exact checkCoverVert_18
    · dsimp only [Fin.val_mk]; rw [show 0 + 19 = 19 from rfl]; exact checkCoverVert_19
    · dsimp only [Fin.val_mk]; rw [show 0 + 20 = 20 from rfl]; exact checkCoverVert_20
    · dsimp only [Fin.val_mk]; rw [show 0 + 21 = 21 from rfl]; exact checkCoverVert_21
    · dsimp only [Fin.val_mk]; rw [show 0 + 22 = 22 from rfl]; exact checkCoverVert_22
    · dsimp only [Fin.val_mk]; rw [show 0 + 23 = 23 from rfl]; exact checkCoverVert_23
    · dsimp only [Fin.val_mk]; rw [show 0 + 24 = 24 from rfl]; exact checkCoverVert_24
  have hci : ci = 0 + (ci - 0) := by omega
  rw [hci]; exact hall ⟨ci - 0, by omega⟩

end Stab3Purity.B0
