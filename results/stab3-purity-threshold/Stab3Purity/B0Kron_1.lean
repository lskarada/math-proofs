module

public import Stab3Purity.B0KronData
public import Stab3Purity.B0Kron_0
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Stab3Purity.B0

/-! # B0 Kronecker Shard 1: Covering Vertices `[25, 49)` -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_25 : checkCoverVert 25 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_26 : checkCoverVert 26 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_27 : checkCoverVert 27 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_28 : checkCoverVert 28 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_29 : checkCoverVert 29 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_30 : checkCoverVert 30 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_31 : checkCoverVert 31 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_32 : checkCoverVert 32 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_33 : checkCoverVert 33 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_34 : checkCoverVert 34 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_35 : checkCoverVert 35 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_36 : checkCoverVert 36 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_37 : checkCoverVert 37 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_38 : checkCoverVert 38 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_39 : checkCoverVert 39 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_40 : checkCoverVert 40 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_41 : checkCoverVert 41 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_42 : checkCoverVert 42 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_43 : checkCoverVert 43 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_44 : checkCoverVert 44 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_45 : checkCoverVert 45 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_46 : checkCoverVert 46 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_47 : checkCoverVert 47 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_48 : checkCoverVert 48 = true := by rfl

lemma checkCoverVert_shard_1 (ci : ℕ) (hlo : 25 ≤ ci) (hhi : ci < 49) :
    checkCoverVert ci = true := by
  have hall : ∀ q : Fin 24, checkCoverVert (25 + q.1) = true := by
    intro q; fin_cases q
    · dsimp only [Fin.val_mk]; rw [show 25 + 0 = 25 from rfl]; exact checkCoverVert_25
    · dsimp only [Fin.val_mk]; rw [show 25 + 1 = 26 from rfl]; exact checkCoverVert_26
    · dsimp only [Fin.val_mk]; rw [show 25 + 2 = 27 from rfl]; exact checkCoverVert_27
    · dsimp only [Fin.val_mk]; rw [show 25 + 3 = 28 from rfl]; exact checkCoverVert_28
    · dsimp only [Fin.val_mk]; rw [show 25 + 4 = 29 from rfl]; exact checkCoverVert_29
    · dsimp only [Fin.val_mk]; rw [show 25 + 5 = 30 from rfl]; exact checkCoverVert_30
    · dsimp only [Fin.val_mk]; rw [show 25 + 6 = 31 from rfl]; exact checkCoverVert_31
    · dsimp only [Fin.val_mk]; rw [show 25 + 7 = 32 from rfl]; exact checkCoverVert_32
    · dsimp only [Fin.val_mk]; rw [show 25 + 8 = 33 from rfl]; exact checkCoverVert_33
    · dsimp only [Fin.val_mk]; rw [show 25 + 9 = 34 from rfl]; exact checkCoverVert_34
    · dsimp only [Fin.val_mk]; rw [show 25 + 10 = 35 from rfl]; exact checkCoverVert_35
    · dsimp only [Fin.val_mk]; rw [show 25 + 11 = 36 from rfl]; exact checkCoverVert_36
    · dsimp only [Fin.val_mk]; rw [show 25 + 12 = 37 from rfl]; exact checkCoverVert_37
    · dsimp only [Fin.val_mk]; rw [show 25 + 13 = 38 from rfl]; exact checkCoverVert_38
    · dsimp only [Fin.val_mk]; rw [show 25 + 14 = 39 from rfl]; exact checkCoverVert_39
    · dsimp only [Fin.val_mk]; rw [show 25 + 15 = 40 from rfl]; exact checkCoverVert_40
    · dsimp only [Fin.val_mk]; rw [show 25 + 16 = 41 from rfl]; exact checkCoverVert_41
    · dsimp only [Fin.val_mk]; rw [show 25 + 17 = 42 from rfl]; exact checkCoverVert_42
    · dsimp only [Fin.val_mk]; rw [show 25 + 18 = 43 from rfl]; exact checkCoverVert_43
    · dsimp only [Fin.val_mk]; rw [show 25 + 19 = 44 from rfl]; exact checkCoverVert_44
    · dsimp only [Fin.val_mk]; rw [show 25 + 20 = 45 from rfl]; exact checkCoverVert_45
    · dsimp only [Fin.val_mk]; rw [show 25 + 21 = 46 from rfl]; exact checkCoverVert_46
    · dsimp only [Fin.val_mk]; rw [show 25 + 22 = 47 from rfl]; exact checkCoverVert_47
    · dsimp only [Fin.val_mk]; rw [show 25 + 23 = 48 from rfl]; exact checkCoverVert_48
  have hci : ci = 25 + (ci - 25) := by omega
  rw [hci]; exact hall ⟨ci - 25, by omega⟩

end Stab3Purity.B0
