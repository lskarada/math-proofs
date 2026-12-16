module

public import Stab3Purity.B1KronData
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Stab3Purity.B1

/-! # B1 Kronecker Shard 0: Covering Vertices `[0, 45)` -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_0 : checkCoverVert 0 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_1 : checkCoverVert 1 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_2 : checkCoverVert 2 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_3 : checkCoverVert 3 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_4 : checkCoverVert 4 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_5 : checkCoverVert 5 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_6 : checkCoverVert 6 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_7 : checkCoverVert 7 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_8 : checkCoverVert 8 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_9 : checkCoverVert 9 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_10 : checkCoverVert 10 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_11 : checkCoverVert 11 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_12 : checkCoverVert 12 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_13 : checkCoverVert 13 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_14 : checkCoverVert 14 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_15 : checkCoverVert 15 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_16 : checkCoverVert 16 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_17 : checkCoverVert 17 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_18 : checkCoverVert 18 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_19 : checkCoverVert 19 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_20 : checkCoverVert 20 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_21 : checkCoverVert 21 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_22 : checkCoverVert 22 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_23 : checkCoverVert 23 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_24 : checkCoverVert 24 = true := by rfl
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

lemma checkCoverVert_shard_0 (ci : ℕ) (hlo : 0 ≤ ci) (hhi : ci < 45) :
    checkCoverVert ci = true := by
  have hall : ∀ q : Fin 45, checkCoverVert (0 + q.1) = true := by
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
    · dsimp only [Fin.val_mk]; rw [show 0 + 25 = 25 from rfl]; exact checkCoverVert_25
    · dsimp only [Fin.val_mk]; rw [show 0 + 26 = 26 from rfl]; exact checkCoverVert_26
    · dsimp only [Fin.val_mk]; rw [show 0 + 27 = 27 from rfl]; exact checkCoverVert_27
    · dsimp only [Fin.val_mk]; rw [show 0 + 28 = 28 from rfl]; exact checkCoverVert_28
    · dsimp only [Fin.val_mk]; rw [show 0 + 29 = 29 from rfl]; exact checkCoverVert_29
    · dsimp only [Fin.val_mk]; rw [show 0 + 30 = 30 from rfl]; exact checkCoverVert_30
    · dsimp only [Fin.val_mk]; rw [show 0 + 31 = 31 from rfl]; exact checkCoverVert_31
    · dsimp only [Fin.val_mk]; rw [show 0 + 32 = 32 from rfl]; exact checkCoverVert_32
    · dsimp only [Fin.val_mk]; rw [show 0 + 33 = 33 from rfl]; exact checkCoverVert_33
    · dsimp only [Fin.val_mk]; rw [show 0 + 34 = 34 from rfl]; exact checkCoverVert_34
    · dsimp only [Fin.val_mk]; rw [show 0 + 35 = 35 from rfl]; exact checkCoverVert_35
    · dsimp only [Fin.val_mk]; rw [show 0 + 36 = 36 from rfl]; exact checkCoverVert_36
    · dsimp only [Fin.val_mk]; rw [show 0 + 37 = 37 from rfl]; exact checkCoverVert_37
    · dsimp only [Fin.val_mk]; rw [show 0 + 38 = 38 from rfl]; exact checkCoverVert_38
    · dsimp only [Fin.val_mk]; rw [show 0 + 39 = 39 from rfl]; exact checkCoverVert_39
    · dsimp only [Fin.val_mk]; rw [show 0 + 40 = 40 from rfl]; exact checkCoverVert_40
    · dsimp only [Fin.val_mk]; rw [show 0 + 41 = 41 from rfl]; exact checkCoverVert_41
    · dsimp only [Fin.val_mk]; rw [show 0 + 42 = 42 from rfl]; exact checkCoverVert_42
    · dsimp only [Fin.val_mk]; rw [show 0 + 43 = 43 from rfl]; exact checkCoverVert_43
    · dsimp only [Fin.val_mk]; rw [show 0 + 44 = 44 from rfl]; exact checkCoverVert_44
  have hci : ci = 0 + (ci - 0) := by omega
  rw [hci]; exact hall ⟨ci - 0, by omega⟩

end Stab3Purity.B1
