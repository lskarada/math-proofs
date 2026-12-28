module

public import Stab3Purity.B1Cover045
public import Stab3Purity.B1Cover051
public import Stab3Purity.B1Cover057
public import Stab3Purity.B1Cover063
public import Stab3Purity.B1Cover069
public import Stab3Purity.B1Cover075
public import Stab3Purity.B1Cover081
public import Stab3Purity.B1Cover087
public import Stab3Purity.B1Kron_0
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Stab3Purity.B1

/-! # B1 Kronecker Shard 1: Covering Vertices `[45, 89)` -/

lemma checkCoverVert_shard_1 (ci : ℕ) (hlo : 45 ≤ ci) (hhi : ci < 89) :
    checkCoverVert ci = true := by
  have hall : ∀ q : Fin 44, checkCoverVert (45 + q.1) = true := by
    intro q; fin_cases q
    · dsimp only [Fin.val_mk]; rw [show 45 + 0 = 45 from rfl]; exact checkCoverVert_45
    · dsimp only [Fin.val_mk]; rw [show 45 + 1 = 46 from rfl]; exact checkCoverVert_46
    · dsimp only [Fin.val_mk]; rw [show 45 + 2 = 47 from rfl]; exact checkCoverVert_47
    · dsimp only [Fin.val_mk]; rw [show 45 + 3 = 48 from rfl]; exact checkCoverVert_48
    · dsimp only [Fin.val_mk]; rw [show 45 + 4 = 49 from rfl]; exact checkCoverVert_49
    · dsimp only [Fin.val_mk]; rw [show 45 + 5 = 50 from rfl]; exact checkCoverVert_50
    · dsimp only [Fin.val_mk]; rw [show 45 + 6 = 51 from rfl]; exact checkCoverVert_51
    · dsimp only [Fin.val_mk]; rw [show 45 + 7 = 52 from rfl]; exact checkCoverVert_52
    · dsimp only [Fin.val_mk]; rw [show 45 + 8 = 53 from rfl]; exact checkCoverVert_53
    · dsimp only [Fin.val_mk]; rw [show 45 + 9 = 54 from rfl]; exact checkCoverVert_54
    · dsimp only [Fin.val_mk]; rw [show 45 + 10 = 55 from rfl]; exact checkCoverVert_55
    · dsimp only [Fin.val_mk]; rw [show 45 + 11 = 56 from rfl]; exact checkCoverVert_56
    · dsimp only [Fin.val_mk]; rw [show 45 + 12 = 57 from rfl]; exact checkCoverVert_57
    · dsimp only [Fin.val_mk]; rw [show 45 + 13 = 58 from rfl]; exact checkCoverVert_58
    · dsimp only [Fin.val_mk]; rw [show 45 + 14 = 59 from rfl]; exact checkCoverVert_59
    · dsimp only [Fin.val_mk]; rw [show 45 + 15 = 60 from rfl]; exact checkCoverVert_60
    · dsimp only [Fin.val_mk]; rw [show 45 + 16 = 61 from rfl]; exact checkCoverVert_61
    · dsimp only [Fin.val_mk]; rw [show 45 + 17 = 62 from rfl]; exact checkCoverVert_62
    · dsimp only [Fin.val_mk]; rw [show 45 + 18 = 63 from rfl]; exact checkCoverVert_63
    · dsimp only [Fin.val_mk]; rw [show 45 + 19 = 64 from rfl]; exact checkCoverVert_64
    · dsimp only [Fin.val_mk]; rw [show 45 + 20 = 65 from rfl]; exact checkCoverVert_65
    · dsimp only [Fin.val_mk]; rw [show 45 + 21 = 66 from rfl]; exact checkCoverVert_66
    · dsimp only [Fin.val_mk]; rw [show 45 + 22 = 67 from rfl]; exact checkCoverVert_67
    · dsimp only [Fin.val_mk]; rw [show 45 + 23 = 68 from rfl]; exact checkCoverVert_68
    · dsimp only [Fin.val_mk]; rw [show 45 + 24 = 69 from rfl]; exact checkCoverVert_69
    · dsimp only [Fin.val_mk]; rw [show 45 + 25 = 70 from rfl]; exact checkCoverVert_70
    · dsimp only [Fin.val_mk]; rw [show 45 + 26 = 71 from rfl]; exact checkCoverVert_71
    · dsimp only [Fin.val_mk]; rw [show 45 + 27 = 72 from rfl]; exact checkCoverVert_72
    · dsimp only [Fin.val_mk]; rw [show 45 + 28 = 73 from rfl]; exact checkCoverVert_73
    · dsimp only [Fin.val_mk]; rw [show 45 + 29 = 74 from rfl]; exact checkCoverVert_74
    · dsimp only [Fin.val_mk]; rw [show 45 + 30 = 75 from rfl]; exact checkCoverVert_75
    · dsimp only [Fin.val_mk]; rw [show 45 + 31 = 76 from rfl]; exact checkCoverVert_76
    · dsimp only [Fin.val_mk]; rw [show 45 + 32 = 77 from rfl]; exact checkCoverVert_77
    · dsimp only [Fin.val_mk]; rw [show 45 + 33 = 78 from rfl]; exact checkCoverVert_78
    · dsimp only [Fin.val_mk]; rw [show 45 + 34 = 79 from rfl]; exact checkCoverVert_79
    · dsimp only [Fin.val_mk]; rw [show 45 + 35 = 80 from rfl]; exact checkCoverVert_80
    · dsimp only [Fin.val_mk]; rw [show 45 + 36 = 81 from rfl]; exact checkCoverVert_81
    · dsimp only [Fin.val_mk]; rw [show 45 + 37 = 82 from rfl]; exact checkCoverVert_82
    · dsimp only [Fin.val_mk]; rw [show 45 + 38 = 83 from rfl]; exact checkCoverVert_83
    · dsimp only [Fin.val_mk]; rw [show 45 + 39 = 84 from rfl]; exact checkCoverVert_84
    · dsimp only [Fin.val_mk]; rw [show 45 + 40 = 85 from rfl]; exact checkCoverVert_85
    · dsimp only [Fin.val_mk]; rw [show 45 + 41 = 86 from rfl]; exact checkCoverVert_86
    · dsimp only [Fin.val_mk]; rw [show 45 + 42 = 87 from rfl]; exact checkCoverVert_87
    · dsimp only [Fin.val_mk]; rw [show 45 + 43 = 88 from rfl]; exact checkCoverVert_88
  have hci : ci = 45 + (ci - 45) := by omega
  rw [hci]; exact hall ⟨ci - 45, by omega⟩

end Stab3Purity.B1
