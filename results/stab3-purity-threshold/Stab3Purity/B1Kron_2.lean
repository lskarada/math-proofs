module

public import Stab3Purity.B1KronData
public import Stab3Purity.B1Kron_1
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Stab3Purity.B1

/-! # B1 Kronecker Shard 2: Covering Vertices `[89, 133)` -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_89 : checkCoverVert 89 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_90 : checkCoverVert 90 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_91 : checkCoverVert 91 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_92 : checkCoverVert 92 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_93 : checkCoverVert 93 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_94 : checkCoverVert 94 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_95 : checkCoverVert 95 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_96 : checkCoverVert 96 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_97 : checkCoverVert 97 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_98 : checkCoverVert 98 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_99 : checkCoverVert 99 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_100 : checkCoverVert 100 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_101 : checkCoverVert 101 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_102 : checkCoverVert 102 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_103 : checkCoverVert 103 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_104 : checkCoverVert 104 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_105 : checkCoverVert 105 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_106 : checkCoverVert 106 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_107 : checkCoverVert 107 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_108 : checkCoverVert 108 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_109 : checkCoverVert 109 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_110 : checkCoverVert 110 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_111 : checkCoverVert 111 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_112 : checkCoverVert 112 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_113 : checkCoverVert 113 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_114 : checkCoverVert 114 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_115 : checkCoverVert 115 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_116 : checkCoverVert 116 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_117 : checkCoverVert 117 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_118 : checkCoverVert 118 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_119 : checkCoverVert 119 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_120 : checkCoverVert 120 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_121 : checkCoverVert 121 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_122 : checkCoverVert 122 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_123 : checkCoverVert 123 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_124 : checkCoverVert 124 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_125 : checkCoverVert 125 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_126 : checkCoverVert 126 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_127 : checkCoverVert 127 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_128 : checkCoverVert 128 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_129 : checkCoverVert 129 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_130 : checkCoverVert 130 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_131 : checkCoverVert 131 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_132 : checkCoverVert 132 = true := by rfl

lemma checkCoverVert_shard_2 (ci : ℕ) (hlo : 89 ≤ ci) (hhi : ci < 133) :
    checkCoverVert ci = true := by
  have hall : ∀ q : Fin 44, checkCoverVert (89 + q.1) = true := by
    intro q; fin_cases q
    · dsimp only [Fin.val_mk]; rw [show 89 + 0 = 89 from rfl]; exact checkCoverVert_89
    · dsimp only [Fin.val_mk]; rw [show 89 + 1 = 90 from rfl]; exact checkCoverVert_90
    · dsimp only [Fin.val_mk]; rw [show 89 + 2 = 91 from rfl]; exact checkCoverVert_91
    · dsimp only [Fin.val_mk]; rw [show 89 + 3 = 92 from rfl]; exact checkCoverVert_92
    · dsimp only [Fin.val_mk]; rw [show 89 + 4 = 93 from rfl]; exact checkCoverVert_93
    · dsimp only [Fin.val_mk]; rw [show 89 + 5 = 94 from rfl]; exact checkCoverVert_94
    · dsimp only [Fin.val_mk]; rw [show 89 + 6 = 95 from rfl]; exact checkCoverVert_95
    · dsimp only [Fin.val_mk]; rw [show 89 + 7 = 96 from rfl]; exact checkCoverVert_96
    · dsimp only [Fin.val_mk]; rw [show 89 + 8 = 97 from rfl]; exact checkCoverVert_97
    · dsimp only [Fin.val_mk]; rw [show 89 + 9 = 98 from rfl]; exact checkCoverVert_98
    · dsimp only [Fin.val_mk]; rw [show 89 + 10 = 99 from rfl]; exact checkCoverVert_99
    · dsimp only [Fin.val_mk]; rw [show 89 + 11 = 100 from rfl]; exact checkCoverVert_100
    · dsimp only [Fin.val_mk]; rw [show 89 + 12 = 101 from rfl]; exact checkCoverVert_101
    · dsimp only [Fin.val_mk]; rw [show 89 + 13 = 102 from rfl]; exact checkCoverVert_102
    · dsimp only [Fin.val_mk]; rw [show 89 + 14 = 103 from rfl]; exact checkCoverVert_103
    · dsimp only [Fin.val_mk]; rw [show 89 + 15 = 104 from rfl]; exact checkCoverVert_104
    · dsimp only [Fin.val_mk]; rw [show 89 + 16 = 105 from rfl]; exact checkCoverVert_105
    · dsimp only [Fin.val_mk]; rw [show 89 + 17 = 106 from rfl]; exact checkCoverVert_106
    · dsimp only [Fin.val_mk]; rw [show 89 + 18 = 107 from rfl]; exact checkCoverVert_107
    · dsimp only [Fin.val_mk]; rw [show 89 + 19 = 108 from rfl]; exact checkCoverVert_108
    · dsimp only [Fin.val_mk]; rw [show 89 + 20 = 109 from rfl]; exact checkCoverVert_109
    · dsimp only [Fin.val_mk]; rw [show 89 + 21 = 110 from rfl]; exact checkCoverVert_110
    · dsimp only [Fin.val_mk]; rw [show 89 + 22 = 111 from rfl]; exact checkCoverVert_111
    · dsimp only [Fin.val_mk]; rw [show 89 + 23 = 112 from rfl]; exact checkCoverVert_112
    · dsimp only [Fin.val_mk]; rw [show 89 + 24 = 113 from rfl]; exact checkCoverVert_113
    · dsimp only [Fin.val_mk]; rw [show 89 + 25 = 114 from rfl]; exact checkCoverVert_114
    · dsimp only [Fin.val_mk]; rw [show 89 + 26 = 115 from rfl]; exact checkCoverVert_115
    · dsimp only [Fin.val_mk]; rw [show 89 + 27 = 116 from rfl]; exact checkCoverVert_116
    · dsimp only [Fin.val_mk]; rw [show 89 + 28 = 117 from rfl]; exact checkCoverVert_117
    · dsimp only [Fin.val_mk]; rw [show 89 + 29 = 118 from rfl]; exact checkCoverVert_118
    · dsimp only [Fin.val_mk]; rw [show 89 + 30 = 119 from rfl]; exact checkCoverVert_119
    · dsimp only [Fin.val_mk]; rw [show 89 + 31 = 120 from rfl]; exact checkCoverVert_120
    · dsimp only [Fin.val_mk]; rw [show 89 + 32 = 121 from rfl]; exact checkCoverVert_121
    · dsimp only [Fin.val_mk]; rw [show 89 + 33 = 122 from rfl]; exact checkCoverVert_122
    · dsimp only [Fin.val_mk]; rw [show 89 + 34 = 123 from rfl]; exact checkCoverVert_123
    · dsimp only [Fin.val_mk]; rw [show 89 + 35 = 124 from rfl]; exact checkCoverVert_124
    · dsimp only [Fin.val_mk]; rw [show 89 + 36 = 125 from rfl]; exact checkCoverVert_125
    · dsimp only [Fin.val_mk]; rw [show 89 + 37 = 126 from rfl]; exact checkCoverVert_126
    · dsimp only [Fin.val_mk]; rw [show 89 + 38 = 127 from rfl]; exact checkCoverVert_127
    · dsimp only [Fin.val_mk]; rw [show 89 + 39 = 128 from rfl]; exact checkCoverVert_128
    · dsimp only [Fin.val_mk]; rw [show 89 + 40 = 129 from rfl]; exact checkCoverVert_129
    · dsimp only [Fin.val_mk]; rw [show 89 + 41 = 130 from rfl]; exact checkCoverVert_130
    · dsimp only [Fin.val_mk]; rw [show 89 + 42 = 131 from rfl]; exact checkCoverVert_131
    · dsimp only [Fin.val_mk]; rw [show 89 + 43 = 132 from rfl]; exact checkCoverVert_132
  have hci : ci = 89 + (ci - 89) := by omega
  rw [hci]; exact hall ⟨ci - 89, by omega⟩

end Stab3Purity.B1
