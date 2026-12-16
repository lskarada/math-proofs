module

public import Stab3Purity.B1KronData
public import Stab3Purity.B1Kron_2
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Stab3Purity.B1

/-! # B1 Kronecker Shard 3: Covering Vertices `[133, 176)` -/

set_option maxHeartbeats 1600000 in lemma checkCoverVert_133 : checkCoverVert 133 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_134 : checkCoverVert 134 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_135 : checkCoverVert 135 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_136 : checkCoverVert 136 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_137 : checkCoverVert 137 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_138 : checkCoverVert 138 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_139 : checkCoverVert 139 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_140 : checkCoverVert 140 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_141 : checkCoverVert 141 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_142 : checkCoverVert 142 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_143 : checkCoverVert 143 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_144 : checkCoverVert 144 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_145 : checkCoverVert 145 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_146 : checkCoverVert 146 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_147 : checkCoverVert 147 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_148 : checkCoverVert 148 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_149 : checkCoverVert 149 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_150 : checkCoverVert 150 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_151 : checkCoverVert 151 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_152 : checkCoverVert 152 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_153 : checkCoverVert 153 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_154 : checkCoverVert 154 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_155 : checkCoverVert 155 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_156 : checkCoverVert 156 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_157 : checkCoverVert 157 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_158 : checkCoverVert 158 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_159 : checkCoverVert 159 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_160 : checkCoverVert 160 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_161 : checkCoverVert 161 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_162 : checkCoverVert 162 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_163 : checkCoverVert 163 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_164 : checkCoverVert 164 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_165 : checkCoverVert 165 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_166 : checkCoverVert 166 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_167 : checkCoverVert 167 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_168 : checkCoverVert 168 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_169 : checkCoverVert 169 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_170 : checkCoverVert 170 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_171 : checkCoverVert 171 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_172 : checkCoverVert 172 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_173 : checkCoverVert 173 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_174 : checkCoverVert 174 = true := by rfl
set_option maxHeartbeats 1600000 in lemma checkCoverVert_175 : checkCoverVert 175 = true := by rfl

lemma checkCoverVert_shard_3 (ci : ℕ) (hlo : 133 ≤ ci) (hhi : ci < 176) :
    checkCoverVert ci = true := by
  have hall : ∀ q : Fin 43, checkCoverVert (133 + q.1) = true := by
    intro q; fin_cases q
    · dsimp only [Fin.val_mk]; rw [show 133 + 0 = 133 from rfl]; exact checkCoverVert_133
    · dsimp only [Fin.val_mk]; rw [show 133 + 1 = 134 from rfl]; exact checkCoverVert_134
    · dsimp only [Fin.val_mk]; rw [show 133 + 2 = 135 from rfl]; exact checkCoverVert_135
    · dsimp only [Fin.val_mk]; rw [show 133 + 3 = 136 from rfl]; exact checkCoverVert_136
    · dsimp only [Fin.val_mk]; rw [show 133 + 4 = 137 from rfl]; exact checkCoverVert_137
    · dsimp only [Fin.val_mk]; rw [show 133 + 5 = 138 from rfl]; exact checkCoverVert_138
    · dsimp only [Fin.val_mk]; rw [show 133 + 6 = 139 from rfl]; exact checkCoverVert_139
    · dsimp only [Fin.val_mk]; rw [show 133 + 7 = 140 from rfl]; exact checkCoverVert_140
    · dsimp only [Fin.val_mk]; rw [show 133 + 8 = 141 from rfl]; exact checkCoverVert_141
    · dsimp only [Fin.val_mk]; rw [show 133 + 9 = 142 from rfl]; exact checkCoverVert_142
    · dsimp only [Fin.val_mk]; rw [show 133 + 10 = 143 from rfl]; exact checkCoverVert_143
    · dsimp only [Fin.val_mk]; rw [show 133 + 11 = 144 from rfl]; exact checkCoverVert_144
    · dsimp only [Fin.val_mk]; rw [show 133 + 12 = 145 from rfl]; exact checkCoverVert_145
    · dsimp only [Fin.val_mk]; rw [show 133 + 13 = 146 from rfl]; exact checkCoverVert_146
    · dsimp only [Fin.val_mk]; rw [show 133 + 14 = 147 from rfl]; exact checkCoverVert_147
    · dsimp only [Fin.val_mk]; rw [show 133 + 15 = 148 from rfl]; exact checkCoverVert_148
    · dsimp only [Fin.val_mk]; rw [show 133 + 16 = 149 from rfl]; exact checkCoverVert_149
    · dsimp only [Fin.val_mk]; rw [show 133 + 17 = 150 from rfl]; exact checkCoverVert_150
    · dsimp only [Fin.val_mk]; rw [show 133 + 18 = 151 from rfl]; exact checkCoverVert_151
    · dsimp only [Fin.val_mk]; rw [show 133 + 19 = 152 from rfl]; exact checkCoverVert_152
    · dsimp only [Fin.val_mk]; rw [show 133 + 20 = 153 from rfl]; exact checkCoverVert_153
    · dsimp only [Fin.val_mk]; rw [show 133 + 21 = 154 from rfl]; exact checkCoverVert_154
    · dsimp only [Fin.val_mk]; rw [show 133 + 22 = 155 from rfl]; exact checkCoverVert_155
    · dsimp only [Fin.val_mk]; rw [show 133 + 23 = 156 from rfl]; exact checkCoverVert_156
    · dsimp only [Fin.val_mk]; rw [show 133 + 24 = 157 from rfl]; exact checkCoverVert_157
    · dsimp only [Fin.val_mk]; rw [show 133 + 25 = 158 from rfl]; exact checkCoverVert_158
    · dsimp only [Fin.val_mk]; rw [show 133 + 26 = 159 from rfl]; exact checkCoverVert_159
    · dsimp only [Fin.val_mk]; rw [show 133 + 27 = 160 from rfl]; exact checkCoverVert_160
    · dsimp only [Fin.val_mk]; rw [show 133 + 28 = 161 from rfl]; exact checkCoverVert_161
    · dsimp only [Fin.val_mk]; rw [show 133 + 29 = 162 from rfl]; exact checkCoverVert_162
    · dsimp only [Fin.val_mk]; rw [show 133 + 30 = 163 from rfl]; exact checkCoverVert_163
    · dsimp only [Fin.val_mk]; rw [show 133 + 31 = 164 from rfl]; exact checkCoverVert_164
    · dsimp only [Fin.val_mk]; rw [show 133 + 32 = 165 from rfl]; exact checkCoverVert_165
    · dsimp only [Fin.val_mk]; rw [show 133 + 33 = 166 from rfl]; exact checkCoverVert_166
    · dsimp only [Fin.val_mk]; rw [show 133 + 34 = 167 from rfl]; exact checkCoverVert_167
    · dsimp only [Fin.val_mk]; rw [show 133 + 35 = 168 from rfl]; exact checkCoverVert_168
    · dsimp only [Fin.val_mk]; rw [show 133 + 36 = 169 from rfl]; exact checkCoverVert_169
    · dsimp only [Fin.val_mk]; rw [show 133 + 37 = 170 from rfl]; exact checkCoverVert_170
    · dsimp only [Fin.val_mk]; rw [show 133 + 38 = 171 from rfl]; exact checkCoverVert_171
    · dsimp only [Fin.val_mk]; rw [show 133 + 39 = 172 from rfl]; exact checkCoverVert_172
    · dsimp only [Fin.val_mk]; rw [show 133 + 40 = 173 from rfl]; exact checkCoverVert_173
    · dsimp only [Fin.val_mk]; rw [show 133 + 41 = 174 from rfl]; exact checkCoverVert_174
    · dsimp only [Fin.val_mk]; rw [show 133 + 42 = 175 from rfl]; exact checkCoverVert_175
  have hci : ci = 133 + (ci - 133) := by omega
  rw [hci]; exact hall ⟨ci - 133, by omega⟩

end Stab3Purity.B1
