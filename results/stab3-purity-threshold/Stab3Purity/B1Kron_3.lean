module

public import Stab3Purity.B1Cover133
public import Stab3Purity.B1Cover139
public import Stab3Purity.B1Cover145
public import Stab3Purity.B1Cover151
public import Stab3Purity.B1Cover157
public import Stab3Purity.B1Cover163
public import Stab3Purity.B1Cover169
public import Stab3Purity.B1Cover175
public import Stab3Purity.B1Kron_2
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Stab3Purity.B1

/-! # B1 Kronecker Shard 3: Covering Vertices `[133, 176)` -/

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
