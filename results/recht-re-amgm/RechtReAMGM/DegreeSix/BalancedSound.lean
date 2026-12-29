module

public import RechtReAMGM.DegreeSix.Balanced
public import RechtReAMGM.DegreeSix.KroneckerSound

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core.Box

private theorem decode_eval (h : ℕ) (p : ZPoly) (hs : sumAbs p < h) :
    decode h p.length (ZPoly.eval p (Int.ofNat (Nat.mul 2 h))) = p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change a.natAbs + sumAbs p < h at hs
    have ht : sumAbs p < h := by omega
    let b : ℤ := ((2 * h : ℕ) : ℤ)
    let q := ZPoly.eval p b
    have lo : 0 ≤ a + (h : ℤ) := by omega
    have hi : a + (h : ℤ) < b := by unfold b; omega
    have step : (a + b * q + h) / b = q ∧ (a + b * q + h) % b = a + h :=
      (Int.ediv_emod_unique (lt_of_le_of_lt lo hi)).mpr
        ⟨Int.add_right_comm a h (b * q), lo, hi⟩
    change ((a + b * q + h) % b - h) :: decode h p.length ((a + b * q + h) / b) = a :: p
    rw [step.2, add_sub_cancel_right, step.1]
    exact congrArg (List.cons a) (ih ht)

/-- With the exact length, decoding recovers even the trailing zero coefficients. -/
theorem decode_sound {h k : ℕ} {p : ZPoly} {x : Rep}
    (hg : Good (Nat.mul 2 h) p x) (hb : x.2 < h) (hl : p.length = k) :
    decode h k x.1 = p := by
  rw [← hl, ← hg.1]
  exact decode_eval h p (lt_of_le_of_lt hg.2 hb)

end RechtReAMGM.DegreeSix.Core.Box
