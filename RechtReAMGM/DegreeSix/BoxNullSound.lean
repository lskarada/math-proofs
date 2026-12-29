module

public import RechtReAMGM.DegreeSix.BoxNull
public import RechtReAMGM.DegreeSix.KroneckerSound

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core.Box

private theorem good_dotZ (b : Nat) (r y : List ZPoly) :
    Good b (Core.dotZ r y) (dotZ b r y) := by
  induction r generalizing y with
  | nil => cases y <;> exact good_zero b
  | cons p r ih =>
    cases y with
    | nil => exact good_zero b
    | cons q y => exact ((good_ofPoly b p).mul (good_ofPoly b q)).add (ih y)

private theorem isZero_of_eqv_nil {p : ZPoly} (h : ZPoly.eqv p [] = true) :
    ZPoly.isZero p = true := by
  cases p <;> exact h

/-- A successful bounded check certifies the original polynomial kernel condition. -/
theorem ker_sound {b k : Nat} {M : PMat} {y : List ZPoly}
    (hv : ker b k M y = true) : kerCheck k M y = true := by
  simp only [ker, kerCheck, Bool.and_eq_true, List.all_eq_true, and_assoc] at hv ⊢
  refine ⟨hv.1, hv.2.1, ?_⟩
  intro i hi
  have h := hv.2.2 i hi
  exact ⟨isZero_of_eqv_nil (test_sound (good_dotZ b (M.getD i []) y) (good_zero b) h.1), h.2⟩

end RechtReAMGM.DegreeSix.Core.Box
