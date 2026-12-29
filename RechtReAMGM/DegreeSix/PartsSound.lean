module

public import RechtReAMGM.DegreeSix.Parts
public import RechtReAMGM.DegreeSix.CompactSDDSound
public import RechtReAMGM.DegreeSix.SlicesSound

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core

/-- The degree check covers the coefficients beyond the supplied witnesses. -/
theorem coeffs_of_parts {h k : ℕ} {M : PMat} {ts : List IMat}
    (hd : degLE ts.length M = true)
    (hparts : Every (certAt h k M ts) ts.length) :
    NamedFam.coeffs k M ts = true := by
  simp only [NamedFam.coeffs, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨hd, ?_⟩
  intro r hr
  exact Box.sdd_sound (h := h) (hparts r hr)

/-- Assemble the checks at all eight word lengths. -/
theorem words_of_every {W : FiniteData}
    (hp : Every (fun l => wordsAll W.t₀ W.t₁ 3 6 W.Q W.R (allRGS l)) 8) :
    wordGrid W.t₀ W.t₁ W.Q W.R = true := by
  simp only [wordGrid, List.all_eq_true, List.mem_range]
  exact hp

/-- Assemble one row of the frame grid. -/
theorem row_of_every {p : ℕ → Bool} (hp : Every p 4) :
    (List.range 4).all p = true := by
  simp only [List.all_eq_true, List.mem_range]
  exact hp

/-- The outer grid uses the same four indices as each row. -/
theorem frames_of_every {t : IntTree} {D : ZPoly} {Fs : List Fam} {n₀ : Int} {h : ℕ}
    (hp : Every (fun i => (List.range 4).all fun j =>
      starAll t D Fs n₀ h i (rgsFrom (i + j) h)) 4) :
    frameGrid t D Fs n₀ h = true :=
  row_of_every hp

end RechtReAMGM.DegreeSix.Core
