module

public import RechtReAMGM.DegreeSix.FiniteDefs
public import RechtReAMGM.DegreeSix.Core.Certificate

/-!
# Soundness of the finite checks

A kernel vector reduces the singular case to a principal minor. The minor's
endpoint and shifted checks suffice because the difference of sizes is integral.
The remaining checks give exactly the finite fields of the signed certificate.
-/

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core

/-- Each coefficient has the indicated triangular congruence witness. -/
theorem NamedFam.coeffs_sound {k : ℕ} {M : PMat} {ts : List IMat}
    (h : NamedFam.coeffs k M ts = true) {s : ℝ} (hs : 0 ≤ s) :
    PosForm k (pval M s) := by
  simp only [NamedFam.coeffs, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact PosForm.of_sdd h.1 (fun r hr => ⟨ts.getD r [], h.2 r hr⟩) hs

private theorem singular_pos {k : ℕ} {M : PMat} {ts : List IMat} {y : List ZPoly} {pt : IMat}
    (hk : 0 < k) (hy : kerCheck k M y = true)
    (hp : checkSDD (k - 1) (coefMat 0 (minorMat M)) pt = true)
    (ht : NamedFam.coeffs (k - 1) (shiftMat 1 (minorMat M)) ts = true)
    {n₀ n : ℕ} (hn : n₀ ≤ n) : PosForm k (pval M ((n : ℝ) - n₀)) := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ k =>
    refine PosForm.of_kernel hy (sub_nonneg.mpr (Nat.cast_le.mpr hn)) ?_
    rcases hn.eq_or_lt with he | hlt
    · subst n
      rw [sub_self]
      exact PosForm.of_point ⟨pt, hp⟩
    · apply PosForm.of_shift 1
      refine NamedFam.coeffs_sound ht ?_
      rw [Int.cast_one, sub_sub, ← Nat.cast_succ]
      exact sub_nonneg.mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt))

/-- A checked family contributes a positive form at each required size. -/
theorem NamedFam.sound {F : NamedFam} (h : F.ok = true)
    {n₀ n : ℕ} (hn : n₀ ≤ n) : F.fam.Pos ((n : ℝ) - n₀) := by
  unfold NamedFam.ok at h
  split at h
  · exact NamedFam.coeffs_sound h (sub_nonneg.mpr (Nat.cast_le.mpr hn))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hk, hy⟩, hp⟩, ht⟩ := h
    exact singular_pos hk hy hp ht hn

private theorem all_named_pos {Fs : List NamedFam} (h : Fs.all NamedFam.ok = true) (n₀ : ℕ) :
    ∀ F ∈ Fs.map NamedFam.fam, ∀ n : ℕ, n₀ ≤ n → F.Pos ((n : ℝ) - n₀) := by
  intro F hF n hn
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF
  exact NamedFam.sound (List.all_eq_true.mp h G hG) hn

/-- The finite list of lengths covers the full word condition. -/
theorem wordGrid_sound {t₀ t₁ : IntTree} {Q R : ZPoly}
    (h : wordGrid t₀ t₁ Q R = true) : WordsOk t₀ t₁ 3 6 Q R := by
  simp only [wordGrid, List.all_eq_true, List.mem_range] at h
  exact fun l hl => h l (Nat.lt_succ_of_le hl)

/-- Each grid covers the full frame condition, including empty words. -/
theorem frameGrid_sound {t : IntTree} {D : ZPoly} {Fs : List Fam} {n₀ : ℤ} {b : ℕ}
    (h : frameGrid t D Fs n₀ b = true) : StarOk t D Fs n₀ b 3 := by
  simp only [frameGrid, List.all_eq_true, List.mem_range] at h
  exact fun i hi j hj => h i (Nat.lt_succ_of_le hi) j (Nat.lt_succ_of_le hj)

/-- A successful finite check supplies all fields of the one-sided certificate. -/
theorem FiniteData.sound {W : FiniteData} {n₀ : ℕ} {σ : ℤ}
    (h : W.ok n₀ σ = true) :
    SideCert 6 n₀ 3 σ W.t₀ W.t₁ W.Q W.R W.D₀ W.D₁
      (W.a.map NamedFam.fam) (W.b.map NamedFam.fam) := by
  simp only [FiniteData.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hsc, hf₀⟩, hf₁⟩, ha, hb⟩, ⟨hw, h₀⟩, h₁⟩ := h
  simp only [FiniteData.scalars, Bool.and_eq_true] at hsc
  obtain ⟨⟨⟨hq, hd₀⟩, hd₁⟩, hr⟩ := hsc
  exact {
    words := wordGrid_sound hw
    star₀ := frameGrid_sound h₀
    star₁ := frameGrid_sound h₁
    posQ := hq
    posD₀ := hd₀
    posD₁ := hd₁
    ratio := hr
    fams₀ := hf₀
    fams₁ := hf₁
    pos₀ := all_named_pos ha n₀
    pos₁ := all_named_pos hb n₀
  }

end RechtReAMGM.DegreeSix.Core
