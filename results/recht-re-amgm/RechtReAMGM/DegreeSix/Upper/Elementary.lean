-- LAYER_B_EVALUATOR
module

public import RechtReAMGM.DegreeSix.Upper.Witness

/-!
# Elementary checks for the degree-six witness

Each family list ends in the three shapes of weight three. Their matrices
have order at most two. The assembly argument treats all other family and
grid checks symbolically.
-/

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData

open RechtReAMGM.DegreeSix.Core

theorem scalars_ok : witness.scalars 7 (-1) = true := by decide +kernel

theorem fams0_ok : famsCheck 0 7 (witness.a.map NamedFam.fam) = true := by decide +kernel
theorem fams1_ok : famsCheck 1 7 (witness.b.map NamedFam.fam) = true := by decide +kernel

theorem f0_3_ok : f0_3.ok = true := by decide +kernel
theorem f0_21_ok : f0_21.ok = true := by decide +kernel
theorem f0_111_ok : f0_111.ok = true := by decide +kernel

theorem f1_3_ok : f1_3.ok = true := by decide +kernel
theorem f1_21_ok : f1_21.ok = true := by decide +kernel
theorem f1_111_ok : f1_111.ok = true := by decide +kernel

/-- Retain both family prefixes and the three complete grids. -/
def remaining (W : FiniteData) (n₀ : Nat) (xs ys : List NamedFam) : Bool :=
  (xs.all NamedFam.ok && ys.all NamedFam.ok) &&
  (wordGrid W.t₀ W.t₁ W.Q W.R &&
    frameGrid W.t₀ W.D₀ (W.a.map NamedFam.fam) (Int.ofNat n₀) 0 &&
    frameGrid W.t₁ W.D₁ (W.b.map NamedFam.fam) (Int.ofNat n₀) 1)

/-- The four shapes of weight below three in each group and all three grids. -/
def pending : Bool :=
  remaining witness 7 [f0_0, f0_1, f0_2, f0_11] [f1_0, f1_1, f1_2, f1_11]

private theorem append_three {xs : List NamedFam} {a b c : NamedFam}
    (hx : xs.all NamedFam.ok = true) (ha : a.ok = true) (hb : b.ok = true)
    (hc : c.ok = true) : (xs ++ [a, b, c]).all NamedFam.ok = true := by
  simp only [List.all_append, List.all_cons, List.all_nil, hx, ha, hb, hc, Bool.true_and]

private theorem assemble {W : FiniteData} {n₀ : Nat} {σ : Int}
    {xs ys : List NamedFam} {a b c d e f : NamedFam}
    (hsc : W.scalars n₀ σ = true)
    (hf₀ : famsCheck 0 n₀ (W.a.map NamedFam.fam) = true)
    (hf₁ : famsCheck 1 n₀ (W.b.map NamedFam.fam) = true)
    (hp : remaining W n₀ xs ys = true)
    (ha : a.ok = true) (hb : b.ok = true) (hc : c.ok = true)
    (hd : d.ok = true) (he : e.ok = true) (hf : f.ok = true)
    (hx : W.a = xs ++ [a, b, c]) (hy : W.b = ys ++ [d, e, f]) :
    W.ok n₀ σ = true := by
  simp only [remaining, Bool.and_eq_true] at hp
  have h₀ : W.a.all NamedFam.ok = true := by
    rw [hx]
    exact append_three hp.1.1 ha hb hc
  have h₁ : W.b.all NamedFam.ok = true := by
    rw [hy]
    exact append_three hp.1.2 hd he hf
  simp only [FiniteData.ok, Bool.and_eq_true]
  exact ⟨⟨⟨⟨hsc, hf₀⟩, hf₁⟩, h₀, h₁⟩, hp.2⟩

/-- The remaining eight family checks and three grids suffice. -/
theorem ok_of_pending (hp : pending = true) : witness.ok 7 (-1) = true := by
  unfold pending at hp
  exact assemble scalars_ok fams0_ok fams1_ok hp
    f0_3_ok f0_21_ok f0_111_ok f1_3_ok f1_21_ok f1_111_ok rfl rfl

end RechtReAMGM.DegreeSix.Upper.CertData
