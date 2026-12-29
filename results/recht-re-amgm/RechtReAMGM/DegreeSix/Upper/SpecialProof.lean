module

public import RechtReAMGM.DegreeSix.PartsSound
public import RechtReAMGM.DegreeSix.BoxNullSound
public import RechtReAMGM.DegreeSix.BoxShiftSound
public import RechtReAMGM.DegreeSix.Upper.SpecialKernel
public import RechtReAMGM.DegreeSix.Upper.SpecialPoint
public import RechtReAMGM.DegreeSix.Upper.SpecialShift
public import RechtReAMGM.DegreeSix.Upper.SpecialDegree
public import RechtReAMGM.DegreeSix.Upper.SpecialFirst
public import RechtReAMGM.DegreeSix.Upper.Special01
public import RechtReAMGM.DegreeSix.Upper.Special02
public import RechtReAMGM.DegreeSix.Upper.Special03
public import RechtReAMGM.DegreeSix.Upper.Special04
public import RechtReAMGM.DegreeSix.Upper.Special05
public import RechtReAMGM.DegreeSix.Upper.Special06
public import RechtReAMGM.DegreeSix.Upper.Special07
public import RechtReAMGM.DegreeSix.Upper.Special08
public import RechtReAMGM.DegreeSix.Upper.Special09
public import RechtReAMGM.DegreeSix.Upper.Special10
public import RechtReAMGM.DegreeSix.Upper.SpecialLast

@[expose] public section

namespace RechtReAMGM.DegreeSix.Upper.CertData
open RechtReAMGM.DegreeSix.Core

-- Work abstractly so that rewriting the shifted minor never expands its entries.
private theorem singular (F : NamedFam) (b h k : Nat) (M : PMat)
    (hy : F.y.isEmpty = false) (hk : F.fam.feats.length = k + 1) (hm : F.fam.M = M)
    (hker : Box.ker b (k + 1) M F.y = true)
    (hpt : Box.sdd h k (coefMat 0 (minorMat M)) F.pt = true)
    (hs : Box.shiftOK h (minorMat M) = true)
    (hd : degLE F.ts.length (Box.shifted h (minorMat M)) = true)
    (hp : Every (certAt h k (Box.shifted h (minorMat M)) F.ts) F.ts.length) :
    F.ok = true := by
  have hc := coeffs_of_parts hd hp
  rw [Box.shifted_eq hs] at hc
  have hne : F.y.isEmpty ≠ true := by simp [hy]
  unfold NamedFam.ok
  rw [ite_eq_right hne, hk, hm, Nat.add_sub_cancel]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨Nat.succ_pos k, Box.ker_sound hker⟩, Box.sdd_sound hpt⟩, hc⟩

theorem f1_0_ok : f1_0.ok = true := by
  have t0 := every0 (certAt (Nat.pow 2 127) 22
    (Box.shifted (Nat.pow 2 127) (minorMat m1_0)) f1_0.ts)
  have t1 := Every.next t0 special_0
  have t2 := Every.next t1 special_1
  have t3 := Every.next t2 special_2
  have t4 := Every.next t3 special_3
  have t5 := Every.next t4 special_4
  have t6 := Every.next t5 special_5
  have t7 := Every.next t6 special_6
  have t8 := Every.next t7 special_7
  have t9 := Every.next t8 special_8
  have t10 := Every.next t9 special_9
  have t11 := Every.next t10 special_10
  have t12 := Every.next t11 special_11
  have t13 := Every.next t12 special_12
  have t14 := Every.next t13 special_13
  have t15 := Every.next t14 special_14
  have t16 := Every.next t15 special_15
  have t17 := Every.next t16 special_16
  have t18 := Every.next t17 special_17
  have t19 := Every.next t18 special_18
  have t20 := Every.next t19 special_19
  have t21 := Every.next t20 special_20
  exact singular f1_0 (Nat.pow 2 128) (Nat.pow 2 127) 22 m1_0 rfl rfl rfl
    special_kernel special_point special_shift special_degree t21

end RechtReAMGM.DegreeSix.Upper.CertData
