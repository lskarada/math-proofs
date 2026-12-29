module

public import RechtReAMGM.DegreeSix.PartsSound
public import RechtReAMGM.DegreeSix.Lower.Ord0_0A
public import RechtReAMGM.DegreeSix.Lower.Ord0_1A
public import RechtReAMGM.DegreeSix.Lower.Ord0_11A
public import RechtReAMGM.DegreeSix.Lower.Ord1_0A
public import RechtReAMGM.DegreeSix.Lower.Ord1_0B
public import RechtReAMGM.DegreeSix.Lower.Ord1_0C
public import RechtReAMGM.DegreeSix.Lower.Ord1_1A
public import RechtReAMGM.DegreeSix.Lower.Ord1_1B
public import RechtReAMGM.DegreeSix.Lower.Ord1_1C
public import RechtReAMGM.DegreeSix.Lower.Ord1_2A
public import RechtReAMGM.DegreeSix.Lower.Ord1_11A

@[expose] public section

namespace RechtReAMGM.DegreeSix.Lower.CertData
open RechtReAMGM.DegreeSix.Core

-- The three projection checks identify the ordinary branch and its matrix.
private theorem ordinary (F : NamedFam) (h k : Nat) (M : PMat)
    (hy : F.y.isEmpty = true) (hk : F.fam.feats.length = k) (hm : F.fam.M = M)
    (hd : degLE F.ts.length M = true)
    (hp : Every (certAt h k M F.ts) F.ts.length) : F.ok = true := by
  unfold NamedFam.ok
  rw [ite_eq_left hy, hk, hm]
  exact coeffs_of_parts hd hp

theorem f0_0_ok : f0_0.ok = true := by
  have t0 := every0 (certAt (Nat.pow 2 127) 9 m0_0 f0_0.ts)
  have t1 := Every.next t0 ord0_0_0
  have t2 := Every.next t1 ord0_0_1
  have t3 := Every.next t2 ord0_0_2
  have t4 := Every.next t3 ord0_0_3
  have t5 := Every.next t4 ord0_0_4
  exact ordinary f0_0 (Nat.pow 2 127) 9 m0_0 rfl rfl rfl ord0_0_degree t5

theorem f0_1_ok : f0_1.ok = true := by
  have t0 := every0 (certAt (Nat.pow 2 127) 14 m0_1 f0_1.ts)
  have t1 := Every.next t0 ord0_1_0
  have t2 := Every.next t1 ord0_1_1
  have t3 := Every.next t2 ord0_1_2
  have t4 := Every.next t3 ord0_1_3
  have t5 := Every.next t4 ord0_1_4
  exact ordinary f0_1 (Nat.pow 2 127) 14 m0_1 rfl rfl rfl ord0_1_degree t5

theorem f0_11_ok : f0_11.ok = true := by
  have t0 := every0 (certAt (Nat.pow 2 127) 7 m0_11 f0_11.ts)
  have t1 := Every.next t0 ord0_11_0
  have t2 := Every.next t1 ord0_11_1
  have t3 := Every.next t2 ord0_11_2
  have t4 := Every.next t3 ord0_11_3
  exact ordinary f0_11 (Nat.pow 2 127) 7 m0_11 rfl rfl rfl ord0_11_degree t4

theorem f1_0_ok : f1_0.ok = true := by
  have t0 := every0 (certAt (Nat.pow 2 127) 23 m1_0 f1_0.ts)
  have t1 := Every.next t0 ord1_0_0
  have t2 := Every.next t1 ord1_0_1
  have t3 := Every.next t2 ord1_0_2
  have t4 := Every.next t3 ord1_0_3
  have t5 := Every.next t4 ord1_0_4
  have t6 := Every.next t5 ord1_0_5
  have t7 := Every.next t6 ord1_0_6
  exact ordinary f1_0 (Nat.pow 2 127) 23 m1_0 rfl rfl rfl ord1_0_degree t7

theorem f1_1_ok : f1_1.ok = true := by
  have t0 := every0 (certAt (Nat.pow 2 127) 28 m1_1 f1_1.ts)
  have t1 := Every.next t0 ord1_1_0
  have t2 := Every.next t1 ord1_1_1
  have t3 := Every.next t2 ord1_1_2
  have t4 := Every.next t3 ord1_1_3
  have t5 := Every.next t4 ord1_1_4
  have t6 := Every.next t5 ord1_1_5
  have t7 := Every.next t6 ord1_1_6
  exact ordinary f1_1 (Nat.pow 2 127) 28 m1_1 rfl rfl rfl ord1_1_degree t7

theorem f1_2_ok : f1_2.ok = true := by
  have t0 := every0 (certAt (Nat.pow 2 127) 10 m1_2 f1_2.ts)
  have t1 := Every.next t0 ord1_2_0
  have t2 := Every.next t1 ord1_2_1
  have t3 := Every.next t2 ord1_2_2
  have t4 := Every.next t3 ord1_2_3
  have t5 := Every.next t4 ord1_2_4
  have t6 := Every.next t5 ord1_2_5
  have t7 := Every.next t6 ord1_2_6
  exact ordinary f1_2 (Nat.pow 2 127) 10 m1_2 rfl rfl rfl ord1_2_degree t7

theorem f1_11_ok : f1_11.ok = true := by
  have t0 := every0 (certAt (Nat.pow 2 127) 10 m1_11 f1_11.ts)
  have t1 := Every.next t0 ord1_11_0
  have t2 := Every.next t1 ord1_11_1
  have t3 := Every.next t2 ord1_11_2
  have t4 := Every.next t3 ord1_11_3
  exact ordinary f1_11 (Nat.pow 2 127) 10 m1_11 rfl rfl rfl ord1_11_degree t4

end RechtReAMGM.DegreeSix.Lower.CertData
