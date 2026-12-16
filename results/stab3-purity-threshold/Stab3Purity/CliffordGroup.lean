module

public import Stab3Purity.Stab1080
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Perm

@[expose] public section

open Matrix BigOperators Finset

namespace Stab3Purity

/-! # 3-Qubit Clifford Group `Clifford3`, Pauli Automorphisms, `AvC3`, and Monomial Orbits -/

def genStepNat (r a : ℕ) : ℕ × Bool :=
  if a == 0 then (0, false)
  else
    let x := a / 8
    let z := a % 8
    match r with
    | 0 =>
      let xq := x % 2; let zq := z % 2
      ((x - xq + zq) * 8 + (z - zq + xq), xq == 1 && zq == 1)
    | 1 =>
      let xq := x % 2; let zq := z % 2
      (x * 8 + (z - zq + (zq + xq) % 2), xq == 1 && zq == 1)
    | 2 =>
      let xq := (x / 2) % 2; let zq := (z / 2) % 2
      ((x - 2 * xq + 2 * zq) * 8 + (z - 2 * zq + 2 * xq), xq == 1 && zq == 1)
    | 3 =>
      let xq := (x / 2) % 2; let zq := (z / 2) % 2
      (x * 8 + (z - 2 * zq + 2 * ((zq + xq) % 2)), xq == 1 && zq == 1)
    | 4 =>
      let xq := x / 4; let zq := z / 4
      ((x - 4 * xq + 4 * zq) * 8 + (z - 4 * zq + 4 * xq), xq == 1 && zq == 1)
    | 5 =>
      let xq := x / 4; let zq := z / 4
      (x * 8 + (z - 4 * zq + 4 * ((zq + xq) % 2)), xq == 1 && zq == 1)
    | 6 =>
      let xc := x % 2; let zc := z % 2; let xt := (x / 2) % 2; let zt := (z / 2) % 2
      ((x - 2 * xt + 2 * ((xt + xc) % 2)) * 8 + (z - zc + (zc + zt) % 2),
       xc == 1 && zt == 1 && (xt + zc) % 2 == 0)
    | 7 =>
      let xc := x % 2; let zc := z % 2; let xt := x / 4; let zt := z / 4
      ((x - 4 * xt + 4 * ((xt + xc) % 2)) * 8 + (z - zc + (zc + zt) % 2),
       xc == 1 && zt == 1 && (xt + zc) % 2 == 0)
    | 8 =>
      let xc := (x / 2) % 2; let zc := (z / 2) % 2; let xt := x % 2; let zt := z % 2
      ((x - xt + (xt + xc) % 2) * 8 + (z - 2 * zc + 2 * ((zc + zt) % 2)),
       xc == 1 && zt == 1 && (xt + zc) % 2 == 0)
    | 9 =>
      let xc := (x / 2) % 2; let zc := (z / 2) % 2; let xt := x / 4; let zt := z / 4
      ((x - 4 * xt + 4 * ((xt + xc) % 2)) * 8 + (z - 2 * zc + 2 * ((zc + zt) % 2)),
       xc == 1 && zt == 1 && (xt + zc) % 2 == 0)
    | 10 =>
      let xc := x / 4; let zc := z / 4; let xt := x % 2; let zt := z % 2
      ((x - xt + (xt + xc) % 2) * 8 + (z - 4 * zc + 4 * ((zc + zt) % 2)),
       xc == 1 && zt == 1 && (xt + zc) % 2 == 0)
    | _ =>
      let xc := x / 4; let zc := z / 4; let xt := (x / 2) % 2; let zt := (z / 2) % 2
      ((x - 2 * xt + 2 * ((xt + xc) % 2)) * 8 + (z - 4 * zc + 4 * ((zc + zt) % 2)),
       xc == 1 && zt == 1 && (xt + zc) % 2 == 0)

def checkGenStepRange : Bool :=
  allRangePow2 4 0 12 fun r =>
    allRangePow2 6 0 64 fun a =>
      let res := genStepNat r a
      decide (res.1 < 64) && (if a == 0 then res.1 == 0 && res.2 == false else res.1 != 0)

lemma checkGenStepRange_true : checkGenStepRange = true := by rfl

lemma genStepNat_lt (r : Fin 12) (a : Fin 64) : (genStepNat r.1 a.1).1 < 64 := by
  have h1 := allRangePow2_spec 4 0 12 _ checkGenStepRange_true r.1 (Nat.zero_le _) r.2 (by omega)
  have h2 := allRangePow2_spec 6 0 64 _ h1 a.1 (Nat.zero_le _) a.2 (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2.1

lemma genStepNat_ne_zero (r : Fin 12) (a : Fin 63) : (genStepNat r.1 a.succ.1).1 ≠ 0 := by
  have h1 := allRangePow2_spec 4 0 12 _ checkGenStepRange_true r.1 (Nat.zero_le _) r.2 (by omega)
  have h2 := allRangePow2_spec 6 0 64 _ h1 a.succ.1 (Nat.zero_le _) a.succ.2 (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  have hne : (a.succ.1 == 0) = false := by simp
  have h3 := h2.2
  rw [hne] at h3
  exact bne_iff_ne.mp (by simpa using h3)

def genStep (r : Fin 12) (a : Fin 64) : Fin 64 × Bool :=
  let res := genStepNat r.1 a.1
  (⟨res.1, genStepNat_lt r a⟩, res.2)

def genStep63 (r : Fin 12) (a : Fin 63) : Fin 63 × Bool :=
  let res := genStep r a.succ
  (res.1.pred (fun h => genStepNat_ne_zero r a (congr_arg Fin.val h)), res.2)

def genStepInv63 (r : Fin 12) (a : Fin 63) : Fin 63 × Bool :=
  if r.1 == 1 || r.1 == 3 || r.1 == 5 then
    let p1 := genStep63 r a
    let p2 := genStep63 r p1.1
    let p3 := genStep63 r p2.1
    (p3.1, xor (xor p1.2 p2.2) p3.2)
  else
    genStep63 r a

def checkGenInv : Bool :=
  allRangePow2 4 0 12 fun r =>
    if hr : r < 12 then
      allRangePow2 6 0 63 fun a =>
        if ha : a < 63 then
          let f := genStep63 ⟨r, hr⟩ ⟨a, ha⟩
          let g := genStepInv63 ⟨r, hr⟩ f.1
          let f' := genStepInv63 ⟨r, hr⟩ ⟨a, ha⟩
          let g' := genStep63 ⟨r, hr⟩ f'.1
          (g.1.1 == a) && (xor f.2 g.2 == false) && (g'.1.1 == a) && (xor f'.2 g'.2 == false)
        else true
    else true

lemma checkGenInv_true : checkGenInv = true := by rfl

def genPermBool (r : Fin 12) : Equiv.Perm (Fin 63 × Bool) where
  toFun p := let q := genStep63 r p.1; (q.1, xor p.2 q.2)
  invFun p := let q := genStepInv63 r p.1; (q.1, xor p.2 q.2)
  left_inv p := by
    rcases p with ⟨a, b⟩
    have h1 := allRangePow2_spec 4 0 12 _ checkGenInv_true r.1 (Nat.zero_le _) r.2 (by omega)
    simp only [r.2, ↓reduceDIte] at h1
    have h2 := allRangePow2_spec 6 0 63 _ h1 a.1 (Nat.zero_le _) a.2 (by omega)
    simp only [a.2, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h2
    refine Prod.ext (Fin.ext h2.1.1.1) ?_
    have hx := h2.1.1.2
    cases b <;> cases (genStep63 r a).2 <;> cases (genStepInv63 r (genStep63 r a).1).2 <;> simp_all
  right_inv p := by
    rcases p with ⟨a, b⟩
    have h1 := allRangePow2_spec 4 0 12 _ checkGenInv_true r.1 (Nat.zero_le _) r.2 (by omega)
    simp only [r.2, ↓reduceDIte] at h1
    have h2 := allRangePow2_spec 6 0 63 _ h1 a.1 (Nat.zero_le _) a.2 (by omega)
    simp only [a.2, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h2
    refine Prod.ext (Fin.ext h2.1.2) ?_
    have hx := h2.2
    cases b <;> cases (genStepInv63 r a).2 <;> cases (genStep63 r (genStepInv63 r a).1).2 <;> simp_all

def SignedPerm63 : Subgroup (Equiv.Perm (Fin 63 × Bool)) where
  carrier := {g | ∀ (a : Fin 63) (b : Bool), g (a, !b) = ((g (a, b)).1, !(g (a, b)).2)}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh a b := by
    change g (h (a, !b)) = ((g (h (a, b))).1, !(g (h (a, b))).2)
    rw [hh a b]
    exact hg (h (a, b)).1 (h (a, b)).2
  inv_mem' {g} hg a b := by
    apply g.injective
    have h1 := hg (g⁻¹ (a, b)).1 (g⁻¹ (a, b)).2
    have h2 : g (g⁻¹ (a, b)) = (a, b) := g.apply_symm_apply (a, b)
    have h3 : g (g⁻¹ (a, !b)) = (a, !b) := g.apply_symm_apply (a, !b)
    rw [h3, h1, h2]

lemma genPermBool_mem_SignedPerm63 (r : Fin 12) : genPermBool r ∈ SignedPerm63 := by
  intro a b
  simp only [genPermBool, Equiv.coe_fn_mk]
  cases b <;> cases (genStep63 r a).2 <;> rfl

def Clifford3 : Subgroup (Equiv.Perm (Fin 63 × Bool)) :=
  Subgroup.closure (Set.range genPermBool)

noncomputable instance : Fintype Clifford3 := by
  classical exact Subtype.fintype _

lemma Clifford3_le_SignedPerm63 : Clifford3 ≤ SignedPerm63 := by
  rw [Clifford3, Subgroup.closure_le]
  rintro g ⟨r, rfl⟩
  exact genPermBool_mem_SignedPerm63 r

lemma signedPerm_apply_eq (g : Equiv.Perm (Fin 63 × Bool)) (hg : g ∈ SignedPerm63) (a : Fin 63) (b : Bool) :
    g (a, b) = ((g (a, false)).1, xor b (g (a, false)).2) := by
  cases b
  · simp
  · simpa using hg a false

def permOf (g : Equiv.Perm (Fin 63 × Bool)) (a : Fin 63) : Fin 63 := (g (a, false)).1
def sgnBoolOf (g : Equiv.Perm (Fin 63 × Bool)) (a : Fin 63) : Bool := (g (a, false)).2
def sgnReal (b : Bool) : ℝ := if b then -1 else 1

lemma sgnReal_xor (b1 b2 : Bool) : sgnReal (xor b1 b2) = sgnReal b1 * sgnReal b2 := by
  cases b1 <;> cases b2 <;> norm_num [sgnReal]

lemma sgnReal_sq (b : Bool) : (sgnReal b) ^ 2 = 1 := by
  cases b <;> norm_num [sgnReal]

def permEquiv (g : Clifford3) : Equiv.Perm (Fin 63) where
  toFun a := permOf g.1 a
  invFun a := permOf g.1⁻¹ a
  left_inv a := by
    have hg := Clifford3_le_SignedPerm63 g.2
    have hgi := SignedPerm63.inv_mem hg
    have h1 : g.1⁻¹ (g.1 (a, false)) = (a, false) := g.1.symm_apply_apply (a, false)
    have h2 : g.1 (a, false) = (permOf g.1 a, sgnBoolOf g.1 a) := rfl
    rw [h2, signedPerm_apply_eq g.1⁻¹ hgi] at h1
    exact congr_arg Prod.fst h1
  right_inv a := by
    have hg := Clifford3_le_SignedPerm63 g.2
    have h1 : g.1 (g.1⁻¹ (a, false)) = (a, false) := g.1.apply_symm_apply (a, false)
    have h2 : g.1⁻¹ (a, false) = (permOf g.1⁻¹ a, sgnBoolOf g.1⁻¹ a) := rfl
    rw [h2, signedPerm_apply_eq g.1 hg] at h1
    exact congr_arg Prod.fst h1

def actC3 (g : Clifford3) (x : Fin 63 → ℝ) (a : Fin 63) : ℝ :=
  sgnReal (sgnBoolOf g.1 a) * x (permOf g.1 a)

lemma actC3_one (x : Fin 63 → ℝ) : actC3 1 x = x := by
  ext a; simp [actC3, permOf, sgnBoolOf, sgnReal]

lemma permOf_mul (g h : Clifford3) (a : Fin 63) :
    permOf (g * h).1 a = permOf g.1 (permOf h.1 a) := by
  have hg := Clifford3_le_SignedPerm63 g.2
  change (g.1 (h.1 (a, false))).1 = (g.1 ((h.1 (a, false)).1, false)).1
  have h1 : h.1 (a, false) = ((h.1 (a, false)).1, (h.1 (a, false)).2) := rfl
  conv_lhs => rw [h1, signedPerm_apply_eq g.1 hg]

lemma sgnBoolOf_mul (g h : Clifford3) (a : Fin 63) :
    sgnBoolOf (g * h).1 a = xor (sgnBoolOf h.1 a) (sgnBoolOf g.1 (permOf h.1 a)) := by
  have hg := Clifford3_le_SignedPerm63 g.2
  change (g.1 (h.1 (a, false))).2 = xor (h.1 (a, false)).2 (g.1 ((h.1 (a, false)).1, false)).2
  have h1 : h.1 (a, false) = ((h.1 (a, false)).1, (h.1 (a, false)).2) := rfl
  conv_lhs => rw [h1, signedPerm_apply_eq g.1 hg]

lemma actC3_mul (g h : Clifford3) (x : Fin 63 → ℝ) :
    actC3 (g * h) x = actC3 h (actC3 g x) := by
  ext a
  simp only [actC3, permOf_mul, sgnBoolOf_mul, sgnReal_xor, mul_assoc]

lemma actC3_norm_sq (g : Clifford3) (x : Fin 63 → ℝ) :
    ∑ a : Fin 63, (actC3 g x a) ^ 2 = ∑ a : Fin 63, (x a) ^ 2 := by
  have hterm : ∀ a : Fin 63, (actC3 g x a) ^ 2 = (x (permEquiv g a)) ^ 2 := by
    intro a; simp only [actC3, mul_pow, sgnReal_sq, one_mul, permEquiv, Equiv.coe_fn_mk]
  simp_rw [hterm]
  exact Fintype.sum_equiv (permEquiv g) _ _ (fun _ => rfl)

def genC3 (r : Fin 12) : Clifford3 := ⟨genPermBool r, Subgroup.subset_closure ⟨r, rfl⟩⟩

def wordToC3 : List (Fin 12) → Clifford3
  | [] => 1
  | r :: rs => wordToC3 rs * genC3 r

def applyWord63 : List (Fin 12) → Fin 63 → Fin 63 × Bool
  | [], a => (a, false)
  | r :: rs, a =>
    let p1 := genStep63 r a
    let p2 := applyWord63 rs p1.1
    (p2.1, xor p1.2 p2.2)

lemma permOf_wordToC3 (w : List (Fin 12)) (a : Fin 63) :
    (permOf (wordToC3 w).1 a, sgnBoolOf (wordToC3 w).1 a) = applyWord63 w a := by
  induction w generalizing a with
  | nil => rfl
  | cons r rs ih =>
    simp only [wordToC3, permOf_mul, sgnBoolOf_mul, applyWord63]
    have hgen : permOf (genC3 r).1 a = (genStep63 r a).1 ∧ sgnBoolOf (genC3 r).1 a = (genStep63 r a).2 := by
      simp [genC3, genPermBool, permOf, sgnBoolOf]
    rw [hgen.1, hgen.2]
    have ihr := ih (genStep63 r a).1
    have ih1 : permOf (wordToC3 rs).1 (genStep63 r a).1 = (applyWord63 rs (genStep63 r a).1).1 := congr_arg Prod.fst ihr
    have ih2 : sgnBoolOf (wordToC3 rs).1 (genStep63 r a).1 = (applyWord63 rs (genStep63 r a).1).2 := congr_arg Prod.snd ihr
    exact Prod.ext ih1 (by rw [ih2])

/-! ### Pauli Automorphism Property (`Clifford3 ≤ PauliAut3`) -/

def checkGenPauliAut (r : ℕ) : Bool :=
  allRangePow2 6 0 64 fun a =>
    allRangePow2 6 0 64 fun b =>
      if ha : a < 64 then
        if hb : b < 64 then
          let fa : Fin 64 := ⟨a, ha⟩
          let fb : Fin 64 := ⟨b, hb⟩
          let pa := genStepNat r a
          let pb := genStepNat r b
          let pab := genStepNat r (pauliXor fa fb).1
          if hpa : pa.1 < 64 then
            if hpb : pb.1 < 64 then
              let fpa : Fin 64 := ⟨pa.1, hpa⟩
              let fpb : Fin 64 := ⟨pb.1, hpb⟩
              (pauliXor fpa fpb).1 == pab.1 && (sympIP fpa fpb == sympIP fa fb)
            else false
          else false
        else true
      else true

lemma checkGenPauliAut_0 : checkGenPauliAut 0 = true := by rfl
lemma checkGenPauliAut_1 : checkGenPauliAut 1 = true := by rfl
lemma checkGenPauliAut_2 : checkGenPauliAut 2 = true := by rfl
lemma checkGenPauliAut_3 : checkGenPauliAut 3 = true := by rfl
lemma checkGenPauliAut_4 : checkGenPauliAut 4 = true := by rfl
lemma checkGenPauliAut_5 : checkGenPauliAut 5 = true := by rfl
lemma checkGenPauliAut_6 : checkGenPauliAut 6 = true := by rfl
lemma checkGenPauliAut_7 : checkGenPauliAut 7 = true := by rfl
lemma checkGenPauliAut_8 : checkGenPauliAut 8 = true := by rfl
lemma checkGenPauliAut_9 : checkGenPauliAut 9 = true := by rfl
lemma checkGenPauliAut_10 : checkGenPauliAut 10 = true := by rfl
lemma checkGenPauliAut_11 : checkGenPauliAut 11 = true := by rfl

lemma checkGenPauliAut_all (r : Fin 12) : checkGenPauliAut r.1 = true := by
  fin_cases r
  · exact checkGenPauliAut_0
  · exact checkGenPauliAut_1
  · exact checkGenPauliAut_2
  · exact checkGenPauliAut_3
  · exact checkGenPauliAut_4
  · exact checkGenPauliAut_5
  · exact checkGenPauliAut_6
  · exact checkGenPauliAut_7
  · exact checkGenPauliAut_8
  · exact checkGenPauliAut_9
  · exact checkGenPauliAut_10
  · exact checkGenPauliAut_11

/-! ### Ultra-Fast O(135×7) Action on 1,080 Stabilizer Vertices & `avg_P8_eq_AvC3` -/


/-- Monomorphic 8-way radix tree of `ℕ` (zero polymorphism overhead during elaboration & 6-kernel check!). -/
inductive NatTree8 where
  | leaf (v : ℕ) : NatTree8
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : NatTree8) : NatTree8

def NatTree8.get : NatTree8 → ℕ → ℕ
  | .leaf v, _ => v
  | .node c0 c1 c2 c3 c4 c5 c6 c7, i =>
    let q := Nat.div i 8
    match Nat.mod i 8 with
    | 0 => c0.get q | 1 => c1.get q | 2 => c2.get q | 3 => c3.get q
    | 4 => c4.get q | 5 => c5.get q | 6 => c6.get q | _ => c7.get q

def genLagTree_0 : NatTree8 := (.node (.node (.node (.leaf 8414892917415951) (.leaf 7822825394972792) (.leaf 8807746685920133) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754504) (.leaf 8823383156754440) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685648) (.leaf 8823382679535952) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629202) (.leaf 8823383156754464) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754520) (.leaf 7837979610727266) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937860) (.leaf 7822825394972720) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972776) (.leaf 7822824917754223) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937862) (.leaf 7822825394972736) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8700207730937875) (.leaf 8807746238068862) (.leaf 8807747668792708) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754505) (.leaf 8823383156754441) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754455) (.leaf 8823382679535953) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329689557843482) (.leaf 7837979162875937) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875993) (.leaf 7837978685657439) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378985) (.leaf 8823383156754483) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162876011) (.leaf 7822826825696626) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967379001) (.leaf 8823383156754499) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8700207730937876) (.leaf 7837979162876029) (.leaf 8807745760850307) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754506) (.leaf 8823383156754442) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629208) (.leaf 8823382679535954) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329687180253721) (.leaf 7837979162875938) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875994) (.leaf 7837978685657440) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378986) (.leaf 7822825394972724) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068844) (.leaf 7822824917754225) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967379002) (.leaf 7822825394972740) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8700207730937895) (.leaf 8823383156754553) (.leaf 8807748593862530) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754507) (.leaf 8823383156754443) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937857) (.leaf 8823382679535955) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937899) (.leaf 7822825394972707) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972763) (.leaf 7837979610727269) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937883) (.leaf 7837979162875953) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754537) (.leaf 7822826825696628) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7591628487446557) (.leaf 7837980087945798) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8700207730937896) (.leaf 7822825394972794) (.leaf 8807746685920129) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754508) (.leaf 8823383156754444) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937858) (.leaf 8823382679535956) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6699094387879980) (.leaf 7822825394972708) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972764) (.leaf 7837979610727270) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7453359129710620) (.leaf 8807746238068786) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972778) (.leaf 7822824917754227) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8561395327815710) (.leaf 8807747163138629) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8700207730937911) (.leaf 8807747163138684) (.leaf 8807747668792704) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754509) (.leaf 8823383156754445) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378965) (.leaf 8823382679535957) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6729401329014843) (.leaf 8807746238068773) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068829) (.leaf 7837978685657443) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329689557843502) (.leaf 7837979162875957) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162876013) (.leaf 7822826825696630) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329689557843518) (.leaf 7837979162875970) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8700207730937912) (.leaf 7837980087945851) (.leaf 8807745760850303) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754510) (.leaf 8823383156754446) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378966) (.leaf 8823382679535958) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8668937659906108) (.leaf 8807746238068774) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068830) (.leaf 7837978685657444) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329687180253741) (.leaf 8807746238068790) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068846) (.leaf 7822824917754229) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329687180253757) (.leaf 8807746238068801) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754503) (.leaf 8823383156754439) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8641761788104704) (.leaf 8823382679535951) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754449) (.leaf 8823383156754463) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754519) (.leaf 7837979610727265) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937859) (.leaf 8823383156754479) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754535) (.leaf 7822826825696624) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937861) (.leaf 8823383156754495) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754551) (.leaf 8807748593862534) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))
def genLagTree_1 : NatTree8 := (.node (.node (.node (.leaf 8823383156754432) (.leaf 8823380703685698) (.leaf 8823382679535992) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754440) (.leaf 8823383156754512) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685647) (.leaf 8823382679535944) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754458) (.leaf 8823383156754528) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754466) (.leaf 8823382679535960) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754474) (.leaf 8823383156754544) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685679) (.leaf 8823382679535976) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754490) (.leaf 8823383156754560) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754433) (.leaf 8823379514310207) (.leaf 8823382679535993) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754441) (.leaf 8823383156754513) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754450) (.leaf 8823382679535945) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378967) (.leaf 8823383156754529) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378975) (.leaf 8823382679535961) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378983) (.leaf 8823383156754545) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754482) (.leaf 8823382679535977) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378999) (.leaf 8823383156754561) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754434) (.leaf 8823381967379008) (.leaf 8823382679535994) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754442) (.leaf 8823383156754514) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685649) (.leaf 8823382679535946) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378968) (.leaf 8823383156754530) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378976) (.leaf 8823382679535962) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378984) (.leaf 8823383156754546) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685681) (.leaf 8823382679535978) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967379000) (.leaf 8823383156754562) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754435) (.leaf 8823383156754501) (.leaf 8823382679535995) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754443) (.leaf 8823383156754515) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754453) (.leaf 8823382679535947) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754460) (.leaf 8823383156754531) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754469) (.leaf 8823382679535963) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754477) (.leaf 8823383156754547) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754484) (.leaf 8823382679535979) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754493) (.leaf 8823383156754563) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754436) (.leaf 8823380703685702) (.leaf 8823382679535996) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754444) (.leaf 8823383156754516) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754454) (.leaf 8823382679535948) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685659) (.leaf 8823383156754532) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754470) (.leaf 8823382679535964) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754478) (.leaf 8823383156754548) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685683) (.leaf 8823382679535980) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754494) (.leaf 8823383156754564) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754437) (.leaf 8823379514310211) (.leaf 8823382679535997) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754445) (.leaf 8823383156754517) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378963) (.leaf 8823382679535949) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754462) (.leaf 8823383156754533) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378979) (.leaf 8823382679535965) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378987) (.leaf 8823383156754549) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754486) (.leaf 8823382679535981) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967379003) (.leaf 8823383156754565) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754438) (.leaf 8823381967379012) (.leaf 8823382679535998) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754446) (.leaf 8823383156754518) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378964) (.leaf 8823382679535950) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685661) (.leaf 8823383156754534) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378980) (.leaf 8823382679535966) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378988) (.leaf 8823383156754550) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685685) (.leaf 8823382679535982) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967379004) (.leaf 8823383156754566) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754439) (.leaf 8823383156754511) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754448) (.leaf 8823382679535943) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754457) (.leaf 8823383156754527) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754465) (.leaf 8823382679535959) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754473) (.leaf 8823383156754543) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754480) (.leaf 8823382679535975) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754489) (.leaf 8823383156754559) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754497) (.leaf 8823382679535991) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))
def genLagTree_2 : NatTree8 := (.node (.node (.node (.leaf 8784419194865667) (.leaf 5452250080571484) (.leaf 8700207730937894) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754434) (.leaf 8700207730937876) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917415977) (.leaf 8700207730937878) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937960) (.leaf 8700207730937888) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937944) (.leaf 8700207730937890) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685672) (.leaf 8700207730937880) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937874) (.leaf 8700207730937882) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6699094387880012) (.leaf 8700207730937892) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754439) (.leaf 7453359129710691) (.leaf 6606224890026617) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378953) (.leaf 8823381967379017) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937903) (.leaf 8823381967379025) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937967) (.leaf 6606225352561505) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937951) (.leaf 6606224890026585) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8641761788104720) (.leaf 8823381967379049) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937885) (.leaf 8823381967379057) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937939) (.leaf 6606225352561537) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754440) (.leaf 5452248231335012) (.leaf 6606224890026618) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378954) (.leaf 8823381967379018) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937904) (.leaf 8823381967379026) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937968) (.leaf 6606225352561506) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937952) (.leaf 6606224890026586) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685674) (.leaf 8823381967379050) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937886) (.leaf 8823381967379058) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6699094387880020) (.leaf 6606225352561538) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8784419194865664) (.leaf 5482554841200772) (.leaf 5590515173741636) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754437) (.leaf 8700207730937911) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937927) (.leaf 8700207730937913) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917415979) (.leaf 6699094387879999) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937975) (.leaf 6699094387880001) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8641761788104731) (.leaf 7591628487446587) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378995) (.leaf 7591628487446589) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6729401329014891) (.leaf 5590516098811462) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823380703685636) (.leaf 7422093616774275) (.leaf 6560284400087107) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629190) (.leaf 7453359129710648) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937928) (.leaf 7453359129710650) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917415981) (.leaf 5452250080571456) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937976) (.leaf 5452248231334978) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758068073184814) (.leaf 8561395327815740) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378996) (.leaf 8561395327815742) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8668937659906156) (.leaf 6560287233099333) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754443) (.leaf 5482555303735676) (.leaf 8545763363683934) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329689557843470) (.leaf 6329689557843534) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937935) (.leaf 6329689557843542) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937905) (.leaf 8545763826218886) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937983) (.leaf 8545763363683966) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8641761788104732) (.leaf 6329689557843566) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329689557843510) (.leaf 6329689557843574) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6729401329014899) (.leaf 8545763826218854) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6329688369629196) (.leaf 7422091701719419) (.leaf 8545760986094173) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329687180253709) (.leaf 6329687180253773) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937936) (.leaf 6329687180253781) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937906) (.leaf 8545761448629125) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937984) (.leaf 8545760986094205) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758066884389932) (.leaf 6329687180253805) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329687180253749) (.leaf 6329687180253813) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8668937659906164) (.leaf 8545761448629093) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754433) (.leaf 8700207730937875) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917415975) (.leaf 8700207730937877) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937959) (.leaf 8700207730937887) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937943) (.leaf 8700207730937889) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8641761788104719) (.leaf 8700207730937879) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937873) (.leaf 8700207730937881) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937931) (.leaf 8700207730937891) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7453359129710683) (.leaf 8700207730937893) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))
def genLagTree_3 : NatTree8 := (.node (.node (.node (.leaf 8823383156754432) (.leaf 8823383156754500) (.leaf 8823383156754562) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754442) (.leaf 8823383156754506) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754448) (.leaf 8823383156754514) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754456) (.leaf 8823383156754522) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875938) (.leaf 8823383156754530) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685671) (.leaf 8823383156754538) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754484) (.leaf 8823383156754546) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685687) (.leaf 8823383156754554) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754433) (.leaf 8823383156754501) (.leaf 8823381967379071) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378951) (.leaf 8823381967379015) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754449) (.leaf 8823381967379023) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754457) (.leaf 8823381967379031) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837980087945759) (.leaf 8823381967379039) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754474) (.leaf 8823381967379047) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754485) (.leaf 8823381967379055) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754490) (.leaf 8823381967379063) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754434) (.leaf 8823383156754502) (.leaf 8823381967379072) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378952) (.leaf 8823381967379016) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754450) (.leaf 8823381967379024) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754458) (.leaf 8823381967379032) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837980087945760) (.leaf 8823381967379040) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685673) (.leaf 8823381967379048) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754486) (.leaf 8823381967379056) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685689) (.leaf 8823381967379064) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754436) (.leaf 8823381967379007) (.leaf 8823383156754565) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754445) (.leaf 8823383156754509) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754451) (.leaf 8823383156754517) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972700) (.leaf 8823383156754525) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875941) (.leaf 8823383156754533) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754476) (.leaf 8823383156754541) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378991) (.leaf 8823383156754549) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754492) (.leaf 8823383156754557) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823380703685635) (.leaf 8823381967379008) (.leaf 8823383156754566) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754446) (.leaf 8823383156754510) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754452) (.leaf 8823383156754518) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822827302915099) (.leaf 8823383156754526) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875942) (.leaf 8823383156754534) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685675) (.leaf 8823383156754542) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378992) (.leaf 8823383156754550) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685691) (.leaf 8823383156754558) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754438) (.leaf 8823381967379009) (.leaf 8823381967379075) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378955) (.leaf 8823381967379019) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754453) (.leaf 8823381967379027) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972702) (.leaf 8823381967379035) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837980087945763) (.leaf 8823381967379043) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754478) (.leaf 8823381967379051) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378993) (.leaf 8823381967379059) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754494) (.leaf 8823381967379067) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823380703685637) (.leaf 8823381967379010) (.leaf 8823381967379076) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378956) (.leaf 8823381967379020) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754454) (.leaf 8823381967379028) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822827302915101) (.leaf 8823381967379036) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837980087945764) (.leaf 8823381967379044) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685677) (.leaf 8823381967379052) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967378994) (.leaf 8823381967379060) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685693) (.leaf 8823381967379068) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754441) (.leaf 8823383156754505) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754447) (.leaf 8823383156754513) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754455) (.leaf 8823383156754521) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875937) (.leaf 8823383156754529) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754472) (.leaf 8823383156754537) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754483) (.leaf 8823383156754545) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754488) (.leaf 8823383156754553) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754499) (.leaf 8823383156754561) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))
def genLagTree_4 : NatTree8 := (.node (.node (.node (.leaf 8823383156754433) (.leaf 7129081589833861) (.leaf 4250528546532472) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685640) (.leaf 8823380703685704) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865685) (.leaf 8823380703685712) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758068073184794) (.leaf 8823380703685720) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685664) (.leaf 8823380703685728) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416009) (.leaf 4250529023518064) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8395410936471663) (.leaf 4250528546532456) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416013) (.leaf 4250529023518080) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754432) (.leaf 7129081589833843) (.leaf 8395410936471606) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865668) (.leaf 8641761788104744) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865687) (.leaf 8641761788104746) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865682) (.leaf 8641761788104748) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865692) (.leaf 8641761788104750) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416015) (.leaf 8395410936471603) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8395410936471671) (.leaf 8395410936471604) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416019) (.leaf 8395410936471605) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823380703685634) (.leaf 7129082778628733) (.leaf 4250528546532474) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685642) (.leaf 8823380703685706) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865689) (.leaf 8823380703685714) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758066884389912) (.leaf 8823380703685722) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685666) (.leaf 8823380703685730) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416017) (.leaf 4250529023518066) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8395410936471679) (.leaf 4250528546532458) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416021) (.leaf 4250529023518082) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8784419194865671) (.leaf 7129081589833837) (.leaf 4453799057695300) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865669) (.leaf 8641761788104759) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865679) (.leaf 8641761788104761) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865695) (.leaf 8641761788104763) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865693) (.leaf 8641761788104765) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416023) (.leaf 4453798132625471) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8395410936471657) (.leaf 4453798132625473) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416027) (.leaf 4453798132625478) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8784419194865673) (.leaf 7129082778628739) (.leaf 8190216147517038) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758068073184782) (.leaf 3758068073184846) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685652) (.leaf 3758068073184854) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865697) (.leaf 3758068073184862) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758068073184806) (.leaf 3758068073184870) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416025) (.leaf 8190216624502662) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8395410936471665) (.leaf 8190216147517054) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416029) (.leaf 8190216624502646) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8784419194865675) (.leaf 7129081589833845) (.leaf 4453798132625472) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865670) (.leaf 8641761788104760) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865680) (.leaf 8641761788104762) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865699) (.leaf 8641761788104764) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865694) (.leaf 8641761788104766) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416031) (.leaf 4453798132625475) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8395410936471673) (.leaf 4453798132625477) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416035) (.leaf 4453799057695298) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8784419194865677) (.leaf 7129081589833851) (.leaf 8190214958722156) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758066884389900) (.leaf 3758066884389964) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685654) (.leaf 3758066884389972) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865701) (.leaf 3758066884389980) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758066884389924) (.leaf 3758066884389988) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416033) (.leaf 8190215435707780) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8395410936471681) (.leaf 8190214958722172) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416037) (.leaf 8190215435707764) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8784419194865667) (.leaf 8641761788104743) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865683) (.leaf 8641761788104745) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865681) (.leaf 8641761788104747) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865691) (.leaf 8641761788104749) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416007) (.leaf 8395410936471599) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8395410936471655) (.leaf 8395410936471600) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8414892917416011) (.leaf 8395410936471601) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7129081589833835) (.leaf 8395410936471602) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))
def genLagTree_5 : NatTree8 := (.node (.node (.node (.leaf 8823383156754432) (.leaf 7822827302915135) (.leaf 8823380703685759) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685639) (.leaf 8823380703685703) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754448) (.leaf 8823380703685711) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685655) (.leaf 8823380703685719) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685663) (.leaf 8823380703685727) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754472) (.leaf 8823380703685735) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822827302915119) (.leaf 8823380703685743) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822827302915127) (.leaf 8823380703685751) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754434) (.leaf 7822827302915138) (.leaf 8823383156754562) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754442) (.leaf 8823383156754506) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629202) (.leaf 8823383156754514) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754458) (.leaf 8823383156754522) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754466) (.leaf 8823383156754530) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754473) (.leaf 8823383156754538) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972722) (.leaf 8823383156754546) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972730) (.leaf 8823383156754554) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823380703685633) (.leaf 7822825394972737) (.leaf 8823380703685761) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685641) (.leaf 8823380703685705) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218961) (.leaf 8823380703685713) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685657) (.leaf 8823380703685721) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685665) (.leaf 8823380703685729) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754474) (.leaf 8823380703685737) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822827302915121) (.leaf 8823380703685745) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822827302915129) (.leaf 8823380703685753) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754435) (.leaf 7822825394972740) (.leaf 8823383156754564) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754444) (.leaf 8823383156754508) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754452) (.leaf 8823383156754516) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754459) (.leaf 8823383156754524) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754468) (.leaf 8823383156754532) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754475) (.leaf 8823383156754540) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972724) (.leaf 8823383156754548) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972732) (.leaf 8823383156754556) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754436) (.leaf 7822827302915139) (.leaf 8823380703685763) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685643) (.leaf 8823380703685707) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685651) (.leaf 8823380703685715) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754460) (.leaf 8823380703685723) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685667) (.leaf 8823380703685731) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754476) (.leaf 8823380703685739) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822827302915123) (.leaf 8823380703685747) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822827302915131) (.leaf 8823380703685755) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6329688369629190) (.leaf 7822827302915142) (.leaf 8823383156754566) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754446) (.leaf 8823383156754510) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754454) (.leaf 8823383156754518) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629214) (.leaf 8823383156754526) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754470) (.leaf 8823383156754534) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754477) (.leaf 8823383156754542) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972726) (.leaf 8823383156754550) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972734) (.leaf 8823383156754558) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6329690747218949) (.leaf 7822825394972741) (.leaf 8823380703685765) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685645) (.leaf 8823380703685709) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685653) (.leaf 8823380703685717) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218973) (.leaf 8823380703685725) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823380703685669) (.leaf 8823380703685733) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754478) (.leaf 8823380703685741) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822827302915125) (.leaf 8823380703685749) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822827302915133) (.leaf 8823380703685757) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754440) (.leaf 8823383156754504) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754447) (.leaf 8823383156754512) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754456) (.leaf 8823383156754520) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754464) (.leaf 8823383156754528) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754471) (.leaf 8823383156754536) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972720) (.leaf 8823383156754544) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972728) (.leaf 8823383156754552) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972736) (.leaf 8823383156754560) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))
def genLagTree_6 : NatTree8 := (.node (.node (.node (.leaf 7837979162875904) (.leaf 6329688369629240) (.leaf 6606226541937024) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754440) (.leaf 6606226079402056) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754460) (.leaf 6606226079402064) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754468) (.leaf 6606226541936984) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754452) (.leaf 6606226541936992) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458734) (.leaf 6606226079402088) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629232) (.leaf 6606226079402096) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629248) (.leaf 6606226541937016) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 7837979162875905) (.leaf 6329688369629241) (.leaf 6606226079402089) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875913) (.leaf 6606226079402081) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754461) (.leaf 6606226541936985) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754469) (.leaf 6606226541936977) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754453) (.leaf 6606226079402057) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458729) (.leaf 6606226079402113) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218993) (.leaf 6606226541937017) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629249) (.leaf 6606226541937009) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 7837979162875906) (.leaf 6329690747219002) (.leaf 6606226079402090) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875914) (.leaf 6606226079402082) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754462) (.leaf 6606226541936986) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754470) (.leaf 6606226541936978) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754454) (.leaf 6606226079402058) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253612) (.leaf 6606226079402114) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218994) (.leaf 6606226541937018) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747219010) (.leaf 6606226541937010) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754435) (.leaf 6329688369629246) (.leaf 6606226541936995) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972683) (.leaf 6606226079402091) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754463) (.leaf 6606226079402099) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754447) (.leaf 6606226541937019) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754455) (.leaf 6606226541937027) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253611) (.leaf 6606226079402059) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629238) (.leaf 6606226079402067) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329689557843526) (.leaf 6606226541936987) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 7822825394972676) (.leaf 6329690747219005) (.leaf 6606226541936996) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972684) (.leaf 6606226079402092) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754464) (.leaf 6606226079402100) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754448) (.leaf 6606226541937020) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754456) (.leaf 6606226541937028) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253610) (.leaf 6606226079402060) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218997) (.leaf 6606226079402068) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329689557843525) (.leaf 6606226541936988) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 7837979162875909) (.leaf 6329687180253756) (.leaf 6606226079402061) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068749) (.leaf 6606226079402117) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754465) (.leaf 6606226541937021) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754449) (.leaf 6606226541937013) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754457) (.leaf 6606226079402093) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253613) (.leaf 6606226079402085) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218996) (.leaf 6606226541936989) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747219012) (.leaf 6606226541936981) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8807746238068742) (.leaf 6329687180253755) (.leaf 6606226079402062) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068750) (.leaf 6606226079402118) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754466) (.leaf 6606226541937022) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754450) (.leaf 6606226541937014) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754458) (.leaf 6606226079402094) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458728) (.leaf 6606226079402086) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629235) (.leaf 6606226541936990) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629251) (.leaf 6606226541936982) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754439) (.leaf 6606226079402055) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754459) (.leaf 6606226079402063) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754467) (.leaf 6606226541936983) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754451) (.leaf 6606226541936991) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458727) (.leaf 6606226079402087) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629231) (.leaf 6606226079402095) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629247) (.leaf 6606226541937015) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629239) (.leaf 6606226541937023) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))
def genLagTree_7 : NatTree8 := (.node (.node (.node (.leaf 7822825394972672) (.leaf 6251760501590078) (.leaf 4250530999601240) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972680) (.leaf 4250530999601264) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754450) (.leaf 4250531476586856) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253590) (.leaf 4250530999601280) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458726) (.leaf 4250531476586872) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865715) (.leaf 4250531476586832) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865705) (.leaf 4250530999601224) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3797033243609155) (.leaf 4250531476586848) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754433) (.leaf 6251760501590073) (.leaf 4250531476586881) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754441) (.leaf 4250530999601225) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754447) (.leaf 4250530999601233) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253593) (.leaf 4250530999601241) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458721) (.leaf 4250530999601249) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865712) (.leaf 4250531476586857) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865707) (.leaf 4250531476586865) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3797033243609153) (.leaf 4250531476586873) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 7822825394972674) (.leaf 6251762879179836) (.leaf 4250530999601242) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972682) (.leaf 4250530999601266) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754448) (.leaf 4250531476586858) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458708) (.leaf 4250530999601282) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253604) (.leaf 4250531476586874) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865716) (.leaf 4250531476586834) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865709) (.leaf 4250530999601226) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3797033243609157) (.leaf 4250531476586850) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 7837979162875907) (.leaf 6251760501590072) (.leaf 4250531476586867) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875915) (.leaf 4250530999601243) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458707) (.leaf 4250530999601251) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754461) (.leaf 4250530999601227) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253603) (.leaf 4250530999601235) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865713) (.leaf 4250531476586875) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865704) (.leaf 4250531476586883) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3797033243609158) (.leaf 4250531476586859) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 7837979162875908) (.leaf 6251762879179837) (.leaf 4250530999601228) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068748) (.leaf 4250530999601284) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458714) (.leaf 4250531476586876) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754462) (.leaf 4250530999601268) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253602) (.leaf 4250531476586860) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865717) (.leaf 4250531476586852) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865706) (.leaf 4250530999601244) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3797034432404034) (.leaf 4250531476586836) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 7837979162875909) (.leaf 6251760501590074) (.leaf 4250531476586869) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875917) (.leaf 4250530999601245) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458709) (.leaf 4250530999601253) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754459) (.leaf 4250530999601229) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253605) (.leaf 4250530999601237) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865714) (.leaf 4250531476586877) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865708) (.leaf 4250531476586885) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3797034432404036) (.leaf 4250531476586861) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 7837979162875910) (.leaf 6251760501590075) (.leaf 4250530999601230) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068750) (.leaf 4250530999601286) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253592) (.leaf 4250531476586878) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754460) (.leaf 4250530999601270) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458720) (.leaf 4250531476586862) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865718) (.leaf 4250531476586854) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865710) (.leaf 4250530999601246) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3797033243609152) (.leaf 4250531476586838) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754439) (.leaf 4250530999601223) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754449) (.leaf 4250530999601231) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253591) (.leaf 4250530999601239) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458719) (.leaf 4250530999601247) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865711) (.leaf 4250531476586855) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8784419194865703) (.leaf 4250531476586863) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3797033243609151) (.leaf 4250531476586871) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6251760501590071) (.leaf 4250531476586879) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))
def genLagTree_8 : NatTree8 := (.node (.node (.node (.leaf 6606226079401984) (.leaf 8823383156754480) (.leaf 7837980087945846) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754464) (.leaf 7837979162875976) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972688) (.leaf 7837979162876002) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972696) (.leaf 7837980087945816) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754440) (.leaf 7837980087945810) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629224) (.leaf 7837979162876012) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754496) (.leaf 7837979162876038) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629240) (.leaf 7837980087945852) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6606226079401985) (.leaf 8823383156754486) (.leaf 7837979162876019) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875937) (.leaf 7837979162875977) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875921) (.leaf 7837980087945823) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068761) (.leaf 7837980087945817) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875913) (.leaf 7837979162875983) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629230) (.leaf 7837979162876013) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967379014) (.leaf 7837980087945859) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629246) (.leaf 7837980087945853) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6606226079401986) (.leaf 8823383156754485) (.leaf 7837979162876020) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875938) (.leaf 7837979162875978) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068754) (.leaf 7837980087945824) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068762) (.leaf 7837980087945818) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875914) (.leaf 7837979162875984) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218989) (.leaf 7837979162876014) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823381967379013) (.leaf 7837980087945860) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747219005) (.leaf 7837980087945854) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754459) (.leaf 8823383156754483) (.leaf 7837980087945841) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972707) (.leaf 7837979162875979) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754451) (.leaf 7837979162876005) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754435) (.leaf 7837980087945819) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972683) (.leaf 7837980087945813) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218987) (.leaf 7837979162876007) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754499) (.leaf 7837979162876033) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747219003) (.leaf 7837980087945847) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 7822825394972700) (.leaf 8823383156754484) (.leaf 7837980087945842) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972708) (.leaf 7837979162875980) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754452) (.leaf 7837979162876006) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972676) (.leaf 7837980087945820) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972684) (.leaf 7837980087945814) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218988) (.leaf 7837979162876008) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754500) (.leaf 7837979162876034) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747219004) (.leaf 7837980087945848) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 7837979162875933) (.leaf 8823381967378994) (.leaf 7837979162876015) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068773) (.leaf 7837979162875981) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875925) (.leaf 7837980087945827) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875909) (.leaf 7837980087945821) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068749) (.leaf 7837979162875987) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218986) (.leaf 7837979162876009) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754498) (.leaf 7837980087945855) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747219002) (.leaf 7837980087945849) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8807746238068766) (.leaf 8823381967378993) (.leaf 7837979162876016) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068774) (.leaf 7837979162875982) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875926) (.leaf 7837980087945828) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068742) (.leaf 7837980087945822) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068750) (.leaf 7837979162875988) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629225) (.leaf 7837979162876010) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754497) (.leaf 7837980087945856) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629241) (.leaf 7837980087945850) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754463) (.leaf 7837979162875975) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754447) (.leaf 7837979162876001) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972695) (.leaf 7837980087945815) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754439) (.leaf 7837980087945809) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629223) (.leaf 7837979162876011) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754495) (.leaf 7837979162876037) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629239) (.leaf 7837980087945851) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754479) (.leaf 7837980087945845) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))
def genLagTree_9 : NatTree8 := (.node (.node (.node (.leaf 6329688369629184) (.leaf 3758069337458742) (.leaf 3758069337458806) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458702) (.leaf 3758069337458766) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875920) (.leaf 3758069337458774) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068760) (.leaf 3758069337458782) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 2757512632383526) (.leaf 3758069337458790) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754488) (.leaf 3758069337458814) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458753) (.leaf 3758069337458822) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754472) (.leaf 3758069337458798) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754433) (.leaf 3758069337458736) (.leaf 3758069337458801) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458697) (.leaf 3758069337458761) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875921) (.leaf 3758069337458769) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875929) (.leaf 3758069337458777) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458721) (.leaf 3758069337458785) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754489) (.leaf 3758069337458809) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458758) (.leaf 3758069337458817) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754473) (.leaf 3758069337458793) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6329688369629186) (.leaf 3758070526253621) (.leaf 3758070526253684) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253580) (.leaf 3758070526253644) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875922) (.leaf 3758070526253652) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068762) (.leaf 3758070526253660) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 2757511707765284) (.leaf 3758070526253668) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754490) (.leaf 3758070526253692) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253636) (.leaf 3758070526253700) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754474) (.leaf 3758070526253676) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754437) (.leaf 3758069337458739) (.leaf 3758070526253683) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253579) (.leaf 3758070526253643) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754451) (.leaf 3758070526253651) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875933) (.leaf 3758070526253659) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 2772666532891171) (.leaf 3758070526253667) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754491) (.leaf 3758070526253691) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458755) (.leaf 3758070526253699) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754475) (.leaf 3758070526253675) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754438) (.leaf 3758070526253618) (.leaf 3758070526253682) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253578) (.leaf 3758070526253642) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972692) (.leaf 3758070526253650) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875934) (.leaf 3758070526253658) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3742434664790562) (.leaf 3758070526253666) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754492) (.leaf 3758070526253690) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458757) (.leaf 3758070526253698) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754476) (.leaf 3758070526253674) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754435) (.leaf 3758069337458740) (.leaf 3758070526253685) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253581) (.leaf 3758070526253645) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754453) (.leaf 3758070526253653) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875931) (.leaf 3758070526253661) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 2772666532891173) (.leaf 3758070526253669) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754493) (.leaf 3758070526253693) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758070526253634) (.leaf 3758070526253701) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754477) (.leaf 3758070526253677) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754436) (.leaf 3758069337458737) (.leaf 3758069337458800) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458696) (.leaf 3758069337458760) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972694) (.leaf 3758069337458768) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875932) (.leaf 3758069337458776) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3742433475995680) (.leaf 3758069337458784) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754494) (.leaf 3758069337458808) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458752) (.leaf 3758069337458816) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754478) (.leaf 3758069337458792) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 3758069337458695) (.leaf 3758069337458759) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875919) (.leaf 3758069337458767) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875927) (.leaf 3758069337458775) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458719) (.leaf 3758069337458783) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754487) (.leaf 3758069337458807) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458751) (.leaf 3758069337458815) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754471) (.leaf 3758069337458791) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 3758069337458735) (.leaf 3758069337458799) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))
def genLagTree_10 : NatTree8 := (.node (.node (.node (.leaf 4250530999601152) (.leaf 7822825394972704) (.leaf 7822825394972771) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972720) (.leaf 7822825394972744) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629200) (.leaf 7822827302915183) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218968) (.leaf 7822825394972764) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972736) (.leaf 7822827302915203) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754472) (.leaf 7822827302915176) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972680) (.leaf 7822825394972751) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629240) (.leaf 7822827302915196) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8700207730937873) (.leaf 8823383156754470) (.leaf 7822827302915174) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754483) (.leaf 7822825394972745) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8700207730937857) (.leaf 7822825394972786) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218966) (.leaf 7822825394972765) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875971) (.leaf 7822825394972806) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875945) (.leaf 7822827302915177) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875915) (.leaf 7822827302915154) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 5344286489163838) (.leaf 7822827302915197) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6699094387879954) (.leaf 7822825394972709) (.leaf 7822825394972773) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972724) (.leaf 7822825394972746) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7453359129710594) (.leaf 7822827302915185) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629205) (.leaf 7822825394972766) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068804) (.leaf 7822827302915205) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875946) (.leaf 7822827302915178) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068748) (.leaf 7822825394972753) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 5344284639927357) (.leaf 7822827302915198) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6606226079401987) (.leaf 7837979162875937) (.leaf 7822827302915168) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875953) (.leaf 7822825394972747) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629203) (.leaf 7822825394972788) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6606226079402011) (.leaf 7822825394972759) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807747163138630) (.leaf 7822825394972800) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972715) (.leaf 7822827302915179) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754441) (.leaf 7822827302915156) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 5329133052529723) (.leaf 7822827302915191) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6606226079401988) (.leaf 8807746238068770) (.leaf 7822825394972767) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068786) (.leaf 7822825394972748) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629204) (.leaf 7822827302915187) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8545762175469596) (.leaf 7822825394972760) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837980087945797) (.leaf 7822827302915199) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972716) (.leaf 7822827302915180) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972682) (.leaf 7822825394972755) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 5329133052529724) (.leaf 7822827302915192) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6729401329014813) (.leaf 7837980087945764) (.leaf 7822827302915170) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875957) (.leaf 7822825394972749) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629210) (.leaf 7822825394972790) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7591628487446533) (.leaf 7822825394972761) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972738) (.leaf 7822825394972802) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068781) (.leaf 7822827302915181) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875917) (.leaf 7822827302915158) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6314056009038906) (.leaf 7822827302915193) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 5482554841200670) (.leaf 8807747163138595) (.leaf 7822825394972769) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068790) (.leaf 7822825394972750) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218969) (.leaf 7822827302915189) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6560284400087046) (.leaf 7822825394972762) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754497) (.leaf 7822827302915201) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068782) (.leaf 7822827302915182) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068750) (.leaf 7822825394972757) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6314053631449145) (.leaf 7822827302915194) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754479) (.leaf 7822825394972743) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754447) (.leaf 7822825394972784) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218967) (.leaf 7822825394972763) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754495) (.leaf 7822825394972804) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754471) (.leaf 7822827302915175) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754439) (.leaf 7822827302915152) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629239) (.leaf 7822827302915195) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754463) (.leaf 7822827302915172) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))
def genLagTree_11 : NatTree8 := (.node (.node (.node (.leaf 3758069337458688) (.leaf 5329134901766176) (.leaf 6329688369629280) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629192) (.leaf 6329688369629256) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6606226079402000) (.leaf 6329688369629264) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068796) (.leaf 6329688369629304) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 5329134901766208) (.leaf 6329688369629312) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972712) (.leaf 6329688369629288) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629232) (.leaf 6329688369629296) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972692) (.leaf 6329688369629272) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754437) (.leaf 6329688369629217) (.leaf 6329688369629286) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629198) (.leaf 6329688369629262) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6606226079402013) (.leaf 6329688369629270) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875965) (.leaf 6329688369629310) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629249) (.leaf 6329688369629318) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754473) (.leaf 6329688369629294) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 5329133052529713) (.leaf 6329688369629302) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754453) (.leaf 6329688369629278) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6329688369629190) (.leaf 5329133052529698) (.leaf 6329690747219045) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218957) (.leaf 6329690747219021) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6606226079402014) (.leaf 6329690747219029) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068798) (.leaf 6329690747219069) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 5329133052529730) (.leaf 6329690747219077) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972714) (.leaf 6329690747219053) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 5329133052529714) (.leaf 6329690747219061) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972694) (.leaf 6329690747219037) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754435) (.leaf 5344286489163814) (.leaf 6329690747219043) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218955) (.leaf 6329690747219019) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754487) (.leaf 6329690747219027) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6606226079402011) (.leaf 6329690747219067) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 5344285564997190) (.leaf 6329690747219075) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875947) (.leaf 6329690747219051) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 5344286489163830) (.leaf 6329690747219059) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875927) (.leaf 6329690747219035) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6329688369629188) (.leaf 6314056009038885) (.leaf 6329690747219044) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218956) (.leaf 6329690747219020) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972728) (.leaf 6329690747219028) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6606226079402012) (.leaf 6329690747219068) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6314056934108741) (.leaf 6329690747219076) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068780) (.leaf 6329690747219052) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 5344284639927349) (.leaf 6329690747219060) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068760) (.leaf 6329690747219036) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8823383156754433) (.leaf 5344287414233636) (.leaf 6329690747219042) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329690747218954) (.leaf 6329690747219018) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754489) (.leaf 6329690747219026) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6606226079402001) (.leaf 6329690747219066) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 5344284639927364) (.leaf 6329690747219074) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875949) (.leaf 6329690747219050) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6314056009038900) (.leaf 6329690747219058) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875929) (.leaf 6329690747219034) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6329688369629186) (.leaf 6314054556518947) (.leaf 6329688369629281) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629193) (.leaf 6329688369629257) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7822825394972730) (.leaf 6329688369629265) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6606226079402002) (.leaf 6329688369629305) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6314053631449155) (.leaf 6329688369629313) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068782) (.leaf 6329688369629289) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6314053631449139) (.leaf 6329688369629297) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8807746238068762) (.leaf 6329688369629273) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 6329688369629191) (.leaf 6329688369629255) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6606226079401999) (.leaf 6329688369629263) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 7837979162875963) (.leaf 6329688369629303) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629247) (.leaf 6329688369629311) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754471) (.leaf 6329688369629287) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629231) (.leaf 6329688369629295) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 8823383156754451) (.leaf 6329688369629271) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6329688369629215) (.leaf 6329688369629279) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))
def lagBaseNegMaskTree : NatTree8 := (.node (.node (.node (.leaf 0) (.leaf 4) (.leaf 4) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.leaf 0) (.leaf 0) (.node (.leaf 96) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 68) (.leaf 68) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 80) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.leaf 0) (.node (.leaf 0) (.leaf 16) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 64) (.leaf 16) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.leaf 0) (.node (.leaf 96) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 96) (.leaf 68) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.leaf 0) (.leaf 0) (.node (.leaf 16) (.leaf 80) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 80) (.leaf 4) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 112) (.leaf 64) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.leaf 0) (.leaf 0) (.node (.leaf 0) (.leaf 68) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.leaf 0) (.node (.leaf 0) (.leaf 80) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 32) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 84) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 16) (.leaf 84) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.leaf 0) (.leaf 0) (.node (.leaf 80) (.leaf 64) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 4) (.leaf 4) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 64) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 80) (.leaf 16) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 16) (.leaf 64) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 32) (.leaf 100) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 96) (.leaf 96) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 96) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 32) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 100) (.leaf 100) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 96) (.leaf 112) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 32) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 32) (.leaf 112) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 96) (.leaf 4) (.leaf 112) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 96) (.leaf 96) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 96) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 112) (.leaf 100) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 32) (.leaf 32) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 96) (.leaf 32) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 112) (.leaf 112) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 112) (.leaf 100) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 84) (.leaf 64) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.leaf 0) (.leaf 0) (.node (.leaf 64) (.leaf 4) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 64) (.leaf 64) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 16) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 64) (.leaf 64) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 64) (.leaf 84) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))) (.node (.leaf 0) (.leaf 0) (.leaf 0) (.node (.leaf 68) (.leaf 68) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.leaf 0) (.node (.leaf 80) (.leaf 80) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 80) (.leaf 64) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 84) (.leaf 84) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))))

def genLagTree (r : Fin 12) : NatTree8 :=
  match r.1 with
  | 0 => genLagTree_0 | 1 => genLagTree_1 | 2 => genLagTree_2 | 3 => genLagTree_3
  | 4 => genLagTree_4 | 5 => genLagTree_5 | 6 => genLagTree_6 | 7 => genLagTree_7
  | 8 => genLagTree_8 | 9 => genLagTree_9 | 10 => genLagTree_10 | _ => genLagTree_11

def genLagLp (r : Fin 12) (L : ℕ) : ℕ := ((genLagTree r).get L) % 256
def genLagMap8 (r : Fin 12) (L : ℕ) : ℕ := (((genLagTree r).get L) / 256) % 16777216
def genLagEMap (r : Fin 12) (L : ℕ) : ℕ := ((genLagTree r).get L) / 4294967296

def genPerm1080Nat (r : Fin 12) (k : ℕ) : ℕ :=
  let L := k / 8
  let j := k % 8
  genLagLp r L * 8 + (genLagMap8 r L / (8 ^ j)) % 8

/-- Precomputed O(1) lookup for `tripleProdBaseSign (lagGens L) e == -1` (`e ∈ 1..7`)! -/
def lagBaseNeg (L e : ℕ) : Bool :=
  (lagBaseNegMaskTree.get L / (2 ^ (e - 1))) % 2 == 1

def checkLagBaseNeg : Bool :=
  allRangePow2 8 0 135 fun L =>
    if hL : L < 135 then
      let t := lagGens ⟨L, hL⟩
      allRangePow2 3 1 8 fun e =>
        if he : e < 8 then
          lagBaseNeg L e == (tripleProdBaseSign t.1 t.2.1 t.2.2 ⟨e, he⟩ == -1)
        else true
    else true

lemma checkLagBaseNeg_true : checkLagBaseNeg = true := by rfl

lemma lagBaseNeg_eq (L : Fin 135) (e : Fin 7) :
    lagBaseNeg L.1 e.succ.1 = (tripleProdBaseSign (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ == -1) := by
  have h1 := allRangePow2_spec 8 0 135 _ checkLagBaseNeg_true L.1 (Nat.zero_le _) L.2 (by omega)
  simp only [L.2, ↓reduceDIte] at h1
  have h2 := allRangePow2_spec 3 1 8 _ h1 e.succ.1 (Nat.succ_le_succ (Nat.zero_le _)) e.succ.2 (by omega)
  simp only [e.succ.2, ↓reduceDIte, beq_iff_eq] at h2
  exact h2

def tripleSignNeg (j e : ℕ) (baseNeg : Bool) : Bool :=
  let b1 := (e % 2 == 1) && (j % 2 == 1)
  let b2 := ((e / 2) % 2 == 1) && ((j / 2) % 2 == 1)
  let b3 := (e / 4 == 1) && (j / 4 == 1)
  xor (xor (xor b1 b2) b3) baseNeg

lemma mul_sgnInt_eq (b1 b2 : Bool) :
    (if b1 then (-1 : ℤ) else 1) * (if b2 then (-1 : ℤ) else 1) = if xor b1 b2 then -1 else 1 := by
  cases b1 <;> cases b2 <;> decide

lemma bit_boolSign_eq (e j : ℕ) (h : j < 2) :
    (if e % 2 == 1 then boolSign (j == 0) else (1 : ℤ)) =
      if ((e % 2 == 1) && (j == 1)) then -1 else 1 := by
  have h2 : j = 0 ∨ j = 1 := by omega
  rcases h2 with rfl | rfl <;> cases (e % 2 == 1) <;> decide

lemma tripleProdSign_eq_sgn (j : Fin 8) (g₁ g₂ g₃ : Fin 64) (e : Fin 8) :
    tripleProdSign (j.1 % 2 == 0) ((j.1 / 2) % 2 == 0) (j.1 / 4 == 0) g₁ g₂ g₃ e =
      if tripleSignNeg j.1 e.1 (tripleProdBaseSign g₁ g₂ g₃ e == -1) then -1 else 1 := by
  unfold tripleProdSign tripleSignNeg
  have h1 := bit_boolSign_eq e.1 (j.1 % 2) (Nat.mod_lt _ (by decide))
  have h2 := bit_boolSign_eq (e.1 / 2) ((j.1 / 2) % 2) (Nat.mod_lt _ (by decide))
  have h3 : (if e.1 / 4 == 1 then boolSign (j.1 / 4 == 0) else (1 : ℤ)) =
      if ((e.1 / 4 == 1) && (j.1 / 4 == 1)) then -1 else 1 := by
    have hj := j.2
    have hcases : j.1 / 4 = 0 ∨ j.1 / 4 = 1 := by omega
    rcases hcases with hc | hc <;> rw [hc] <;> cases (e.1 / 4 == 1) <;> decide
  have hb : tripleProdBaseSign g₁ g₂ g₃ e = if (tripleProdBaseSign g₁ g₂ g₃ e == -1) then -1 else 1 := by
    rcases tripleProdBaseSign_pm g₁ g₂ g₃ e with h | h <;> rw [h] <;> decide
  dsimp only
  conv_lhs => rw [h1, h2, h3, hb]
  rw [mul_sgnInt_eq, mul_sgnInt_eq, mul_sgnInt_eq]

/-- Ultra-fast O(135×7) check per generator using precomputed `lagBaseNeg` (ZERO `pauliPhase` calls!). -/
def checkGenPerm1080_r (r : Fin 12) : Bool :=
  allRangePow2 8 0 135 fun L =>
    if hL : L < 135 then
      let t := lagGens ⟨L, hL⟩
      let Lp := genLagLp r L
      if hLp : Lp < 135 then
        let t' := lagGens ⟨Lp, hLp⟩
        let map8 := genLagMap8 r L
        let eMap := genLagEMap r L
        allRangePow2 3 1 8 fun e =>
          if he : e < 8 then
            let ep := (eMap / (8 ^ (e - 1))) % 8
            if hep : ep < 8 then
              let a := tripleProdIdx t.1 t.2.1 t.2.2 ⟨e, he⟩
              let a' := tripleProdIdx t'.1 t'.2.1 t'.2.2 ⟨ep, hep⟩
              let img := genStepNat r.1 a.1
              if (img.1 == a'.1) && (ep != 0) then
                let bn1 := lagBaseNeg L e
                let bn2 := lagBaseNeg Lp ep
                let diff := xor (xor bn1 img.2) bn2
                allRangePow2 3 0 8 fun j =>
                  let jp := (map8 / (8 ^ j)) % 8
                  xor (tripleSignNeg j e false) diff == tripleSignNeg jp ep false
              else false
            else false
          else true
      else false
    else true

lemma checkGenPerm1080_0 : checkGenPerm1080_r 0 = true := by rfl
lemma checkGenPerm1080_1 : checkGenPerm1080_r 1 = true := by rfl
lemma checkGenPerm1080_2 : checkGenPerm1080_r 2 = true := by rfl
lemma checkGenPerm1080_3 : checkGenPerm1080_r 3 = true := by rfl
lemma checkGenPerm1080_4 : checkGenPerm1080_r 4 = true := by rfl
lemma checkGenPerm1080_5 : checkGenPerm1080_r 5 = true := by rfl
lemma checkGenPerm1080_6 : checkGenPerm1080_r 6 = true := by rfl
lemma checkGenPerm1080_7 : checkGenPerm1080_r 7 = true := by rfl
lemma checkGenPerm1080_8 : checkGenPerm1080_r 8 = true := by rfl
lemma checkGenPerm1080_9 : checkGenPerm1080_r 9 = true := by rfl
lemma checkGenPerm1080_10 : checkGenPerm1080_r 10 = true := by rfl
lemma checkGenPerm1080_11 : checkGenPerm1080_r 11 = true := by rfl

lemma checkGenPerm1080_all (r : Fin 12) : checkGenPerm1080_r r = true := by
  fin_cases r
  · exact checkGenPerm1080_0
  · exact checkGenPerm1080_1
  · exact checkGenPerm1080_2
  · exact checkGenPerm1080_3
  · exact checkGenPerm1080_4
  · exact checkGenPerm1080_5
  · exact checkGenPerm1080_6
  · exact checkGenPerm1080_7
  · exact checkGenPerm1080_8
  · exact checkGenPerm1080_9
  · exact checkGenPerm1080_10
  · exact checkGenPerm1080_11

lemma genPerm1080Nat_lt (r : Fin 12) (k : Fin 1080) : genPerm1080Nat r k.1 < 1080 := by
  have hL : k.1 / 8 < 135 := by omega
  have h1 := allRangePow2_spec 8 0 135 _ (checkGenPerm1080_all r) (k.1 / 8) (Nat.zero_le _) hL (by omega)
  simp only [hL, ↓reduceDIte] at h1
  unfold genPerm1080Nat; dsimp only
  have hLp : genLagLp r (k.1 / 8) < 135 := by
    by_contra h; simp [h] at h1
  have hmod : (genLagMap8 r (k.1 / 8) / 8 ^ (k.1 % 8)) % 8 < 8 := Nat.mod_lt _ (by decide)
  omega

def genPerm1080 (r : Fin 12) (k : Fin 1080) : Fin 1080 :=
  ⟨genPerm1080Nat r k.1, genPerm1080Nat_lt r k⟩

lemma tripleProdSign_ne_zero (s1 s2 s3 : Bool) (g1 g2 g3 : Fin 64) (e : Fin 8) :
    tripleProdSign s1 s2 s3 g1 g2 g3 e ≠ 0 := by
  unfold tripleProdSign boolSign
  have h1 : (if e.1 % 2 == 1 then if s1 = true then (1 : ℤ) else -1 else 1) ≠ 0 := by
    cases (e.1 % 2 == 1) <;> cases s1 <;> decide
  have h2 : (if (e.1 / 2) % 2 == 1 then if s2 = true then (1 : ℤ) else -1 else 1) ≠ 0 := by
    cases ((e.1 / 2) % 2 == 1) <;> cases s2 <;> decide
  have h3 : (if e.1 / 4 == 1 then if s3 = true then (1 : ℤ) else -1 else 1) ≠ 0 := by
    cases (e.1 / 4 == 1) <;> cases s3 <;> decide
  have h4 : tripleProdBaseSign g1 g2 g3 e ≠ 0 := by
    rcases tripleProdBaseSign_pm g1 g2 g3 e with h | h <;> rw [h] <;> decide
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4

lemma stabVertInt_at_triple (L : Fin 135) (j : Fin 8) (e : Fin 7) :
    let t := lagGens L
    let a := (tripleProdIdx t.1 t.2.1 t.2.2 e.succ).pred (fun h =>
      Fin.succ_ne_zero e (tripleProdIdx_injective_of_valid (lagGens_valid L) (h.trans (tripleProdIdx_zero _ _ _).symm)))
    stabVertInt L j a = tripleProdSign (j.1 % 2 == 0) ((j.1 / 2) % 2 == 0) (j.1 / 4 == 0) t.1 t.2.1 t.2.2 e.succ := by
  intro t a
  unfold stabVertInt; dsimp only
  have ha : a.succ = tripleProdIdx t.1 t.2.1 t.2.2 e.succ := Fin.succ_pred _ _
  have hinj := tripleProdIdx_injective_of_valid (lagGens_valid L)
  rw [Finset.sum_eq_single e.succ]
  · have heq : (tripleProdIdx t.1 t.2.1 t.2.2 e.succ == a.succ) = true := by rw [ha]; simp
    change (if (tripleProdIdx t.1 t.2.1 t.2.2 e.succ == a.succ) = true then _ else _) = _
    simp only [heq, ↓reduceIte]; rfl
  · intro b _ hbe
    have hneq : tripleProdIdx t.1 t.2.1 t.2.2 b ≠ a.succ := by
      rw [ha]; exact fun h => hbe (hinj h)
    change (if (tripleProdIdx t.1 t.2.1 t.2.2 b == a.succ) = true then _ else _) = 0
    simp only [beq_false_of_ne hneq, Bool.false_eq_true, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ e.succ) h

lemma stabVertInt_eq_zero_of_not_in_span (L : Fin 135) (j : Fin 8) (a : Fin 63)
    (h : ∀ e : Fin 7, tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ ≠ a.succ) :
    stabVertInt L j a = 0 := by
  unfold stabVertInt
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases he0 : e = 0
  · subst he0
    have hneq : tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 0 ≠ a.succ := by
      rw [tripleProdIdx_zero]; exact (Fin.succ_ne_zero a).symm
    simp only [beq_false_of_ne hneq, Bool.false_eq_true, ↓reduceIte]
  · have hneq : tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e ≠ a.succ := by
      have := h (e.pred he0); rwa [Fin.succ_pred] at this
    simp only [beq_false_of_ne hneq, Bool.false_eq_true, ↓reduceIte]

lemma genStep_stabVerts (r : Fin 12) (k : Fin 1080) (a : Fin 63) :
    sgnReal (sgnBoolOf (genC3 r).1 a) * stabVerts k a =
      stabVerts (genPerm1080 r k) (permOf (genC3 r).1 a) := by
  let L : Fin 135 := ⟨k.1 / 8, by omega⟩
  let j : Fin 8 := ⟨k.1 % 8, by omega⟩
  have h1 := allRangePow2_spec 8 0 135 _ (checkGenPerm1080_all r) L.1 (Nat.zero_le _) L.2 (by omega)
  simp only [L.2, ↓reduceDIte] at h1
  have hLp : genLagLp r L.1 < 135 := by by_contra h; simp [h] at h1
  simp only [hLp, ↓reduceDIte] at h1
  let Lp : Fin 135 := ⟨genLagLp r L.1, hLp⟩
  let jpNat := (genLagMap8 r L.1 / 8 ^ j.1) % 8
  have hjp : jpNat < 8 := Nat.mod_lt _ (by decide)
  let jp : Fin 8 := ⟨jpNat, hjp⟩
  have hkpL : (⟨(genPerm1080 r k).1 / 8, by omega⟩ : Fin 135) = Lp := by
    apply Fin.ext; dsimp [genPerm1080, genPerm1080Nat, Lp, L, j, jpNat]
    have hm : (genLagMap8 r (k.1 / 8) / 8 ^ (k.1 % 8)) % 8 < 8 := Nat.mod_lt _ (by decide)
    omega
  have hkpj : (⟨(genPerm1080 r k).1 % 8, by omega⟩ : Fin 8) = jp := by
    apply Fin.ext; dsimp [genPerm1080, genPerm1080Nat, jp, L, j, jpNat]
    have hm : (genLagMap8 r (k.1 / 8) / 8 ^ (k.1 % 8)) % 8 < 8 := Nat.mod_lt _ (by decide)
    omega
  have hperm : permOf (genC3 r).1 a = (genStep63 r a).1 := by simp [genC3, genPermBool, permOf]
  have hsgn : sgnBoolOf (genC3 r).1 a = (genStep63 r a).2 := by simp [genC3, genPermBool, sgnBoolOf]
  simp only [stabVerts, hkpL, hkpj, hperm, hsgn]
  change sgnReal (genStep63 r a).2 * (stabVertInt L j a : ℝ) = (stabVertInt Lp jp (genStep63 r a).1 : ℝ)
  have himg_e : ∀ e : Fin 7,
      ∃ ep : Fin 7,
        (genStep63 r ((tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).pred (fun h =>
          Fin.succ_ne_zero e (tripleProdIdx_injective_of_valid (lagGens_valid L) (h.trans (tripleProdIdx_zero _ _ _).symm))))).1.succ =
          tripleProdIdx (lagGens Lp).1 (lagGens Lp).2.1 (lagGens Lp).2.2 ep.succ ∧
        (xor (genStepNat r.1 (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).1).2
          (tripleSignNeg j.1 e.succ.1 (tripleProdBaseSign (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ == -1))) =
          tripleSignNeg jp.1 ep.succ.1 (tripleProdBaseSign (lagGens Lp).1 (lagGens Lp).2.1 (lagGens Lp).2.2 ep.succ == -1) := by
    intro e
    have h2 := allRangePow2_spec 3 1 8 _ h1 e.succ.1 (Nat.succ_le_succ (Nat.zero_le _)) e.succ.2 (by omega)
    simp only [e.succ.2, ↓reduceDIte] at h2
    let epNat := (genLagEMap r L.1 / 8 ^ (e.succ.1 - 1)) % 8
    have hep : epNat < 8 := Nat.mod_lt _ (by decide)
    simp only [epNat, hep, ↓reduceDIte] at h2
    split at h2
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      have hj_ok := allRangePow2_spec 3 0 8 _ h2 j.1 (Nat.zero_le _) j.2 (by omega)
      simp only [beq_iff_eq] at hj_ok
      refine ⟨⟨epNat - 1, by omega⟩, ?_, ?_⟩
      · apply Fin.ext
        have heq_ep : (⟨epNat - 1, by omega⟩ : Fin 7).succ = ⟨epNat, hep⟩ := Fin.ext (by dsimp; omega)
        rw [heq_ep]
        simp only [genStep63, genStep, Fin.val_succ, Fin.val_pred]
        have hne_idx : tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ ≠ 0 :=
          fun h => Fin.succ_ne_zero e (tripleProdIdx_injective_of_valid (lagGens_valid L) (h.trans (tripleProdIdx_zero _ _ _).symm))
        have hsp : (((tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).pred hne_idx).succ).1 =
            (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).1 := by rw [Fin.succ_pred]
        have hne := genStepNat_ne_zero r ((tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).pred hne_idx)
        rw [hsp] at hne
        have hpos : 0 < (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).1 :=
          Nat.pos_of_ne_zero (fun h => hne_idx (Fin.ext h))
        rw [Nat.sub_add_cancel hpos]
        have hq : (genStepNat r.1 (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).1).1 =
            (tripleProdIdx (lagGens Lp).1 (lagGens Lp).2.1 (lagGens Lp).2.2 ⟨epNat, hep⟩).1 := hcond.1
        rw [hq] at hne ⊢
        omega
      · have heq_ep : (⟨epNat - 1, by omega⟩ : Fin 7).succ = ⟨epNat, hep⟩ := Fin.ext (by dsimp; omega)
        have hbn1 : lagBaseNeg L.1 e.succ.1 = (tripleProdBaseSign (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ == -1) :=
          lagBaseNeg_eq L e
        have hbn2 : lagBaseNeg Lp.1 epNat = (tripleProdBaseSign (lagGens Lp).1 (lagGens Lp).2.1 (lagGens Lp).2.2 (⟨epNat - 1, by omega⟩ : Fin 7).succ == -1) := by
          have h := lagBaseNeg_eq Lp ⟨epNat - 1, by omega⟩
          have hval : ((⟨epNat - 1, by omega⟩ : Fin 7).succ).1 = epNat := by dsimp; omega
          rwa [hval] at h
        rw [← hbn1, ← hbn2]
        have hts : ∀ (jv ev : ℕ) (bn : Bool), tripleSignNeg jv ev bn = xor (tripleSignNeg jv ev false) bn := by
          intro jv ev bn; unfold tripleSignNeg; cases bn <;> simp
        rw [hts j.1 e.succ.1, hts jp.1 ((⟨epNat - 1, by omega⟩ : Fin 7).succ).1]
        have hval_ep : ((⟨epNat - 1, by omega⟩ : Fin 7).succ).1 = epNat := by dsimp; omega
        rw [hval_ep]
        have hxor_alg : ∀ s t b1 b2 u : Bool, (xor t (xor (xor b1 s) b2) = u) → xor s (xor t b1) = xor u b2 := by
          intro s t b1 b2 u h; subst h; cases s <;> cases t <;> cases b1 <;> cases b2 <;> decide
        exact hxor_alg _ _ _ _ _ hj_ok
    · exact absurd h2 (by decide)
  have hint : (if (genStep63 r a).2 then -stabVertInt L j a else stabVertInt L j a) =
      stabVertInt Lp jp (genStep63 r a).1 := by
    by_cases hmem : ∃ e : Fin 7, tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ = a.succ
    · obtain ⟨e, he⟩ := hmem
      obtain ⟨ep, hep_idx, hep_sgn⟩ := himg_e e
      have ha_eq : a = (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).pred (fun h =>
          Fin.succ_ne_zero e (tripleProdIdx_injective_of_valid (lagGens_valid L) (h.trans (tripleProdIdx_zero _ _ _).symm))) := by
        apply Fin.succ_inj.mp; rw [Fin.succ_pred]; exact he.symm
      have ha'_eq : (genStep63 r a).1 = (tripleProdIdx (lagGens Lp).1 (lagGens Lp).2.1 (lagGens Lp).2.2 ep.succ).pred (fun h =>
          Fin.succ_ne_zero ep (tripleProdIdx_injective_of_valid (lagGens_valid Lp) (h.trans (tripleProdIdx_zero _ _ _).symm))) := by
        apply Fin.succ_inj.mp; rw [Fin.succ_pred, ha_eq]; exact hep_idx
      have hsgn_eq : (genStep63 r a).2 = (genStepNat r.1 (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).1).2 := by
        rw [he]; rfl
      rw [ha'_eq, stabVertInt_at_triple Lp jp ep, hsgn_eq]
      have hstL : stabVertInt L j a = tripleProdSign (j.1 % 2 == 0) ((j.1 / 2) % 2 == 0) (j.1 / 4 == 0) (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ := by
        rw [ha_eq]; exact stabVertInt_at_triple L j e
      rw [hstL, tripleProdSign_eq_sgn, tripleProdSign_eq_sgn, ← hep_sgn]
      cases (genStepNat r.1 (tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).1).2 <;>
        cases tripleSignNeg j.1 e.succ.1 (tripleProdBaseSign (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ == -1) <;> decide
    · push Not at hmem
      have hzero_l : stabVertInt L j a = 0 := stabVertInt_eq_zero_of_not_in_span L j a hmem
      rw [hzero_l, neg_zero, ite_self]
      symm
      refine stabVertInt_eq_zero_of_not_in_span Lp jp (genStep63 r a).1 fun ep0 hep0 => ?_
      let fMap : Fin 7 → Fin 63 := fun e =>
        (genStep63 r ((tripleProdIdx (lagGens L).1 (lagGens L).2.1 (lagGens L).2.2 e.succ).pred (fun h =>
          Fin.succ_ne_zero e (tripleProdIdx_injective_of_valid (lagGens_valid L) (h.trans (tripleProdIdx_zero _ _ _).symm))))).1
      let spanLp : Finset (Fin 63) := Finset.univ.image fun f : Fin 7 =>
        (tripleProdIdx (lagGens Lp).1 (lagGens Lp).2.1 (lagGens Lp).2.2 f.succ).pred (fun h =>
          Fin.succ_ne_zero f (tripleProdIdx_injective_of_valid (lagGens_valid Lp) (h.trans (tripleProdIdx_zero _ _ _).symm)))
      have hf_sub : Finset.univ.image fMap ⊆ spanLp := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨e, _, rfl⟩
        obtain ⟨ep, hep_idx, _⟩ := himg_e e
        refine Finset.mem_image.mpr ⟨ep, Finset.mem_univ ep, ?_⟩
        apply Fin.succ_inj.mp; rw [Fin.succ_pred]; exact hep_idx.symm
      have hf_inj : Function.Injective fMap := by
        intro e1 e2 heq
        have hp_inj : Function.Injective (fun x : Fin 63 => (genStep63 r x).1) := (permEquiv (genC3 r)).injective
        have h2 := congr_arg Fin.succ (hp_inj heq)
        rw [Fin.succ_pred, Fin.succ_pred] at h2
        exact Fin.succ_inj.mp (tripleProdIdx_injective_of_valid (lagGens_valid L) h2)
      have hsp_inj : Function.Injective (fun f : Fin 7 =>
          (tripleProdIdx (lagGens Lp).1 (lagGens Lp).2.1 (lagGens Lp).2.2 f.succ).pred (fun h =>
            Fin.succ_ne_zero f (tripleProdIdx_injective_of_valid (lagGens_valid Lp) (h.trans (tripleProdIdx_zero _ _ _).symm)))) := by
        intro f1 f2 h
        have h2 := congr_arg Fin.succ h
        rw [Fin.succ_pred, Fin.succ_pred] at h2
        exact Fin.succ_inj.mp (tripleProdIdx_injective_of_valid (lagGens_valid Lp) h2)
      have hcard_eq : (Finset.univ.image fMap).card = spanLp.card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_image_of_injective _ hsp_inj]
      have heq_set : Finset.univ.image fMap = spanLp := Finset.eq_of_subset_of_card_le hf_sub (le_of_eq hcard_eq.symm)
      have hmem_sp : (genStep63 r a).1 ∈ spanLp := by
        refine Finset.mem_image.mpr ⟨ep0, Finset.mem_univ ep0, ?_⟩
        apply Fin.succ_inj.mp; rw [Fin.succ_pred]; exact hep0
      rw [← heq_set] at hmem_sp
      rcases Finset.mem_image.mp hmem_sp with ⟨e0, _, he0⟩
      have hp_inj : Function.Injective (fun x : Fin 63 => (genStep63 r x).1) := (permEquiv (genC3 r)).injective
      have h2 := congr_arg Fin.succ (hp_inj he0)
      rw [Fin.succ_pred] at h2
      exact hmem e0 h2
  have hcast : (if (genStep63 r a).2 then (-stabVertInt L j a : ℝ) else (stabVertInt L j a : ℝ)) =
      (stabVertInt Lp jp (genStep63 r a).1 : ℝ) := by
    rw [← hint]; cases (genStep63 r a).2 <;> simp
  rw [← hcast]
  cases (genStep63 r a).2 <;> simp [sgnReal]

lemma actC3_gen_dot (r : Fin 12) (x : Fin 63 → ℝ) (k : Fin 1080) :
    ∑ a : Fin 63, actC3 (genC3 r) x a * stabVerts k a =
      ∑ a : Fin 63, x a * stabVerts (genPerm1080 r k) a := by
  have h1 : ∀ a : Fin 63, actC3 (genC3 r) x a * stabVerts k a =
      x (permEquiv (genC3 r) a) * stabVerts (genPerm1080 r k) (permEquiv (genC3 r) a) := by
    intro a
    rw [actC3, mul_comm (sgnReal _) (x _), mul_assoc, genStep_stabVerts r k a]
    rfl
  simp_rw [h1]
  exact Fintype.sum_equiv (permEquiv (genC3 r)) _ _ (fun _ => rfl)

lemma pauliPhase_zero_left (g : Fin 64) : pauliPhase 0 g = 0 := by
  have h : allRangePow2 6 0 64 (fun u => if hu : u < 64 then pauliPhase 0 ⟨u, hu⟩ == 0 else true) = true := by rfl
  have h1 := allRangePow2_spec 6 0 64 _ h g.1 (Nat.zero_le _) g.2 (by omega)
  simp only [g.2, ↓reduceDIte, beq_iff_eq] at h1
  exact h1

lemma pauliPhase_zero_right (g : Fin 64) : pauliPhase g 0 = 0 := by
  have h : allRangePow2 6 0 64 (fun u => if hu : u < 64 then pauliPhase ⟨u, hu⟩ 0 == 0 else true) = true := by rfl
  have h1 := allRangePow2_spec 6 0 64 _ h g.1 (Nat.zero_le _) g.2 (by omega)
  simp only [g.2, ↓reduceDIte, beq_iff_eq] at h1
  exact h1

/-- Fast O(134 + 135) proof that all 135 canonical Lagrangians have pairwise distinct 7-element spans! -/
lemma lagGens_strictMono : ∀ L1 L2 : Fin 135, L1.1 < L2.1 →
    tripleKey (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 <
      tripleKey (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 := by
  have hstep : allRangePow2 8 0 134 (fun i =>
      if hi : i + 1 < 135 then
        let t1 := lagGens ⟨i, by omega⟩
        let t2 := lagGens ⟨i + 1, hi⟩
        decide (tripleKey t1.1 t1.2.1 t1.2.2 < tripleKey t2.1 t2.2.1 t2.2.2)
      else true) = true := by rfl
  have hsucc : ∀ i (hi : i + 1 < 135),
      tripleKey (lagGens ⟨i, by omega⟩).1 (lagGens ⟨i, by omega⟩).2.1 (lagGens ⟨i, by omega⟩).2.2 <
      tripleKey (lagGens ⟨i + 1, hi⟩).1 (lagGens ⟨i + 1, hi⟩).2.1 (lagGens ⟨i + 1, hi⟩).2.2 := by
    intro i hi
    have h := allRangePow2_spec 8 0 134 _ hstep i (Nat.zero_le _) (by omega) (by omega)
    simp only [hi, ↓reduceDIte, decide_eq_true_eq] at h
    exact h
  intro L1 L2 hlt
  have hind : ∀ d (hd : L1.1 + d + 1 < 135),
      tripleKey (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 <
      tripleKey (lagGens ⟨L1.1 + d + 1, hd⟩).1 (lagGens ⟨L1.1 + d + 1, hd⟩).2.1 (lagGens ⟨L1.1 + d + 1, hd⟩).2.2 := by
    intro d
    induction d with
    | zero => intro hd; exact hsucc L1.1 hd
    | succ d ih =>
      intro hd
      exact lt_trans (ih (by omega)) (hsucc (L1.1 + d + 1) hd)
  have hEq : (⟨L1.1 + (L2.1 - L1.1 - 1) + 1, by omega⟩ : Fin 135) = L2 := Fin.ext (by dsimp; omega)
  have hres := hind (L2.1 - L1.1 - 1) (by omega)
  rwa [hEq] at hres

/-- Every canonical Lagrangian `lagGens L` is strictly lexicographically minimal in its 7-element span (`135` checks!). -/
lemma lagGens_canon_order (L : Fin 135) :
    let t := lagGens L
    (∀ e : Fin 7, t.1.1 ≤ (tripleProdIdx t.1 t.2.1 t.2.2 e.succ).1) ∧
    (∀ e : Fin 7, tripleProdIdx t.1 t.2.1 t.2.2 e.succ ≠ t.1 → t.2.1.1 ≤ (tripleProdIdx t.1 t.2.1 t.2.2 e.succ).1) ∧
    (∀ e : Fin 7, tripleProdIdx t.1 t.2.1 t.2.2 e.succ ≠ t.1 → tripleProdIdx t.1 t.2.1 t.2.2 e.succ ≠ t.2.1 →
      tripleProdIdx t.1 t.2.1 t.2.2 e.succ ≠ pauliXor t.1 t.2.1 → t.2.2.1 ≤ (tripleProdIdx t.1 t.2.1 t.2.2 e.succ).1) := by
  have hchk : allRangePow2 8 0 135 (fun i =>
      if hi : i < 135 then
        let t := lagGens ⟨i, hi⟩
        allRangePow2 3 1 8 fun e =>
          if he : e < 8 then
            let x := tripleProdIdx t.1 t.2.1 t.2.2 ⟨e, he⟩
            decide (t.1.1 ≤ x.1) &&
            (if x == t.1 then true else decide (t.2.1.1 ≤ x.1)) &&
            (if (x == t.1) || (x == t.2.1) || (x == pauliXor t.1 t.2.1) then true else decide (t.2.2.1 ≤ x.1))
          else true
      else true) = true := by rfl
  have h1 := allRangePow2_spec 8 0 135 _ hchk L.1 (Nat.zero_le _) L.2 (by omega)
  simp only [L.2, ↓reduceDIte] at h1
  refine ⟨?_, ?_, ?_⟩
  · intro e
    have h2 := allRangePow2_spec 3 1 8 _ h1 e.succ.1 (Nat.succ_le_succ (Nat.zero_le _)) e.succ.2 (by omega)
    simp only [e.succ.2, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h2.1.1
  · intro e hne1
    have h2 := allRangePow2_spec 3 1 8 _ h1 e.succ.1 (Nat.succ_le_succ (Nat.zero_le _)) e.succ.2 (by omega)
    simp only [e.succ.2, ↓reduceDIte, Bool.and_eq_true, beq_false_of_ne hne1, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
    exact h2.1.2
  · intro e hne1 hne2 hne3
    have h2 := allRangePow2_spec 3 1 8 _ h1 e.succ.1 (Nat.succ_le_succ (Nat.zero_le _)) e.succ.2 (by omega)
    simp only [e.succ.2, ↓reduceDIte, Bool.and_eq_true, beq_false_of_ne hne1, beq_false_of_ne hne2,
      beq_false_of_ne hne3, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
    exact h2.2

lemma stabVerts_injective : Function.Injective stabVerts := by
  intro k1 k2 heq
  let L1 : Fin 135 := ⟨k1.1 / 8, by omega⟩
  let j1 : Fin 8 := ⟨k1.1 % 8, by omega⟩
  let L2 : Fin 135 := ⟨k2.1 / 8, by omega⟩
  let j2 : Fin 8 := ⟨k2.1 % 8, by omega⟩
  -- Same support on Fin 63 implies identical 7-element spans, hence identical canonical triples, hence L1 = L2!
  have hspan_eq : ∀ e : Fin 7, ∃ f : Fin 7,
      tripleProdIdx (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 f.succ =
      tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 e.succ := by
    intro e
    let a := (tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 e.succ).pred (fun h =>
      Fin.succ_ne_zero e (tripleProdIdx_injective_of_valid (lagGens_valid L1) (h.trans (tripleProdIdx_zero _ _ _).symm)))
    have ha_s : a.succ = tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 e.succ := Fin.succ_pred _ _
    by_contra hall
    push Not at hall
    have hv1 : stabVerts k1 a ≠ 0 := by
      change (stabVertInt L1 j1 a : ℝ) ≠ 0
      rw [stabVertInt_at_triple L1 j1 e]
      exact Int.cast_ne_zero.mpr (tripleProdSign_ne_zero _ _ _ _ _ _ _)
    have hv2 : stabVerts k2 a = 0 := by
      change (stabVertInt L2 j2 a : ℝ) = 0
      have hz := stabVertInt_eq_zero_of_not_in_span L2 j2 a (fun f hf => hall f (hf.trans ha_s))
      simp [hz]
    exact hv1 (by rw [heq]; exact hv2)
  have hspan_eq' : ∀ f : Fin 7, ∃ e : Fin 7,
      tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 e.succ =
      tripleProdIdx (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 f.succ := by
    intro f
    let a := (tripleProdIdx (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 f.succ).pred (fun h =>
      Fin.succ_ne_zero f (tripleProdIdx_injective_of_valid (lagGens_valid L2) (h.trans (tripleProdIdx_zero _ _ _).symm)))
    have ha_s : a.succ = tripleProdIdx (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 f.succ := Fin.succ_pred _ _
    by_contra hall
    push Not at hall
    have hv2 : stabVerts k2 a ≠ 0 := by
      change (stabVertInt L2 j2 a : ℝ) ≠ 0
      rw [stabVertInt_at_triple L2 j2 f]
      exact Int.cast_ne_zero.mpr (tripleProdSign_ne_zero _ _ _ _ _ _ _)
    have hv1 : stabVerts k1 a = 0 := by
      change (stabVertInt L1 j1 a : ℝ) = 0
      have hz := stabVertInt_eq_zero_of_not_in_span L1 j1 a (fun e he => hall e (he.trans ha_s))
      simp [hz]
    exact hv2 (by rw [← heq]; exact hv1)
  have hL : L1 = L2 := by
    have ho1 := lagGens_canon_order L1
    have ho2 := lagGens_canon_order L2
    have h1_0 : tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 (0 : Fin 7).succ = (lagGens L1).1 := by
      simp [tripleProdIdx, pauliXor_zero_right]
    have h2_0 : tripleProdIdx (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 (0 : Fin 7).succ = (lagGens L2).1 := by
      simp [tripleProdIdx, pauliXor_zero_right]
    have h1_1 : tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 (1 : Fin 7).succ = (lagGens L1).2.1 := by
      simp [tripleProdIdx, pauliXor_zero_left, pauliXor_zero_right]
    have h2_1 : tripleProdIdx (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 (1 : Fin 7).succ = (lagGens L2).2.1 := by
      simp [tripleProdIdx, pauliXor_zero_left, pauliXor_zero_right]
    have h1_3 : tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 (3 : Fin 7).succ = (lagGens L1).2.2 := by
      simp [tripleProdIdx, pauliXor_self, pauliXor_zero_left]
    have h2_3 : tripleProdIdx (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 (3 : Fin 7).succ = (lagGens L2).2.2 := by
      simp [tripleProdIdx, pauliXor_self, pauliXor_zero_left]
    have hg1 : (lagGens L1).1 = (lagGens L2).1 := by
      obtain ⟨f, hf⟩ := hspan_eq 0; rw [h1_0] at hf
      obtain ⟨e, he⟩ := hspan_eq' 0; rw [h2_0] at he
      have hle1 := ho2.1 f; rw [hf] at hle1
      have hle2 := ho1.1 e; rw [he] at hle2
      exact Fin.ext (le_antisymm hle2 hle1)
    have hv1 := lagGens_valid L1; unfold isValidLagTriple at hv1; simp only [Bool.and_eq_true, bne_iff_ne] at hv1
    have hv2 := lagGens_valid L2; unfold isValidLagTriple at hv2; simp only [Bool.and_eq_true, bne_iff_ne] at hv2
    have hg2 : (lagGens L1).2.1 = (lagGens L2).2.1 := by
      obtain ⟨f, hf⟩ := hspan_eq 1; rw [h1_1] at hf
      obtain ⟨e, he⟩ := hspan_eq' 1; rw [h2_1] at he
      have hle1 := ho2.2.1 f (by rw [hf, ← hg1]; exact fun h => hv1.1.1.1.2 h.symm)
      rw [hf] at hle1
      have hle2 := ho1.2.1 e (by rw [he, hg1]; exact fun h => hv2.1.1.1.2 h.symm)
      rw [he] at hle2
      exact Fin.ext (le_antisymm hle2 hle1)
    have hg3 : (lagGens L1).2.2 = (lagGens L2).2.2 := by
      obtain ⟨f, hf⟩ := hspan_eq 3; rw [h1_3] at hf
      obtain ⟨e, he⟩ := hspan_eq' 3; rw [h2_3] at he
      have hle1 := ho2.2.2 f
        (by rw [hf, ← hg1]; exact fun h => hv1.1.1.2 h.symm)
        (by rw [hf, ← hg2]; exact fun h => hv1.1.2 h.symm)
        (by rw [hf, ← hg1, ← hg2]; exact fun h => hv1.2 h)
      rw [hf] at hle1
      have hle2 := ho1.2.2 e
        (by rw [he, hg1]; exact fun h => hv2.1.1.2 h.symm)
        (by rw [he, hg2]; exact fun h => hv2.1.2 h.symm)
        (by rw [he, hg1, hg2]; exact fun h => hv2.2 h)
      rw [he] at hle2
      exact Fin.ext (le_antisymm hle2 hle1)
    have hkey : tripleKey (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 =
        tripleKey (lagGens L2).1 (lagGens L2).2.1 (lagGens L2).2.2 := by rw [hg1, hg2, hg3]
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact absurd hkey (ne_of_lt (lagGens_strictMono L1 L2 hlt))
    · exact absurd hkey.symm (ne_of_lt (lagGens_strictMono L2 L1 hgt))
  have hj : j1 = j2 := by
    have hpt : ∀ e : Fin 7,
        tripleProdSign (j1.1 % 2 == 0) ((j1.1 / 2) % 2 == 0) (j1.1 / 4 == 0) (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 e.succ =
        tripleProdSign (j2.1 % 2 == 0) ((j2.1 / 2) % 2 == 0) (j2.1 / 4 == 0) (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 e.succ := by
      intro e
      let a := (tripleProdIdx (lagGens L1).1 (lagGens L1).2.1 (lagGens L1).2.2 e.succ).pred (fun h =>
        Fin.succ_ne_zero e (tripleProdIdx_injective_of_valid (lagGens_valid L1) (h.trans (tripleProdIdx_zero _ _ _).symm)))
      have hval := congr_fun heq a
      change (stabVertInt L1 j1 a : ℝ) = (stabVertInt L2 j2 a : ℝ) at hval
      rw [← hL, stabVertInt_at_triple L1 j1 e, stabVertInt_at_triple L1 j2 e] at hval
      exact_mod_cast hval
    have hbool_inj : ∀ b1 b2 : Bool, boolSign b1 = boolSign b2 → b1 = b2 := by
      intro b1 b2 h; cases b1 <;> cases b2 <;> simp_all [boolSign]
    have h0 : boolSign (j1.1 % 2 == 0) = boolSign (j2.1 % 2 == 0) := by
      have h := hpt 0; unfold tripleProdSign tripleProdBaseSign commSign at h
      simpa [pauliPhase_zero_left, pauliPhase_zero_right, pauliXor_zero_right] using h
    have h1 : boolSign ((j1.1 / 2) % 2 == 0) = boolSign ((j2.1 / 2) % 2 == 0) := by
      have h := hpt 1; unfold tripleProdSign tripleProdBaseSign commSign at h
      simpa [pauliPhase_zero_left, pauliPhase_zero_right, pauliXor_zero_left] using h
    have h3 : boolSign (j1.1 / 4 == 0) = boolSign (j2.1 / 4 == 0) := by
      have h := hpt 3; unfold tripleProdSign tripleProdBaseSign commSign at h
      simpa [pauliPhase_zero_left, pauliPhase_zero_right, pauliXor_zero_left] using h
    have hb0 := hbool_inj _ _ h0
    have hb1 := hbool_inj _ _ h1
    have hb2 := hbool_inj _ _ h3
    have hq0 : (j1.1 % 2 = 0) ↔ (j2.1 % 2 = 0) := by
      have := congr_arg (· = true) hb0; simpa [beq_iff_eq] using this
    have hq1 : ((j1.1 / 2) % 2 = 0) ↔ ((j2.1 / 2) % 2 = 0) := by
      have := congr_arg (· = true) hb1; simpa [beq_iff_eq] using this
    have hq2 : (j1.1 / 4 = 0) ↔ (j2.1 / 4 = 0) := by
      have := congr_arg (· = true) hb2; simpa [beq_iff_eq] using this
    have hj1 := j1.2; have hj2 := j2.2
    exact Fin.ext (by omega)
  have hLv : k1.1 / 8 = k2.1 / 8 := congr_arg Fin.val hL
  have hjv : k1.1 % 8 = k2.1 % 8 := congr_arg Fin.val hj
  exact Fin.ext (by omega)

lemma genPerm1080_bijective (r : Fin 12) : Function.Bijective (genPerm1080 r) := by
  refine (Finite.injective_iff_bijective).mp fun k1 k2 h => stabVerts_injective ?_
  ext a
  have h1 := genStep_stabVerts r k1 a
  have h2 := genStep_stabVerts r k2 a
  rw [h] at h1
  have h3 : sgnReal (sgnBoolOf (genC3 r).1 a) * stabVerts k1 a =
      sgnReal (sgnBoolOf (genC3 r).1 a) * stabVerts k2 a := h1.trans h2.symm
  have hnz : sgnReal (sgnBoolOf (genC3 r).1 a) ≠ 0 := by cases sgnBoolOf (genC3 r).1 a <;> norm_num [sgnReal]
  exact mul_left_cancel₀ hnz h3

lemma actC3_sum_P8 (g : Clifford3) (x : Fin 63 → ℝ) :
    ∑ k : Fin 1080, P8 (∑ a : Fin 63, actC3 g x a * stabVerts k a) =
      ∑ k : Fin 1080, P8 (∑ a : Fin 63, x a * stabVerts k a) := by
  have hmem : ∀ h (hh : h ∈ Clifford3), ∀ y : Fin 63 → ℝ,
      ∑ k : Fin 1080, P8 (∑ a : Fin 63, actC3 ⟨h, hh⟩ y a * stabVerts k a) =
        ∑ k : Fin 1080, P8 (∑ a : Fin 63, y a * stabVerts k a) := by
    intro h hh
    refine Subgroup.closure_induction (p := fun h hh => ∀ y : Fin 63 → ℝ,
      ∑ k : Fin 1080, P8 (∑ a : Fin 63, actC3 ⟨h, hh⟩ y a * stabVerts k a) =
        ∑ k : Fin 1080, P8 (∑ a : Fin 63, y a * stabVerts k a)) ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨r, rfl⟩ y
      change ∑ k : Fin 1080, P8 (∑ a : Fin 63, actC3 (genC3 r) y a * stabVerts k a) = _
      simp_rw [actC3_gen_dot r y]
      exact Fintype.sum_equiv (Equiv.ofBijective (genPerm1080 r) (genPerm1080_bijective r)) _ _ (fun _ => rfl)
    · intro y
      change ∑ k : Fin 1080, P8 (∑ a : Fin 63, actC3 1 y a * stabVerts k a) = _
      simp_rw [actC3_one]
    · intro g1 g2 hg1 hg2 ih1 ih2 y
      have hmul : actC3 ⟨g1 * g2, Clifford3.mul_mem hg1 hg2⟩ y =
          actC3 ⟨g2, hg2⟩ (actC3 ⟨g1, hg1⟩ y) := actC3_mul ⟨g1, hg1⟩ ⟨g2, hg2⟩ y
      simp_rw [hmul]
      rw [ih2 (actC3 ⟨g1, hg1⟩ y), ih1 y]
    · intro g1 hg1 ih1 y
      have hinv : actC3 ⟨g1, hg1⟩ (actC3 ⟨g1⁻¹, Clifford3.inv_mem hg1⟩ y) = y := by
        rw [← actC3_mul ⟨g1⁻¹, Clifford3.inv_mem hg1⟩ ⟨g1, hg1⟩ y]
        have h1 : (⟨g1⁻¹, Clifford3.inv_mem hg1⟩ : Clifford3) * ⟨g1, hg1⟩ = 1 :=
          inv_mul_cancel (⟨g1, hg1⟩ : Clifford3)
        rw [h1, actC3_one]
      rw [← ih1 (actC3 ⟨g1⁻¹, Clifford3.inv_mem hg1⟩ y), hinv]
  exact hmem g.1 g.2 x

def words1080_0 : Tree8 (List (Fin 12)) := (.node (.node (.node (.leaf []) (.leaf [2, 4, 5]) (.leaf [0, 1]) (.leaf [0, 1, 7, 0]) (.leaf [0, 4, 5, 6]) (.leaf [0, 2, 3]) (.leaf [0, 1, 2, 7]) (.leaf [0, 2, 3, 9])) (.node (.leaf [4]) (.leaf [2, 3, 4]) (.leaf [0, 7]) (.leaf [0, 1, 7, 4]) (.leaf [0, 1, 4, 6]) (.leaf [0, 1, 2]) (.leaf [0, 6, 0, 7]) (.leaf [0, 1, 2, 9])) (.node (.leaf [4, 5]) (.leaf [2, 3, 4, 5]) (.leaf [0, 1, 7]) (.leaf [0, 1, 4, 10]) (.leaf [0, 1, 4, 5, 6]) (.leaf [0, 1, 2, 3]) (.leaf [0, 1, 6, 2, 7]) (.leaf [0, 1, 2, 3, 9])) (.node (.leaf [2]) (.leaf [2, 9, 2]) (.leaf [0, 4]) (.leaf [0, 6]) (.leaf [0, 6, 7, 4]) (.leaf [0, 6, 0]) (.leaf [0, 2, 3, 7]) (.leaf [0, 6, 0, 9])) (.node (.leaf [2, 3]) (.leaf [2, 3, 9, 2]) (.leaf [0, 4, 5]) (.leaf [0, 1, 6]) (.leaf [0, 1, 7, 0, 6]) (.leaf [0, 1, 6, 0]) (.leaf [0, 1, 2, 3, 7]) (.leaf [0, 1, 6, 0, 9])) (.node (.leaf [2, 9]) (.leaf [2, 3, 9, 4]) (.leaf [0, 1, 4]) (.leaf [0, 6, 7]) (.leaf [0, 1, 6, 7, 4]) (.leaf [0, 1, 6, 2]) (.leaf [0, 1, 6, 0, 7]) (.leaf [0, 1, 6, 2, 9])) (.node (.leaf [2, 3, 9]) (.leaf [2, 3, 4, 11]) (.leaf [0, 1, 4, 5]) (.leaf [0, 1, 6, 7]) (.leaf [0, 1, 4, 10, 6]) (.leaf [0, 1, 2, 8]) (.leaf [0, 1, 2, 8, 7]) (.leaf [0, 1, 2, 8, 9])) (.node (.leaf [2, 4]) (.leaf [0]) (.leaf [0, 7, 0]) (.leaf [0, 4, 6]) (.leaf [0, 2]) (.leaf [0, 2, 7]) (.leaf [0, 2, 9]) (.leaf [0, 2, 7, 8]))) (.node (.node (.leaf [0, 1, 1, 0]) (.leaf [0, 1, 1, 0, 2, 4, 5]) (.leaf [0, 1, 2, 3, 3, 2]) (.leaf [0, 1, 2, 3, 3, 2, 7, 0]) (.leaf [0, 4, 5, 6, 0, 6, 0]) (.leaf [0, 2, 3, 4, 5, 5, 4]) (.leaf [0, 1, 2, 4, 5, 10, 4]) (.leaf [0, 2, 3, 4, 5, 11, 4])) (.node (.leaf [0, 1, 1, 0, 4]) (.leaf [0, 1, 1, 0, 2, 3, 4]) (.leaf [0, 2, 3, 3, 2, 7]) (.leaf [0, 1, 2, 3, 3, 2, 7, 4]) (.leaf [0, 1, 2, 3, 4, 8, 2]) (.leaf [0, 1, 2, 4, 5, 5, 4]) (.leaf [0, 2, 7, 0, 7, 8, 0]) (.leaf [0, 1, 2, 9, 2, 9, 2])) (.node (.leaf [0, 1, 1, 0, 4, 5]) (.leaf [0, 1, 1, 0, 2, 3, 4, 5]) (.leaf [0, 1, 2, 3, 3, 2, 7]) (.leaf [0, 1, 2, 3, 3, 2, 4, 10]) (.leaf [0, 1, 2, 3, 4, 5, 8, 2]) (.leaf [0, 1, 2, 3, 4, 5, 5, 4]) (.leaf [0, 1, 4, 5, 10, 4, 6, 2]) (.leaf [0, 1, 2, 3, 4, 5, 11, 4])) (.node (.leaf [0, 1, 1, 0, 2]) (.leaf [0, 1, 1, 0, 2, 9, 2]) (.leaf [0, 2, 3, 3, 2, 4]) (.leaf [0, 6, 0, 6, 0]) (.leaf [0, 2, 9, 2, 11, 7, 0]) (.leaf [0, 4, 5, 5, 4, 6, 0]) (.leaf [0, 2, 3, 7, 0, 7, 0]) (.leaf [0, 2, 7, 0, 7, 8, 2])) (.node (.leaf [0, 1, 1, 0, 2, 3]) (.leaf [0, 1, 1, 0, 2, 3, 9, 2]) (.leaf [0, 2, 3, 3, 2, 4, 5]) (.leaf [0, 1, 2, 3, 8, 2]) (.leaf [0, 2, 9, 2, 11, 7, 0, 5]) (.leaf [0, 1, 4, 5, 5, 4, 6, 0]) (.leaf [0, 1, 2, 3, 4, 5, 10, 4]) (.leaf [0, 1, 4, 5, 10, 4, 6, 0])) (.node (.leaf [0, 1, 1, 0, 2, 9]) (.leaf [0, 1, 1, 0, 2, 3, 9, 4]) (.leaf [0, 1, 2, 3, 3, 2, 4]) (.leaf [0, 6, 0, 6, 0, 7]) (.leaf [0, 1, 2, 3, 8, 2, 7, 4]) (.leaf [0, 1, 4, 5, 5, 4, 6, 2]) (.leaf [0, 2, 3, 7, 0, 7, 8, 0]) (.leaf [0, 1, 2, 9, 2, 9, 6, 2])) (.node (.leaf [0, 1, 1, 0, 2, 3, 9]) (.leaf [0, 1, 1, 0, 2, 3, 4, 11]) (.leaf [0, 1, 2, 3, 3, 2, 4, 5]) (.leaf [0, 1, 2, 3, 8, 2, 7]) (.leaf [0, 4, 5, 6, 0, 6, 0, 7]) (.leaf [0, 1, 2, 4, 5, 5, 4, 8]) (.leaf [0, 2, 3, 7, 0, 7, 0, 6]) (.leaf [0, 1, 2, 9, 2, 9, 2, 8])) (.node (.leaf [0, 1, 1, 0, 2, 4]) (.leaf [0, 2, 3, 3, 2]) (.leaf [0, 2, 3, 3, 2, 7, 0]) (.leaf [0, 4, 6, 0, 6, 0]) (.leaf [0, 2, 4, 5, 5, 4]) (.leaf [0, 2, 7, 0, 7, 0]) (.leaf [0, 2, 9, 2, 9, 2]) (.leaf [0, 2, 7, 0, 7, 0, 8]))) (.node (.node (.leaf [2, 3, 3, 2]) (.leaf [2, 3, 3, 4, 5]) (.leaf [0, 1, 4, 5, 5, 4]) (.leaf [0, 1, 4, 5, 7]) (.leaf [0, 1, 1, 4, 5, 6]) (.leaf [0, 1, 1, 2, 3]) (.leaf [0, 1, 2, 3, 3, 7]) (.leaf [0, 1, 1, 2, 3, 9])) (.node (.leaf [2, 3, 3, 2, 4]) (.leaf [2, 3, 2, 4]) (.leaf [0, 7, 0, 7, 0]) (.leaf [0, 1, 0, 7, 4]) (.leaf [0, 1, 0, 4, 6]) (.leaf [0, 1, 0, 2]) (.leaf [0, 6, 0, 8, 7]) (.leaf [0, 1, 0, 2, 9])) (.node (.leaf [2, 3, 3, 2, 4, 5]) (.leaf [2, 3, 2, 4, 5]) (.leaf [0, 1, 4, 5, 10, 4]) (.leaf [0, 1, 0, 7, 4, 5]) (.leaf [0, 1, 0, 4, 5, 6]) (.leaf [0, 1, 0, 2, 3]) (.leaf [0, 1, 2, 3, 8, 7]) (.leaf [0, 1, 0, 2, 3, 9])) (.node (.leaf [2, 4, 5, 5, 4]) (.leaf [2, 9, 2, 9]) (.leaf [0, 1, 1, 4]) (.leaf [0, 4, 5, 5, 4, 6]) (.leaf [0, 6, 7, 4, 7]) (.leaf [0, 6, 0, 6]) (.leaf [0, 2, 3, 2, 7]) (.leaf [0, 6, 0, 6, 9])) (.node (.leaf [2, 3, 4, 5, 5, 4]) (.leaf [2, 3, 4, 5, 9]) (.leaf [0, 1, 1, 4, 5]) (.leaf [0, 1, 4, 5, 5, 4, 6]) (.leaf [0, 1, 4, 5, 6, 7]) (.leaf [0, 1, 2, 3, 6]) (.leaf [0, 1, 2, 3, 2, 7]) (.leaf [0, 1, 2, 3, 6, 9])) (.node (.leaf [2, 9, 2, 9, 2]) (.leaf [2, 3, 2, 9, 4]) (.leaf [0, 1, 0, 4]) (.leaf [0, 7, 0, 7, 0, 6]) (.leaf [0, 1, 0, 6, 7, 4]) (.leaf [0, 1, 0, 6, 2]) (.leaf [0, 1, 0, 6, 0, 7]) (.leaf [0, 1, 0, 6, 2, 9])) (.node (.leaf [2, 3, 4, 5, 11, 4]) (.leaf [2, 3, 2, 9, 4, 5]) (.leaf [0, 1, 0, 4, 5]) (.leaf [0, 1, 4, 5, 10, 4, 6]) (.leaf [0, 1, 0, 6, 7, 4, 5]) (.leaf [0, 1, 0, 6, 2, 3]) (.leaf [0, 1, 0, 6, 0, 1, 7]) (.leaf [0, 1, 0, 6, 2, 3, 9])) (.node (.leaf [2, 3, 3, 4]) (.leaf [0, 4, 5, 5, 4]) (.leaf [0, 7, 0, 7]) (.leaf [0, 1, 1, 4, 6]) (.leaf [0, 1, 1, 2]) (.leaf [0, 2, 3, 3, 7]) (.leaf [0, 1, 1, 2, 9]) (.leaf [0, 1, 1, 4, 6, 10]))) (.node (.node (.leaf [0, 1, 1, 0, 6]) (.leaf [0, 1, 1, 0, 4, 5, 6, 2]) (.leaf [0, 1, 2, 3, 3, 2, 9]) (.leaf [0, 1, 1, 0, 4, 5, 6, 10, 0]) (.leaf [0, 1, 1, 0, 4, 5, 6, 0, 6]) (.leaf [0, 1, 1, 0, 2, 3, 7, 0]) (.leaf [0, 1, 1, 0, 4, 6, 2, 10, 1]) (.leaf [0, 1, 1, 0, 2, 3, 7, 0, 9])) (.node (.leaf [0, 1, 1, 0, 4, 6]) (.leaf [0, 1, 1, 0, 2, 3, 2, 4]) (.leaf [0, 1, 1, 0, 4, 6, 10]) (.leaf [0, 1, 0, 2, 3, 3, 2, 7, 4]) (.leaf [0, 1, 2, 3, 4, 6, 0]) (.leaf [0, 1, 0, 2, 4, 5, 5, 4]) (.leaf [0, 2, 7, 0, 10, 9, 4]) (.leaf [0, 1, 0, 2, 9, 2, 9, 2])) (.node (.leaf [0, 1, 1, 0, 4, 5, 6]) (.leaf [0, 1, 1, 0, 2, 3, 2, 4, 5]) (.leaf [0, 1, 1, 0, 4, 6, 10, 1]) (.leaf [0, 1, 1, 0, 4, 5, 6, 0, 7]) (.leaf [0, 1, 2, 3, 4, 5, 6, 0]) (.leaf [0, 1, 0, 2, 3, 4, 5, 5, 4]) (.leaf [0, 1, 2, 3, 4, 8, 11, 4]) (.leaf [0, 1, 0, 2, 3, 4, 5, 11, 4])) (.node (.leaf [0, 1, 1, 0, 2, 7]) (.leaf [0, 1, 1, 0, 2, 7, 9, 2]) (.leaf [0, 1, 1, 0, 4, 6, 0]) (.leaf [0, 1, 1, 0, 2, 7, 8]) (.leaf [0, 2, 9, 2, 11, 7, 0, 7]) (.leaf [0, 1, 1, 0, 2, 7, 8, 0]) (.leaf [0, 2, 3, 2, 7, 0, 7, 0]) (.leaf [0, 2, 9, 2, 11, 7, 4])) (.node (.leaf [0, 1, 1, 0, 2, 3, 7]) (.leaf [0, 1, 1, 0, 2, 3, 4, 5, 9]) (.leaf [0, 1, 1, 0, 4, 5, 6, 0]) (.leaf [0, 1, 1, 0, 2, 7, 8, 1]) (.leaf [0, 1, 2, 3, 4, 5, 8, 2, 7]) (.leaf [0, 1, 1, 0, 2, 3, 7, 8, 0]) (.leaf [0, 1, 2, 3, 2, 4, 5, 10, 4]) (.leaf [0, 1, 2, 3, 4, 6, 10, 4])) (.node (.leaf [0, 1, 1, 0, 2, 7, 9]) (.leaf [0, 1, 1, 0, 2, 3, 2, 9, 4]) (.leaf [0, 1, 0, 2, 3, 3, 2, 4]) (.leaf [0, 6, 0, 6, 0, 9]) (.leaf [0, 1, 2, 3, 4, 6, 10, 0]) (.leaf [0, 1, 0, 4, 5, 5, 4, 6, 2]) (.leaf [0, 2, 3, 7, 0, 10, 9, 4]) (.leaf [0, 1, 2, 9, 2, 11, 7, 4])) (.node (.leaf [0, 1, 1, 0, 2, 3, 7, 9]) (.leaf [0, 1, 1, 0, 4, 5, 6, 2, 9]) (.leaf [0, 1, 0, 2, 3, 3, 2, 4, 5]) (.leaf [0, 1, 2, 3, 8, 2, 9]) (.leaf [0, 1, 2, 3, 4, 5, 6, 10, 0]) (.leaf [0, 1, 1, 0, 2, 3, 7, 0, 6]) (.leaf [0, 1, 2, 3, 4, 5, 10, 9, 4]) (.leaf [0, 1, 2, 3, 4, 5, 11, 7, 4])) (.node (.leaf [0, 1, 1, 0, 4, 6, 2]) (.leaf [0, 2, 3, 3, 2, 9]) (.leaf [0, 1, 1, 0, 4, 6, 10, 0]) (.leaf [0, 1, 1, 0, 4, 6, 0, 6]) (.leaf [0, 1, 1, 0, 2, 7, 0]) (.leaf [0, 1, 1, 0, 4, 6, 2, 10]) (.leaf [0, 1, 1, 0, 2, 7, 0, 9]) (.leaf [0, 6, 0, 8, 7, 0, 10, 4]))) (.node (.node (.leaf [4, 5, 5, 4]) (.leaf [2, 4, 5, 4]) (.leaf [0, 1, 0]) (.leaf [0, 1, 0, 7, 0]) (.leaf [0, 4, 5, 4, 6]) (.leaf [0, 2, 3, 2]) (.leaf [0, 1, 0, 2, 7]) (.leaf [0, 2, 3, 2, 9])) (.node (.leaf [4, 5, 5]) (.leaf [2, 3, 4, 5, 5]) (.leaf [0, 1, 1, 7]) (.leaf [0, 1, 4, 5, 10]) (.leaf [0, 1, 4, 5, 5, 6]) (.leaf [0, 1, 2, 3, 3]) (.leaf [0, 6, 0, 6, 7]) (.leaf [0, 1, 2, 3, 3, 9])) (.node (.leaf [4, 5, 4]) (.leaf [2, 3, 4, 5, 4]) (.leaf [0, 1, 0, 7]) (.leaf [0, 1, 0, 7, 0, 1]) (.leaf [0, 1, 4, 5, 4, 6]) (.leaf [0, 1, 2, 3, 2]) (.leaf [0, 1, 0, 6, 2, 7]) (.leaf [0, 1, 2, 3, 2, 9])) (.node (.leaf [2, 3, 3]) (.leaf [2, 9, 2, 11]) (.leaf [0, 4, 5, 5]) (.leaf [0, 1, 1, 6]) (.leaf [0, 7, 0, 10, 6]) (.leaf [0, 6, 0, 8]) (.leaf [0, 1, 1, 2, 3, 7]) (.leaf [0, 6, 0, 8, 9])) (.node (.leaf [2, 3, 2]) (.leaf [2, 3, 2, 9, 2]) (.leaf [0, 4, 5, 4]) (.leaf [0, 1, 0, 6]) (.leaf [0, 1, 0, 7, 0, 6]) (.leaf [0, 1, 0, 6, 0]) (.leaf [0, 1, 0, 2, 3, 7]) (.leaf [0, 1, 0, 6, 0, 9])) (.node (.leaf [2, 3, 3, 9]) (.leaf [2, 3, 4, 5, 11]) (.leaf [0, 1, 4, 5, 5]) (.leaf [0, 1, 1, 6, 7]) (.leaf [0, 1, 4, 5, 10, 6]) (.leaf [0, 1, 2, 3, 8]) (.leaf [0, 1, 2, 3, 6, 7]) (.leaf [0, 1, 2, 3, 8, 9])) (.node (.leaf [2, 3, 2, 9]) (.leaf [2, 3, 2, 9, 2, 3]) (.leaf [0, 1, 4, 5, 4]) (.leaf [0, 1, 0, 6, 7]) (.leaf [0, 1, 0, 7, 0, 1, 6]) (.leaf [0, 1, 0, 6, 0, 1]) (.leaf [0, 1, 0, 6, 2, 3, 7]) (.leaf [0, 1, 0, 6, 0, 1, 9])) (.node (.leaf [2, 4, 5, 5]) (.leaf [0, 1, 1]) (.leaf [0, 7, 0, 10]) (.leaf [0, 4, 5, 5, 6]) (.leaf [0, 2, 3, 3]) (.leaf [0, 1, 1, 2, 7]) (.leaf [0, 2, 3, 3, 9]) (.leaf [0, 1, 1, 2, 7, 8]))) (.node (.node (.leaf [0, 1, 1, 0, 7]) (.leaf [0, 1, 1, 0, 2, 4, 5, 4]) (.leaf [0, 1, 0, 2, 3, 3, 2]) (.leaf [0, 1, 0, 2, 3, 3, 2, 7, 0]) (.leaf [0, 4, 5, 4, 6, 0, 6, 0]) (.leaf [0, 2, 3, 2, 4, 5, 5, 4]) (.leaf [0, 1, 2, 4, 5, 7, 0]) (.leaf [0, 2, 3, 4, 5, 9, 2])) (.node (.leaf [0, 1, 1, 0, 7, 4]) (.leaf [0, 1, 1, 0, 2, 3, 7, 4]) (.leaf [0, 1, 1, 0, 6, 0, 7]) (.leaf [0, 1, 1, 0, 4, 6, 10, 1, 4]) (.leaf [0, 1, 1, 0, 2, 7, 4, 8, 1]) (.leaf [0, 1, 2, 3, 3, 2, 9, 2]) (.leaf [0, 2, 7, 0, 7, 8, 0, 6]) (.leaf [0, 1, 2, 3, 3, 2, 9, 2, 9])) (.node (.leaf [0, 1, 1, 0, 4, 5, 4]) (.leaf [0, 1, 1, 0, 2, 3, 4, 5, 4]) (.leaf [0, 1, 0, 2, 3, 3, 2, 7]) (.leaf [0, 1, 2, 3, 3, 2, 9, 4, 10]) (.leaf [0, 1, 2, 3, 4, 5, 4, 8, 2]) (.leaf [0, 1, 2, 3, 2, 4, 5, 5, 4]) (.leaf [0, 1, 2, 4, 5, 7, 8, 0]) (.leaf [0, 1, 2, 3, 4, 5, 9, 2])) (.node (.leaf [0, 1, 1, 0, 6, 2]) (.leaf [0, 1, 1, 0, 2, 7, 9, 4]) (.leaf [0, 2, 3, 3, 2, 9, 4]) (.leaf [0, 1, 1, 0, 6, 0, 6]) (.leaf [0, 2, 7, 0, 10, 9, 2]) (.leaf [0, 1, 1, 0, 2, 7, 8, 2]) (.leaf [0, 1, 1, 0, 2, 3, 7, 0, 7]) (.leaf [0, 2, 7, 0, 7, 8, 2, 8])) (.node (.leaf [0, 1, 1, 0, 2, 3, 2]) (.leaf [0, 1, 1, 0, 2, 3, 2, 9, 2]) (.leaf [0, 2, 3, 3, 2, 4, 5, 4]) (.leaf [0, 1, 2, 3, 6, 0]) (.leaf [0, 2, 7, 0, 10, 9, 2, 5]) (.leaf [0, 1, 0, 4, 5, 5, 4, 6, 0]) (.leaf [0, 1, 2, 3, 4, 5, 7, 0]) (.leaf [0, 1, 2, 4, 5, 7, 8, 2])) (.node (.leaf [0, 1, 1, 0, 6, 2, 9]) (.leaf [0, 1, 1, 0, 2, 3, 4, 5, 11]) (.leaf [0, 1, 2, 3, 3, 2, 9, 4]) (.leaf [0, 1, 1, 0, 6, 0, 6, 7]) (.leaf [0, 1, 2, 3, 4, 8, 11, 2]) (.leaf [0, 1, 1, 0, 2, 7, 8, 1, 2]) (.leaf [0, 1, 2, 3, 4, 5, 10, 4, 6]) (.leaf [0, 1, 2, 3, 4, 5, 11, 4, 8])) (.node (.leaf [0, 1, 1, 0, 2, 3, 2, 9]) (.leaf [0, 1, 1, 0, 2, 3, 7, 4, 11]) (.leaf [0, 1, 2, 3, 3, 2, 4, 5, 4]) (.leaf [0, 1, 2, 3, 6, 0, 7]) (.leaf [0, 1, 2, 3, 4, 5, 8, 11, 2]) (.leaf [0, 1, 2, 3, 3, 2, 9, 2, 8]) (.leaf [0, 1, 2, 3, 4, 5, 7, 8, 0]) (.leaf [0, 1, 2, 3, 4, 5, 9, 6, 2])) (.node (.leaf [0, 1, 1, 0, 2, 7, 4]) (.leaf [0, 1, 1, 0, 6, 0]) (.leaf [0, 1, 1, 0, 4, 6, 10, 4]) (.leaf [0, 1, 1, 0, 2, 7, 4, 8]) (.leaf [0, 2, 3, 3, 2, 9, 2]) (.leaf [0, 1, 1, 0, 2, 7, 0, 7]) (.leaf [0, 2, 3, 3, 2, 9, 2, 9]) (.leaf [0, 7, 0, 10, 6, 0, 8, 2]))) (.node (.node (.leaf [2, 3, 3, 2, 9]) (.leaf [2, 3, 3, 4, 5, 4]) (.leaf [0, 1, 0, 4, 5, 5, 4]) (.leaf [0, 1, 0, 4, 5, 4, 7]) (.leaf [0, 1, 1, 4, 5, 4, 6]) (.leaf [0, 1, 1, 2, 3, 2]) (.leaf [0, 1, 0, 2, 3, 3, 7]) (.leaf [0, 1, 1, 2, 3, 2, 9])) (.node (.leaf [2, 3, 3, 2, 9, 4]) (.leaf [2, 3, 2, 4, 5, 5]) (.leaf [0, 1, 1, 0, 7, 0, 7]) (.leaf [0, 1, 0, 4, 5, 4, 10]) (.leaf [0, 1, 0, 4, 5, 5, 6]) (.leaf [0, 1, 0, 2, 3, 3]) (.leaf [0, 1, 2, 3, 6, 3, 7]) (.leaf [0, 1, 0, 2, 3, 3, 9])) (.node (.leaf [2, 3, 3, 2, 4, 5, 4]) (.leaf [2, 3, 2, 4, 5, 4]) (.leaf [0, 1, 4, 5, 7, 0]) (.leaf [0, 1, 0, 4, 10]) (.leaf [0, 1, 0, 4, 5, 4, 6]) (.leaf [0, 1, 0, 2, 3, 2]) (.leaf [0, 1, 0, 2, 3, 2, 8, 7]) (.leaf [0, 1, 0, 2, 3, 2, 9])) (.node (.leaf [2, 3, 3, 2, 9, 2]) (.leaf [2, 3, 4, 5, 9, 5]) (.leaf [0, 1, 1, 4, 10]) (.leaf [0, 1, 1, 0, 7, 0, 6]) (.leaf [0, 1, 4, 5, 6, 7, 5]) (.leaf [0, 1, 2, 3, 6, 3]) (.leaf [0, 1, 1, 2, 3, 2, 7]) (.leaf [0, 1, 2, 3, 6, 3, 9])) (.node (.leaf [2, 3, 2, 4, 5, 5, 4]) (.leaf [2, 3, 2, 4, 5, 4, 9]) (.leaf [0, 1, 1, 4, 5, 4]) (.leaf [0, 1, 0, 4, 5, 5, 4, 6]) (.leaf [0, 1, 0, 4, 5, 4, 6, 7]) (.leaf [0, 1, 0, 2, 3, 2, 6]) (.leaf [0, 1, 0, 2, 3, 2, 7]) (.leaf [0, 1, 0, 2, 3, 2, 6, 9])) (.node (.leaf [2, 3, 3, 2, 9, 2, 9]) (.leaf [2, 3, 2, 4, 5, 4, 11]) (.leaf [0, 1, 0, 4, 5, 5]) (.leaf [0, 1, 1, 0, 7, 0, 6, 7]) (.leaf [0, 1, 0, 4, 5, 4, 10, 6]) (.leaf [0, 1, 0, 2, 3, 2, 8]) (.leaf [0, 1, 0, 2, 3, 2, 6, 7]) (.leaf [0, 1, 0, 2, 3, 2, 8, 9])) (.node (.leaf [2, 3, 4, 5, 9, 2]) (.leaf [2, 3, 2, 4, 11]) (.leaf [0, 1, 0, 4, 5, 4]) (.leaf [0, 1, 4, 5, 7, 0, 6]) (.leaf [0, 1, 0, 4, 10, 6]) (.leaf [0, 1, 0, 2, 8]) (.leaf [0, 1, 0, 2, 8, 7]) (.leaf [0, 1, 0, 2, 8, 9])) (.node (.leaf [2, 3, 3, 4, 11]) (.leaf [0, 1, 1, 0, 7, 0]) (.leaf [0, 1, 4, 5, 7, 5]) (.leaf [0, 1, 1, 4, 10, 6]) (.leaf [0, 1, 1, 2, 8]) (.leaf [0, 1, 1, 2, 8, 7]) (.leaf [0, 1, 1, 2, 8, 9]) (.leaf [0, 1, 1, 2, 7, 9]))) (.node (.node (.leaf [0, 1, 1, 0, 6, 7]) (.leaf [0, 1, 1, 0, 2, 7, 4, 9, 5]) (.leaf [0, 1, 0, 2, 3, 3, 2, 9]) (.leaf [0, 1, 1, 0, 4, 6, 10, 1, 0]) (.leaf [0, 1, 1, 0, 2, 7, 4, 8, 7, 5]) (.leaf [0, 1, 1, 0, 2, 3, 2, 7, 0]) (.leaf [0, 1, 1, 0, 4, 5, 6, 2, 10]) (.leaf [0, 1, 1, 0, 2, 3, 9, 6, 0])) (.node (.leaf [0, 1, 1, 0, 6, 7, 4]) (.leaf [0, 1, 1, 0, 2, 3, 2, 7, 4]) (.leaf [0, 1, 1, 0, 6, 0, 7, 8]) (.leaf [0, 1, 1, 0, 4, 5, 6, 10, 4]) (.leaf [0, 1, 1, 0, 2, 3, 7, 4, 8]) (.leaf [0, 1, 0, 2, 3, 3, 2, 9, 2]) (.leaf [0, 2, 7, 0, 10, 9, 4, 11]) (.leaf [0, 1, 0, 2, 3, 3, 2, 9, 2, 9])) (.node (.leaf [0, 1, 1, 0, 4, 5, 4, 6]) (.leaf [0, 1, 1, 0, 2, 3, 2, 4, 5, 4]) (.leaf [0, 1, 1, 0, 4, 5, 6, 10]) (.leaf [0, 1, 0, 2, 3, 3, 2, 4, 10]) (.leaf [0, 1, 2, 3, 4, 5, 4, 6, 0]) (.leaf [0, 1, 0, 2, 3, 2, 4, 5, 5, 4]) (.leaf [0, 1, 2, 3, 6, 0, 9, 2]) (.leaf [0, 1, 0, 2, 3, 4, 5, 9, 2])) (.node (.leaf [0, 1, 1, 0, 6, 2, 7]) (.leaf [0, 1, 1, 0, 2, 7, 9, 2, 6]) (.leaf [0, 1, 1, 0, 4, 6, 0, 10]) (.leaf [0, 1, 1, 0, 6, 0, 9, 6]) (.leaf [0, 2, 7, 0, 10, 9, 2, 9]) (.leaf [0, 1, 1, 0, 2, 7, 8, 0, 10]) (.leaf [0, 1, 1, 0, 2, 3, 2, 7, 0, 7]) (.leaf [0, 2, 9, 2, 11, 7, 4, 10])) (.node (.leaf [0, 1, 1, 0, 2, 3, 2, 7]) (.leaf [0, 1, 1, 0, 2, 3, 7, 9, 2]) (.leaf [0, 1, 1, 0, 4, 5, 4, 6, 0]) (.leaf [0, 1, 1, 0, 2, 3, 7, 8]) (.leaf [0, 1, 2, 3, 4, 5, 6, 0, 9]) (.leaf [0, 1, 1, 0, 2, 7, 8, 1, 0]) (.leaf [0, 1, 2, 3, 2, 4, 5, 7, 0]) (.leaf [0, 1, 2, 3, 8, 2, 7, 0])) (.node (.leaf [0, 1, 1, 0, 6, 2, 7, 9]) (.leaf [0, 1, 1, 0, 2, 3, 9, 4, 6]) (.leaf [0, 1, 0, 2, 3, 3, 2, 9, 4]) (.leaf [0, 1, 1, 0, 6, 0, 6, 9]) (.leaf [0, 1, 2, 3, 6, 0, 9, 4]) (.leaf [0, 1, 1, 0, 2, 3, 7, 8, 2]) (.leaf [0, 1, 2, 3, 4, 5, 7, 0, 11]) (.leaf [0, 1, 2, 3, 4, 5, 9, 2, 10])) (.node (.leaf [0, 1, 1, 0, 2, 3, 9, 6]) (.leaf [0, 1, 1, 0, 2, 3, 2, 4, 11]) (.leaf [0, 1, 0, 2, 3, 3, 2, 4, 5, 4]) (.leaf [0, 1, 2, 3, 6, 0, 9]) (.leaf [0, 4, 5, 6, 0, 6, 0, 9]) (.leaf [0, 1, 0, 2, 4, 5, 5, 4, 8]) (.leaf [0, 2, 3, 7, 0, 7, 0, 11]) (.leaf [0, 1, 2, 9, 2, 9, 2, 10])) (.node (.leaf [0, 1, 1, 0, 2, 7, 4, 9]) (.leaf [0, 1, 1, 0, 6, 0, 9]) (.leaf [0, 1, 1, 0, 4, 6, 10, 0, 8]) (.leaf [0, 1, 1, 0, 2, 7, 4, 8, 7]) (.leaf [0, 1, 1, 0, 2, 7, 0, 8]) (.leaf [0, 1, 1, 0, 2, 7, 0, 8, 7]) (.leaf [0, 1, 1, 0, 2, 7, 0, 8, 9]) (.leaf [0, 6, 0, 6, 9, 2, 11, 4]))))
def words1080_1 : Tree8 (List (Fin 12)) := (.node (.node (.node (.leaf [0, 1, 2, 7, 8]) (.leaf [0, 2, 4, 5]) (.leaf [0, 1, 2, 4, 5]) (.leaf [0, 4, 5, 6, 0]) (.leaf [0, 1, 4, 5, 6, 2]) (.leaf [0, 1, 2, 7, 0]) (.leaf [0, 1, 2, 4, 10]) (.leaf [0, 1, 2, 7, 8, 0])) (.node (.leaf [0, 1, 2, 7, 9]) (.leaf [0, 2, 3, 4]) (.leaf [0, 1, 2, 3, 4]) (.leaf [0, 1, 4, 6, 0]) (.leaf [0, 1, 2, 4, 8]) (.leaf [0, 2, 3, 7, 0]) (.leaf [0, 1, 2, 3, 7, 4]) (.leaf [0, 1, 4, 6, 10, 0])) (.node (.leaf [0, 1, 6, 0, 7, 8]) (.leaf [0, 2, 3, 4, 5]) (.leaf [0, 1, 2, 3, 4, 5]) (.leaf [0, 1, 4, 5, 6, 0]) (.leaf [0, 1, 2, 4, 5, 8]) (.leaf [0, 1, 2, 3, 7, 0]) (.leaf [0, 1, 2, 3, 4, 10]) (.leaf [0, 1, 2, 3, 7, 8, 0])) (.node (.leaf [0, 1, 4, 6, 10]) (.leaf [0, 2, 9, 2]) (.leaf [0, 1, 2, 9, 2]) (.leaf [0, 2, 7, 8, 2]) (.leaf [0, 1, 2, 7, 9, 2]) (.leaf [0, 2, 7, 0, 8]) (.leaf [0, 1, 2, 7, 9, 4]) (.leaf [0, 6, 0, 7, 8, 0])) (.node (.leaf [0, 1, 2, 3, 7, 8]) (.leaf [0, 2, 3, 9, 2]) (.leaf [0, 1, 2, 3, 9, 2]) (.leaf [0, 1, 2, 7, 8, 2]) (.leaf [0, 1, 2, 3, 9, 6, 2]) (.leaf [0, 1, 2, 7, 0, 8]) (.leaf [0, 1, 2, 8, 9, 2]) (.leaf [0, 1, 6, 0, 9, 6, 2])) (.node (.leaf [0, 1, 2, 3, 7, 9]) (.leaf [0, 2, 3, 9, 4]) (.leaf [0, 1, 2, 3, 9, 4]) (.leaf [0, 1, 4, 6, 0, 10]) (.leaf [0, 1, 2, 8, 9, 4]) (.leaf [0, 1, 4, 6, 10, 4]) (.leaf [0, 1, 2, 3, 7, 9, 4]) (.leaf [0, 1, 6, 0, 7, 8, 0])) (.node (.leaf [0, 6, 0, 7, 9]) (.leaf [0, 2, 3, 4, 11]) (.leaf [0, 1, 2, 3, 4, 11]) (.leaf [0, 1, 4, 10, 6, 0]) (.leaf [0, 1, 2, 3, 9, 2, 8]) (.leaf [0, 1, 2, 8, 7, 0]) (.leaf [0, 1, 2, 3, 7, 4, 11]) (.leaf [0, 1, 2, 7, 0, 9])) (.node (.leaf [0, 2, 4]) (.leaf [0, 1, 2, 4]) (.leaf [0, 4, 6, 0]) (.leaf [0, 1, 4, 6, 2]) (.leaf [0, 2, 7, 0]) (.leaf [0, 1, 2, 7, 4]) (.leaf [0, 2, 7, 0, 9]) (.leaf [0, 1, 2, 7, 4, 9]))) (.node (.node (.leaf [0, 1, 2, 4, 5, 8, 10, 4]) (.leaf [0, 1, 1, 2, 4, 5]) (.leaf [0, 1, 0, 2, 4, 5]) (.leaf [0, 4, 5, 6, 0, 6]) (.leaf [0, 1, 0, 4, 5, 6, 2]) (.leaf [0, 1, 2, 4, 5, 7]) (.leaf [0, 1, 0, 2, 7, 4, 5]) (.leaf [0, 1, 2, 7, 8, 0, 6])) (.node (.leaf [0, 1, 2, 3, 4, 8, 2, 11]) (.leaf [0, 1, 1, 2, 3, 4]) (.leaf [0, 1, 0, 2, 3, 4]) (.leaf [0, 1, 2, 3, 4, 6]) (.leaf [0, 1, 0, 4, 6, 2, 3]) (.leaf [0, 2, 3, 7, 0, 7]) (.leaf [0, 1, 0, 2, 3, 7, 4]) (.leaf [0, 1, 2, 3, 6, 7, 4])) (.node (.leaf [0, 1, 2, 3, 4, 11, 8, 2]) (.leaf [0, 1, 1, 2, 3, 4, 5]) (.leaf [0, 1, 0, 2, 3, 4, 5]) (.leaf [0, 1, 2, 3, 4, 5, 6]) (.leaf [0, 1, 0, 4, 5, 6, 2, 3]) (.leaf [0, 1, 2, 3, 4, 5, 7]) (.leaf [0, 1, 0, 2, 3, 7, 4, 5]) (.leaf [0, 1, 2, 3, 4, 10, 6])) (.node (.leaf [0, 1, 2, 3, 4, 6, 0, 10]) (.leaf [0, 1, 1, 2, 9, 2]) (.leaf [0, 1, 0, 2, 9, 2]) (.leaf [0, 6, 0, 6, 9, 4]) (.leaf [0, 1, 0, 2, 7, 9, 2]) (.leaf [0, 6, 0, 6, 9, 2]) (.leaf [0, 1, 0, 2, 7, 9, 4]) (.leaf [0, 2, 7, 0, 8, 7])) (.node (.leaf [0, 1, 2, 3, 4, 5, 8, 10, 4]) (.leaf [0, 1, 1, 2, 3, 9, 2]) (.leaf [0, 1, 0, 2, 3, 9, 2]) (.leaf [0, 6, 0, 6, 9, 4, 5]) (.leaf [0, 1, 2, 7, 0, 8, 7]) (.leaf [0, 1, 2, 3, 6, 9, 2]) (.leaf [0, 1, 0, 2, 3, 9, 2, 6]) (.leaf [0, 1, 2, 3, 7, 9, 2])) (.node (.leaf [0, 1, 2, 3, 4, 10, 11, 4]) (.leaf [0, 1, 1, 2, 3, 9, 4]) (.leaf [0, 1, 0, 2, 3, 9, 4]) (.leaf [0, 1, 2, 3, 6, 9, 4]) (.leaf [0, 1, 0, 2, 3, 9, 4, 7]) (.leaf [0, 6, 0, 6, 9, 2, 3]) (.leaf [0, 1, 2, 7, 4, 8, 7]) (.leaf [0, 1, 2, 3, 9, 4, 6])) (.node (.leaf [0, 2, 7, 0, 8, 7, 0]) (.leaf [0, 1, 1, 2, 3, 4, 11]) (.leaf [0, 1, 0, 2, 3, 4, 11]) (.leaf [0, 4, 5, 6, 0, 6, 9]) (.leaf [0, 1, 2, 8, 7, 0, 7]) (.leaf [0, 2, 3, 7, 0, 7, 11]) (.leaf [0, 1, 4, 10, 6, 0, 6]) (.leaf [0, 1, 2, 3, 4, 6, 11])) (.node (.leaf [0, 1, 1, 2, 4]) (.leaf [0, 1, 0, 2, 4]) (.leaf [0, 4, 6, 0, 6]) (.leaf [0, 1, 0, 4, 6, 2]) (.leaf [0, 2, 7, 0, 7]) (.leaf [0, 1, 0, 2, 7, 4]) (.leaf [0, 2, 7, 0, 7, 9]) (.leaf [0, 1, 0, 2, 7, 4, 9]))) (.node (.node (.leaf [0, 1, 1, 4, 5, 6, 10]) (.leaf [0, 2, 3, 3, 4, 5]) (.leaf [0, 1, 2, 3, 3, 4, 5]) (.leaf [0, 4, 5, 6, 0, 8]) (.leaf [0, 1, 2, 3, 4, 5, 8]) (.leaf [0, 1, 2, 3, 3, 7, 0]) (.leaf [0, 1, 2, 3, 3, 4, 10]) (.leaf [0, 6, 0, 8, 7, 4, 5])) (.node (.leaf [0, 1, 1, 4, 6, 10, 1]) (.leaf [0, 2, 3, 2, 4]) (.leaf [0, 1, 2, 3, 2, 4]) (.leaf [0, 1, 0, 4, 6, 0]) (.leaf [0, 1, 0, 4, 6, 0, 1]) (.leaf [0, 2, 3, 2, 7, 0]) (.leaf [0, 1, 2, 3, 2, 7, 4]) (.leaf [0, 1, 0, 4, 6, 10, 0])) (.node (.leaf [0, 1, 6, 0, 7, 9]) (.leaf [0, 2, 3, 2, 4, 5]) (.leaf [0, 1, 2, 3, 2, 4, 5]) (.leaf [0, 1, 0, 4, 5, 6, 0]) (.leaf [0, 1, 0, 4, 5, 6, 0, 1]) (.leaf [0, 1, 2, 3, 2, 7, 0]) (.leaf [0, 1, 2, 3, 2, 4, 10]) (.leaf [0, 1, 2, 7, 0, 8, 9])) (.node (.leaf [0, 1, 0, 4, 6, 10]) (.leaf [0, 2, 9, 2, 9]) (.leaf [0, 1, 2, 9, 2, 9]) (.leaf [0, 2, 7, 8, 2, 8]) (.leaf [0, 1, 2, 3, 8, 9, 4]) (.leaf [0, 6, 0, 8, 7, 0]) (.leaf [0, 6, 0, 8, 7, 0, 1]) (.leaf [0, 2, 7, 0, 8, 9])) (.node (.leaf [0, 1, 6, 2, 7, 9]) (.leaf [0, 2, 3, 4, 5, 9]) (.leaf [0, 1, 2, 3, 4, 5, 9]) (.leaf [0, 1, 2, 7, 8, 2, 8]) (.leaf [0, 1, 2, 3, 4, 11, 8]) (.leaf [0, 1, 2, 3, 8, 7, 0]) (.leaf [0, 1, 2, 9, 2, 9, 10]) (.leaf [0, 1, 2, 3, 7, 0, 9])) (.node (.leaf [0, 1, 6, 2, 7, 8]) (.leaf [0, 2, 3, 2, 9, 4]) (.leaf [0, 1, 2, 3, 2, 9, 4]) (.leaf [0, 1, 0, 4, 6, 0, 10]) (.leaf [0, 1, 2, 8, 9, 4, 9]) (.leaf [0, 1, 0, 4, 6, 10, 4]) (.leaf [0, 1, 2, 7, 4, 8, 9]) (.leaf [0, 1, 4, 6, 10, 0, 8])) (.node (.leaf [0, 6, 0, 7, 8]) (.leaf [0, 2, 3, 2, 9, 4, 5]) (.leaf [0, 1, 2, 3, 2, 9, 4, 5]) (.leaf [0, 1, 4, 10, 6, 0, 8]) (.leaf [0, 1, 2, 3, 4, 5, 8, 9]) (.leaf [0, 1, 0, 2, 8, 7, 0, 10]) (.leaf [0, 1, 4, 10, 6, 2, 8]) (.leaf [0, 1, 1, 4, 6, 10, 1, 0])) (.node (.leaf [0, 2, 3, 3, 4]) (.leaf [0, 1, 2, 3, 3, 4]) (.leaf [0, 4, 6, 0, 8]) (.leaf [0, 1, 2, 3, 4, 8]) (.leaf [0, 2, 3, 3, 7, 0]) (.leaf [0, 1, 2, 3, 3, 7, 4]) (.leaf [0, 6, 0, 8, 7, 4]) (.leaf [0, 1, 2, 3, 8, 7, 4]))) (.node (.node (.leaf [0, 1, 2, 3, 4, 5, 6, 9, 2]) (.leaf [0, 1, 1, 2, 4, 5, 8]) (.leaf [0, 1, 0, 2, 3, 3, 4, 5]) (.leaf [0, 1, 2, 3, 4, 5, 6, 3]) (.leaf [0, 6, 0, 8, 7, 4, 5, 7]) (.leaf [0, 1, 1, 2, 8, 7, 4, 5]) (.leaf [0, 1, 1, 2, 4, 5, 8, 7]) (.leaf [0, 1, 2, 3, 4, 5, 8, 7])) (.node (.leaf [0, 1, 2, 3, 4, 5, 9, 10, 4]) (.leaf [0, 1, 1, 2, 3, 2, 4]) (.leaf [0, 1, 0, 2, 3, 2, 4]) (.leaf [0, 1, 0, 2, 3, 2, 4, 6]) (.leaf [0, 1, 0, 2, 4, 8]) (.leaf [0, 2, 3, 2, 7, 0, 7]) (.leaf [0, 1, 0, 2, 3, 2, 7, 4]) (.leaf [0, 1, 0, 4, 6, 10, 0, 7])) (.node (.leaf [0, 1, 2, 3, 9, 4, 6, 0]) (.leaf [0, 1, 1, 2, 3, 2, 4, 5]) (.leaf [0, 1, 0, 2, 3, 2, 4, 5]) (.leaf [0, 6, 0, 6, 9, 4, 5, 9]) (.leaf [0, 1, 0, 2, 4, 5, 8]) (.leaf [0, 1, 2, 3, 2, 4, 5, 7]) (.leaf [0, 1, 0, 2, 3, 2, 7, 4, 5]) (.leaf [0, 1, 2, 3, 6, 9, 2, 9])) (.node (.leaf [0, 1, 2, 3, 4, 8, 2, 10]) (.leaf [0, 1, 1, 2, 8, 9, 4]) (.leaf [0, 1, 0, 2, 9, 2, 9]) (.leaf [0, 6, 0, 6, 9, 4, 9]) (.leaf [0, 1, 0, 2, 7, 9, 2, 9]) (.leaf [0, 2, 7, 0, 7, 8]) (.leaf [0, 1, 2, 9, 2, 9, 6]) (.leaf [0, 6, 0, 6, 9, 2, 9])) (.node (.leaf [0, 1, 2, 3, 7, 4, 8, 2]) (.leaf [0, 1, 1, 2, 3, 4, 5, 9]) (.leaf [0, 1, 0, 2, 3, 4, 5, 9]) (.leaf [0, 1, 2, 3, 4, 5, 6, 9]) (.leaf [0, 1, 2, 3, 8, 7, 0, 7]) (.leaf [0, 1, 2, 4, 5, 7, 8]) (.leaf [0, 1, 2, 3, 4, 5, 9, 6]) (.leaf [0, 1, 2, 3, 4, 5, 7, 9])) (.node (.leaf [0, 1, 2, 3, 4, 5, 7, 9, 2]) (.leaf [0, 1, 1, 2, 3, 2, 9, 4]) (.leaf [0, 1, 0, 2, 3, 2, 9, 4]) (.leaf [0, 1, 2, 3, 6, 9, 4, 9]) (.leaf [0, 1, 0, 2, 8, 9, 4]) (.leaf [0, 2, 3, 7, 0, 7, 8]) (.leaf [0, 1, 2, 9, 2, 9, 6, 3]) (.leaf [0, 1, 0, 4, 6, 10, 4, 7])) (.node (.leaf [0, 2, 7, 0, 7, 8, 0, 8]) (.leaf [0, 1, 1, 2, 3, 4, 11, 8]) (.leaf [0, 1, 0, 2, 3, 2, 9, 4, 5]) (.leaf [0, 1, 2, 3, 4, 5, 6, 3, 9]) (.leaf [0, 1, 0, 2, 3, 9, 2, 8]) (.leaf [0, 1, 2, 3, 4, 5, 7, 8]) (.leaf [0, 1, 2, 3, 4, 5, 7, 8, 1]) (.leaf [0, 1, 0, 4, 6, 0, 1, 10, 1])) (.node (.leaf [0, 1, 1, 2, 4, 8]) (.leaf [0, 1, 0, 2, 3, 3, 4]) (.leaf [0, 1, 2, 3, 4, 6, 3]) (.leaf [0, 1, 0, 2, 3, 2, 4, 8]) (.leaf [0, 1, 1, 2, 8, 7, 4]) (.leaf [0, 1, 0, 2, 3, 3, 7, 4]) (.leaf [0, 6, 0, 8, 7, 4, 7]) (.leaf [0, 1, 2, 3, 8, 7, 4, 7]))) (.node (.node (.leaf [0, 1, 0, 2, 7, 8]) (.leaf [0, 2, 4, 5, 4]) (.leaf [0, 1, 2, 4, 5, 4]) (.leaf [0, 4, 5, 4, 6, 0]) (.leaf [0, 1, 4, 5, 4, 6, 2]) (.leaf [0, 1, 0, 2, 7, 0]) (.leaf [0, 1, 0, 2, 7, 0, 1]) (.leaf [0, 1, 0, 2, 7, 8, 0])) (.node (.leaf [0, 1, 1, 2, 7, 8, 1]) (.leaf [0, 2, 3, 4, 5, 5]) (.leaf [0, 1, 2, 3, 4, 5, 5]) (.leaf [0, 1, 4, 5, 5, 6, 0]) (.leaf [0, 1, 2, 4, 5, 5, 8]) (.leaf [0, 2, 3, 7, 0, 10]) (.leaf [0, 1, 2, 3, 4, 5, 10]) (.leaf [0, 7, 0, 10, 6, 2, 3])) (.node (.leaf [0, 1, 2, 3, 9, 6]) (.leaf [0, 2, 3, 4, 5, 4]) (.leaf [0, 1, 2, 3, 4, 5, 4]) (.leaf [0, 1, 4, 5, 4, 6, 0]) (.leaf [0, 1, 2, 4, 5, 4, 8]) (.leaf [0, 1, 0, 2, 3, 7, 0]) (.leaf [0, 1, 0, 2, 3, 7, 0, 1]) (.leaf [0, 1, 2, 7, 0, 9, 10])) (.node (.leaf [0, 1, 1, 2, 3, 7, 8]) (.leaf [0, 2, 9, 2, 11]) (.leaf [0, 1, 2, 9, 2, 11]) (.leaf [0, 7, 0, 10, 6, 0]) (.leaf [0, 7, 0, 10, 6, 0, 1]) (.leaf [0, 2, 7, 0, 8, 10]) (.leaf [0, 1, 2, 3, 8, 9, 2]) (.leaf [0, 2, 7, 0, 9, 10])) (.node (.leaf [0, 1, 6, 2, 9, 6]) (.leaf [0, 2, 3, 2, 9, 2]) (.leaf [0, 1, 2, 3, 2, 9, 2]) (.leaf [0, 1, 0, 2, 7, 8, 2]) (.leaf [0, 1, 2, 7, 4, 9, 10]) (.leaf [0, 1, 0, 2, 7, 0, 8]) (.leaf [0, 1, 2, 8, 9, 2, 11]) (.leaf [0, 1, 2, 7, 8, 0, 10])) (.node (.leaf [0, 1, 0, 2, 3, 2, 7, 9]) (.leaf [0, 2, 3, 4, 5, 11]) (.leaf [0, 1, 2, 3, 4, 5, 11]) (.leaf [0, 1, 4, 5, 10, 6, 0]) (.leaf [0, 1, 2, 9, 2, 11, 8]) (.leaf [0, 1, 2, 3, 6, 7, 0]) (.leaf [0, 1, 2, 3, 4, 10, 11]) (.leaf [0, 1, 2, 3, 9, 6, 0])) (.node (.leaf [0, 1, 2, 3, 7, 8, 1]) (.leaf [0, 2, 3, 2, 9, 2, 3]) (.leaf [0, 1, 2, 3, 2, 9, 2, 3]) (.leaf [0, 1, 0, 2, 7, 8, 2, 3]) (.leaf [0, 1, 2, 8, 7, 4, 10]) (.leaf [0, 1, 2, 8, 7, 0, 10]) (.leaf [0, 1, 2, 3, 4, 5, 10, 11]) (.leaf [0, 1, 1, 2, 7, 8, 1, 0])) (.node (.leaf [0, 2, 4, 5, 5]) (.leaf [0, 1, 2, 4, 5, 5]) (.leaf [0, 4, 5, 5, 6, 0]) (.leaf [0, 1, 4, 5, 5, 6, 2]) (.leaf [0, 2, 7, 0, 10]) (.leaf [0, 1, 2, 4, 5, 10]) (.leaf [0, 7, 0, 10, 6, 2]) (.leaf [0, 1, 4, 5, 10, 6, 2]))) (.node (.node (.leaf [0, 1, 2, 4, 5, 7, 0, 8]) (.leaf [0, 1, 1, 2, 4, 5, 4]) (.leaf [0, 1, 0, 2, 4, 5, 4]) (.leaf [0, 4, 5, 4, 6, 0, 6]) (.leaf [0, 1, 0, 4, 5, 4, 6, 2]) (.leaf [0, 1, 0, 2, 4, 5, 4, 7]) (.leaf [0, 1, 0, 2, 4, 10]) (.leaf [0, 1, 0, 2, 7, 8, 0, 6])) (.node (.leaf [0, 1, 2, 3, 4, 5, 11, 8, 2]) (.leaf [0, 1, 1, 2, 3, 4, 10]) (.leaf [0, 1, 0, 2, 3, 4, 5, 5]) (.leaf [0, 1, 1, 4, 10, 6, 2, 3]) (.leaf [0, 1, 1, 2, 3, 4, 10, 6]) (.leaf [0, 1, 2, 3, 4, 5, 7, 5]) (.leaf [0, 7, 0, 10, 6, 2, 3, 6]) (.leaf [0, 1, 2, 3, 4, 5, 10, 6])) (.node (.leaf [0, 1, 2, 3, 4, 5, 6, 11, 4]) (.leaf [0, 1, 1, 2, 3, 4, 5, 4]) (.leaf [0, 1, 0, 2, 3, 4, 5, 4]) (.leaf [0, 1, 2, 3, 4, 5, 4, 6]) (.leaf [0, 1, 0, 4, 5, 4, 6, 2, 3]) (.leaf [0, 6, 0, 6, 9, 2, 3, 11]) (.leaf [0, 1, 0, 2, 3, 4, 10]) (.leaf [0, 1, 2, 3, 6, 9, 4, 11])) (.node (.leaf [0, 1, 2, 3, 4, 5, 10, 6, 0]) (.leaf [0, 1, 1, 2, 8, 9, 2]) (.leaf [0, 1, 0, 2, 9, 2, 11]) (.leaf [0, 2, 9, 2, 11, 7]) (.leaf [0, 1, 2, 9, 2, 11, 7]) (.leaf [0, 6, 0, 6, 9, 2, 11]) (.leaf [0, 1, 0, 2, 7, 9, 4, 11]) (.leaf [0, 6, 0, 6, 9, 4, 11])) (.node (.leaf [0, 1, 2, 3, 4, 10, 6, 0]) (.leaf [0, 1, 1, 2, 3, 2, 9, 2]) (.leaf [0, 1, 0, 2, 3, 2, 9, 2]) (.leaf [0, 2, 9, 2, 11, 7, 5]) (.leaf [0, 1, 2, 8, 7, 0, 7, 4]) (.leaf [0, 1, 2, 3, 6, 9, 2, 11]) (.leaf [0, 1, 0, 2, 8, 9, 2]) (.leaf [0, 1, 0, 2, 7, 8, 2, 6])) (.node (.leaf [0, 1, 2, 3, 7, 0, 9, 2]) (.leaf [0, 1, 1, 2, 3, 4, 5, 11]) (.leaf [0, 1, 0, 2, 3, 4, 5, 11]) (.leaf [0, 1, 2, 3, 4, 6, 10]) (.leaf [0, 1, 2, 3, 4, 5, 11, 7]) (.leaf [0, 1, 2, 3, 4, 5, 7, 11]) (.leaf [0, 1, 4, 5, 10, 6, 0, 6]) (.leaf [0, 1, 2, 3, 4, 5, 6, 11])) (.node (.leaf [0, 2, 7, 0, 10, 9, 2, 11]) (.leaf [0, 1, 1, 2, 3, 4, 10, 11]) (.leaf [0, 1, 0, 2, 3, 2, 9, 2, 3]) (.leaf [0, 1, 2, 3, 4, 5, 6, 10]) (.leaf [0, 1, 2, 3, 4, 5, 6, 10, 1]) (.leaf [0, 1, 2, 3, 4, 5, 7, 5, 11]) (.leaf [0, 1, 0, 2, 3, 9, 4, 10]) (.leaf [0, 1, 0, 2, 7, 0, 1, 8, 1])) (.node (.leaf [0, 1, 1, 2, 4, 10]) (.leaf [0, 1, 0, 2, 4, 5, 5]) (.leaf [0, 1, 1, 4, 10, 6, 2]) (.leaf [0, 1, 0, 4, 5, 5, 6, 2]) (.leaf [0, 1, 2, 4, 5, 7, 5]) (.leaf [0, 1, 0, 2, 4, 5, 4, 10]) (.leaf [0, 7, 0, 10, 6, 2, 6]) (.leaf [0, 1, 4, 5, 10, 6, 2, 6]))) (.node (.node (.leaf [0, 1, 1, 2, 3, 9, 6]) (.leaf [0, 2, 3, 3, 4, 5, 4]) (.leaf [0, 1, 2, 3, 3, 4, 5, 4]) (.leaf [0, 4, 5, 4, 6, 0, 8]) (.leaf [0, 1, 2, 3, 4, 5, 4, 8]) (.leaf [0, 1, 0, 2, 3, 3, 7, 0]) (.leaf [0, 1, 2, 3, 3, 4, 10, 11]) (.leaf [0, 2, 7, 0, 10, 9, 5])) (.node (.leaf [0, 1, 0, 2, 7, 9]) (.leaf [0, 2, 3, 2, 4, 5, 5]) (.leaf [0, 1, 2, 3, 2, 4, 5, 5]) (.leaf [0, 1, 0, 4, 5, 5, 6, 0]) (.leaf [0, 1, 2, 3, 3, 4, 11, 8]) (.leaf [0, 2, 3, 2, 7, 0, 10]) (.leaf [0, 1, 2, 3, 2, 4, 5, 10]) (.leaf [0, 2, 3, 7, 0, 10, 9])) (.node (.leaf [0, 1, 0, 2, 3, 2, 9, 6]) (.leaf [0, 2, 3, 2, 4, 5, 4]) (.leaf [0, 1, 2, 3, 2, 4, 5, 4]) (.leaf [0, 1, 0, 4, 5, 4, 6, 0]) (.leaf [0, 1, 0, 4, 5, 4, 6, 0, 1]) (.leaf [0, 1, 0, 2, 3, 2, 7, 0]) (.leaf [0, 1, 0, 2, 3, 2, 7, 0, 1]) (.leaf [0, 1, 2, 8, 9, 2, 9, 4])) (.node (.leaf [0, 1, 1, 2, 3, 7, 9]) (.leaf [0, 2, 3, 4, 5, 9, 5]) (.leaf [0, 1, 2, 3, 4, 5, 9, 5]) (.leaf [0, 7, 0, 10, 6, 0, 8]) (.leaf [0, 1, 2, 3, 4, 5, 11, 8]) (.leaf [0, 6, 0, 8, 7, 0, 10]) (.leaf [0, 1, 2, 3, 4, 5, 9, 10]) (.leaf [0, 6, 0, 8, 7, 4, 10])) (.node (.leaf [0, 1, 0, 2, 3, 2, 7, 8]) (.leaf [0, 2, 3, 2, 4, 5, 4, 9]) (.leaf [0, 6, 0, 8, 7, 0, 1, 10]) (.leaf [0, 1, 0, 2, 7, 8, 2, 8]) (.leaf [0, 1, 2, 3, 8, 7, 4, 10]) (.leaf [0, 1, 2, 3, 8, 7, 0, 10]) (.leaf [0, 1, 2, 3, 4, 5, 9, 5, 10]) (.leaf [0, 1, 0, 2, 7, 8, 0, 8])) (.node (.leaf [0, 1, 6, 0, 9, 6]) (.leaf [0, 2, 3, 2, 4, 5, 4, 11]) (.leaf [0, 7, 0, 10, 6, 0, 1, 8]) (.leaf [0, 1, 4, 5, 10, 6, 0, 8]) (.leaf [0, 1, 2, 3, 4, 5, 8, 9, 5]) (.leaf [0, 1, 0, 4, 6, 10, 4, 10]) (.leaf [0, 1, 4, 5, 10, 6, 2, 8]) (.leaf [0, 1, 0, 4, 6, 10, 0, 10])) (.node (.leaf [0, 6, 0, 9, 6]) (.leaf [0, 2, 3, 2, 4, 11]) (.leaf [0, 1, 2, 3, 2, 4, 11]) (.leaf [0, 1, 0, 4, 10, 6, 0]) (.leaf [0, 1, 0, 2, 8, 7, 0, 7]) (.leaf [0, 1, 0, 2, 8, 7, 0]) (.leaf [0, 1, 0, 2, 8, 7, 0, 1]) (.leaf [0, 1, 0, 2, 7, 0, 9])) (.node (.leaf [0, 2, 3, 3, 4, 11]) (.leaf [0, 1, 2, 3, 3, 4, 11]) (.leaf [0, 1, 1, 4, 10, 6, 0]) (.leaf [0, 1, 1, 4, 10, 6, 0, 1]) (.leaf [0, 1, 1, 2, 8, 7, 0]) (.leaf [0, 1, 1, 2, 8, 7, 0, 1]) (.leaf [0, 2, 7, 0, 10, 9]) (.leaf [0, 1, 2, 3, 4, 8, 11]))) (.node (.node (.leaf [0, 1, 2, 3, 4, 5, 8, 7, 0]) (.leaf [0, 1, 1, 2, 4, 5, 4, 8]) (.leaf [0, 1, 0, 2, 3, 3, 4, 5, 4]) (.leaf [0, 1, 1, 4, 10, 6, 0, 7, 5]) (.leaf [0, 6, 0, 8, 7, 4, 5, 7, 4]) (.leaf [0, 1, 0, 2, 3, 3, 7, 0, 6]) (.leaf [0, 1, 0, 2, 3, 3, 4, 10]) (.leaf [0, 1, 2, 3, 4, 5, 6, 3, 11])) (.node (.leaf [0, 1, 2, 3, 4, 6, 0, 11]) (.leaf [0, 1, 1, 2, 3, 2, 4, 10]) (.leaf [0, 1, 0, 2, 3, 2, 4, 5, 5]) (.leaf [0, 1, 0, 4, 5, 5, 6, 0, 7]) (.leaf [0, 1, 0, 2, 4, 5, 5, 8]) (.leaf [0, 1, 1, 2, 8, 7, 0, 6, 3]) (.leaf [0, 7, 0, 10, 6, 2, 3, 6, 2]) (.leaf [0, 1, 2, 3, 4, 5, 7, 5, 9])) (.node (.leaf [0, 1, 2, 3, 4, 5, 6, 0, 11]) (.leaf [0, 1, 1, 2, 3, 2, 4, 5, 4]) (.leaf [0, 1, 0, 2, 3, 2, 4, 5, 4]) (.leaf [0, 6, 0, 6, 9, 4, 5, 9, 4]) (.leaf [0, 1, 0, 2, 4, 5, 4, 8]) (.leaf [0, 6, 0, 6, 9, 2, 3, 11, 2]) (.leaf [0, 1, 0, 2, 3, 2, 4, 10]) (.leaf [0, 1, 0, 2, 3, 2, 4, 10, 6])) (.node (.leaf [0, 1, 2, 3, 4, 5, 7, 11, 4]) (.leaf [0, 1, 1, 2, 8, 9, 2, 8]) (.leaf [0, 1, 0, 2, 3, 4, 5, 9, 5]) (.leaf [0, 1, 2, 3, 4, 6, 3, 10]) (.leaf [0, 1, 2, 3, 4, 5, 9, 5, 7]) (.leaf [0, 1, 2, 4, 5, 7, 5, 8]) (.leaf [0, 1, 2, 3, 4, 5, 9, 5, 6]) (.leaf [0, 1, 2, 3, 4, 5, 6, 11, 3])) (.node (.leaf [0, 1, 2, 3, 4, 5, 8, 2, 10]) (.leaf [0, 1, 1, 2, 3, 2, 9, 2, 8]) (.leaf [0, 6, 0, 8, 7, 0, 1, 10, 0]) (.leaf [0, 1, 2, 3, 4, 5, 6, 3, 10]) (.leaf [0, 1, 0, 2, 3, 2, 4, 11, 8]) (.leaf [0, 1, 0, 2, 4, 5, 4, 7, 8]) (.leaf [0, 1, 0, 2, 9, 2, 9, 10]) (.leaf [0, 1, 0, 2, 3, 7, 0, 1, 8, 1])) (.node (.leaf [0, 1, 2, 3, 4, 5, 7, 0, 9]) (.leaf [0, 1, 1, 2, 3, 2, 9, 4, 10]) (.leaf [0, 7, 0, 10, 6, 0, 1, 8, 0]) (.leaf [0, 1, 0, 2, 3, 2, 4, 6, 10]) (.leaf [0, 1, 0, 2, 9, 2, 11, 8]) (.leaf [0, 1, 2, 3, 4, 5, 7, 5, 8]) (.leaf [0, 1, 0, 2, 3, 2, 4, 10, 11]) (.leaf [0, 1, 0, 4, 5, 6, 0, 1, 10, 1])) (.node (.leaf [0, 2, 7, 0, 7, 8, 2, 6]) (.leaf [0, 1, 1, 2, 3, 2, 4, 11]) (.leaf [0, 1, 0, 2, 3, 2, 4, 11]) (.leaf [0, 4, 5, 4, 6, 0, 6, 9]) (.leaf [0, 1, 0, 2, 8, 7, 0, 6]) (.leaf [0, 2, 3, 2, 7, 0, 7, 11]) (.leaf [0, 1, 0, 4, 10, 6, 0, 7]) (.leaf [0, 1, 0, 2, 3, 2, 4, 6, 11])) (.node (.leaf [0, 1, 1, 2, 4, 8, 10]) (.leaf [0, 1, 0, 2, 3, 3, 4, 11]) (.leaf [0, 1, 1, 4, 10, 6, 0, 7]) (.leaf [0, 1, 0, 4, 5, 5, 6, 2, 9]) (.leaf [0, 1, 1, 2, 8, 7, 0, 6]) (.leaf [0, 1, 0, 2, 3, 3, 7, 4, 11]) (.leaf [0, 1, 2, 3, 4, 6, 3, 11]) (.leaf [0, 1, 0, 2, 3, 2, 4, 8, 11]))))
def words1080_2 : Tree8 (List (Fin 12)) := (.node (.node (.node (.leaf [0, 1, 4, 10, 6, 2]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 8, 7, 4]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 7, 0, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 6, 2, 7, 9, 4]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 4, 6, 2, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 7, 4, 8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 4, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf [0, 1, 4, 10, 6, 2, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 8, 7, 4, 7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 4, 5, 6, 7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 7, 9, 2, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 1, 2, 3, 7, 9, 2]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 1, 2, 3, 9, 4, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 4, 5, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf [0, 4, 5, 6, 0, 8, 7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 8, 7, 4, 7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 8, 9, 2, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 7, 4, 8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 4, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 1, 4, 5, 6, 10, 4]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 4, 6, 0, 1, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf [0, 1, 2, 3, 4, 5, 6, 3, 7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 8, 7, 4]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 8, 7, 4, 5]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 9, 4, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 3, 7, 4, 5, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 4, 8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 4, 5, 8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf [0, 1, 0, 2, 7, 8, 0, 1]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 2, 3, 7, 0, 10, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 8, 9, 4, 11]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 7, 8, 2]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 1, 2, 3, 7, 8, 2]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 4, 5, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 0, 1, 8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf [0, 1, 0, 4, 10, 6, 2]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 4, 5, 6, 7, 5]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 8, 9, 2, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 9, 2, 11]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 4, 6, 2, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 4, 5, 9, 5]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 4, 6, 2, 3, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf [0, 1, 2, 3, 4, 5, 8, 11]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 4, 5, 10, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 4, 5, 8, 11, 3]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 2, 3, 4, 5, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 3, 7, 0, 1, 8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 4, 5, 6, 0, 1, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 7, 0, 1, 9]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])) (.node (.node (.leaf [0, 4, 5, 4, 6, 0, 8, 7]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 2, 3, 2, 7, 0, 10, 6]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 8, 9, 2, 8]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 3, 7, 4, 5, 9, 5]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 3, 2, 4, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 4, 5, 4, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.node (.leaf [0, 1, 0, 2, 4, 8, 10]) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf []) (.leaf [])) (.leaf [])))

def word1080 (k : Fin 1080) : List (Fin 12) :=
  if k.1 < 512 then words1080_0.get k.1
  else if k.1 < 1024 then words1080_1.get (k.1 - 512)
  else words1080_2.get (k.1 - 1024)

def applyWord1080 : List (Fin 12) → Fin 1080 → Fin 1080
  | [], k => k
  | r :: rs, k => applyWord1080 rs (genPerm1080 r k)

def checkWords1080 : Bool :=
  allRangePow2 11 0 1080 fun k =>
    if hk : k < 1080 then
      (applyWord1080 (word1080 ⟨k, hk⟩) 0).1 == k
    else true

lemma checkWords1080_true : checkWords1080 = true := by rfl

lemma actC3_word_dot (w : List (Fin 12)) (x : Fin 63 → ℝ) (k : Fin 1080) :
    ∑ a : Fin 63, actC3 (wordToC3 w) x a * stabVerts k a =
      ∑ a : Fin 63, x a * stabVerts (applyWord1080 w k) a := by
  induction w generalizing x k with
  | nil => simp [wordToC3, actC3_one, applyWord1080]
  | cons r rs ih =>
    simp only [wordToC3, actC3_mul, applyWord1080]
    rw [actC3_gen_dot r (actC3 (wordToC3 rs) x) k]
    exact ih x (genPerm1080 r k)

lemma actC3_word1080_dot (x : Fin 63 → ℝ) (k : Fin 1080) :
    ∑ a : Fin 63, actC3 (wordToC3 (word1080 k)) x a * stabVerts 0 a =
      ∑ a : Fin 63, x a * stabVerts k a := by
  rw [actC3_word_dot]
  have h1 := allRangePow2_spec 11 0 1080 _ checkWords1080_true k.1 (Nat.zero_le _) k.2 (by omega)
  simp only [k.2, ↓reduceDIte, beq_iff_eq] at h1
  have h2 : applyWord1080 (word1080 k) 0 = k := Fin.ext h1
  rw [h2]

/-! ### `AvC3` Group-Averaging Operator & Orbit-Stabilizer Identity -/

noncomputable def AvC3 (f : (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) : ℝ :=
  (1 / (Fintype.card Clifford3 : ℝ)) * ∑ g : Clifford3, f (actC3 g x)

lemma card_Clifford3_pos : (0 : ℝ) < (Fintype.card Clifford3 : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := Clifford3)

lemma AvC3_add (f₁ f₂ : (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => f₁ y + f₂ y) x = AvC3 f₁ x + AvC3 f₂ x := by
  unfold AvC3; rw [Finset.sum_add_distrib, mul_add]

lemma AvC3_neg (f : (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => -f y) x = -AvC3 f x := by
  unfold AvC3; rw [Finset.sum_neg_distrib, mul_neg]

lemma AvC3_smul (c : ℝ) (f : (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => c * f y) x = c * AvC3 f x := by
  unfold AvC3; rw [← Finset.mul_sum]; ring

lemma AvC3_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, AvC3 (f i) x := by
  unfold AvC3
  rw [Finset.sum_comm, Finset.mul_sum]

lemma AvC3_const (c : ℝ) (x : Fin 63 → ℝ) : AvC3 (fun _ => c) x = c := by
  unfold AvC3
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card Clifford3 : ℝ) ≠ 0 := ne_of_gt card_Clifford3_pos
  field_simp [hne]

lemma AvC3_nonneg {f : (Fin 63 → ℝ) → ℝ} (hf : ∀ y, 0 ≤ f y) (x : Fin 63 → ℝ) :
    0 ≤ AvC3 f x := by
  unfold AvC3
  have hpos : 0 ≤ 1 / (Fintype.card Clifford3 : ℝ) := le_of_lt (div_pos one_pos card_Clifford3_pos)
  exact mul_nonneg hpos (Finset.sum_nonneg fun g _ => hf (actC3 g x))

lemma AvC3_comp (h : Clifford3) (f : (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => f (actC3 h y)) x = AvC3 f x := by
  unfold AvC3
  refine congrArg ((1 / (Fintype.card Clifford3 : ℝ)) * ·) ?_
  simp_rw [← actC3_mul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ => rfl)

lemma AvC3_word (w : List (Fin 12)) (f : (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => f (actC3 (wordToC3 w) y)) x = AvC3 f x :=
  AvC3_comp (wordToC3 w) f x

lemma AvC3_mul_norm_sq (f : (Fin 63 → ℝ) → ℝ) (x : Fin 63 → ℝ) :
    AvC3 (fun y => (∑ a : Fin 63, (y a) ^ 2) * f y) x = (∑ a : Fin 63, (x a) ^ 2) * AvC3 f x := by
  have heq : ∀ g : Clifford3, (∑ a : Fin 63, (actC3 g x a) ^ 2) * f (actC3 g x) =
      (∑ a : Fin 63, (x a) ^ 2) * f (actC3 g x) := fun g => by rw [actC3_norm_sq]
  unfold AvC3
  simp_rw [heq, ← Finset.mul_sum]
  ring

lemma avg_P8_eq_AvC3 (x : Fin 63 → ℝ) :
    (1 / 1080 : ℝ) * ∑ k : Fin 1080, P8 (∑ a : Fin 63, x a * stabVerts k a) =
      AvC3 (fun y => P8 (∑ a : Fin 63, y a * stabVerts 0 a)) x := by
  have hdouble :
      (Fintype.card Clifford3 : ℝ) * (∑ k : Fin 1080, P8 (∑ a : Fin 63, x a * stabVerts k a)) =
      (1080 : ℝ) * (∑ g : Clifford3, P8 (∑ a : Fin 63, actC3 g x a * stabVerts 0 a)) := by
    have hL : ∑ g : Clifford3, ∑ k : Fin 1080, P8 (∑ a : Fin 63, actC3 g x a * stabVerts k a) =
        (Fintype.card Clifford3 : ℝ) * ∑ k : Fin 1080, P8 (∑ a : Fin 63, x a * stabVerts k a) := by
      simp_rw [actC3_sum_P8, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hR : ∑ k : Fin 1080, ∑ g : Clifford3, P8 (∑ a : Fin 63, actC3 g x a * stabVerts k a) =
        (1080 : ℝ) * ∑ g : Clifford3, P8 (∑ a : Fin 63, actC3 g x a * stabVerts 0 a) := by
      have hk : ∀ k : Fin 1080,
          ∑ g : Clifford3, P8 (∑ a : Fin 63, actC3 g x a * stabVerts k a) =
          ∑ g : Clifford3, P8 (∑ a : Fin 63, actC3 g x a * stabVerts 0 a) := by
        intro k
        simp_rw [← actC3_word1080_dot (actC3 _ x) k, ← actC3_mul]
        exact Fintype.sum_equiv (Equiv.mulRight (wordToC3 (word1080 k))) _ _ (fun _ => rfl)
      simp_rw [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [← hL, Finset.sum_comm, hR]
  unfold AvC3
  have hne : (Fintype.card Clifford3 : ℝ) ≠ 0 := ne_of_gt card_Clifford3_pos
  have h1 : (1 / 1080 : ℝ) * ∑ k : Fin 1080, P8 (∑ a : Fin 63, x a * stabVerts k a) =
      (1 / (1080 * (Fintype.card Clifford3 : ℝ))) *
        ((Fintype.card Clifford3 : ℝ) * ∑ k : Fin 1080, P8 (∑ a : Fin 63, x a * stabVerts k a)) := by
    field_simp [hne]
  rw [h1, hdouble]
  field_simp [hne]

/-! ### Monomials, `XOR ≠ 0` Vanishing, and Word Orbit Reduction -/

def evalMon (m : List (Fin 63)) (x : Fin 63 → ℝ) : ℝ :=
  (m.map (fun a => x a)).prod

lemma evalMon_nil (x : Fin 63 → ℝ) : evalMon [] x = 1 := rfl

lemma evalMon_cons (a : Fin 63) (m : List (Fin 63)) (x : Fin 63 → ℝ) :
    evalMon (a :: m) x = x a * evalMon m x := rfl

lemma evalMon_append (m₁ m₂ : List (Fin 63)) (x : Fin 63 → ℝ) :
    evalMon (m₁ ++ m₂) x = evalMon m₁ x * evalMon m₂ x := by
  simp [evalMon, List.map_append, List.prod_append]

lemma evalMon_perm {m₁ m₂ : List (Fin 63)} (h : m₁.Perm m₂) (x : Fin 63 → ℝ) :
    evalMon m₁ x = evalMon m₂ x :=
  (h.map (fun a => x a)).prod_eq

def insertFin63 (a : Fin 63) : List (Fin 63) → List (Fin 63)
  | [] => [a]
  | b :: bs => if a.1 ≤ b.1 then a :: b :: bs else b :: insertFin63 a bs

def sortFin63 : List (Fin 63) → List (Fin 63)
  | [] => []
  | a :: as => insertFin63 a (sortFin63 as)

lemma insertFin63_perm (a : Fin 63) (l : List (Fin 63)) : (insertFin63 a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    unfold insertFin63
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons b ih).trans (List.Perm.swap a b bs)

lemma sortFin63_perm (l : List (Fin 63)) : (sortFin63 l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a as ih => exact (insertFin63_perm a _).trans (List.Perm.cons a ih)

lemma evalMon_sort (m : List (Fin 63)) (x : Fin 63 → ℝ) :
    evalMon (sortFin63 m) x = evalMon m x :=
  evalMon_perm (sortFin63_perm m) x

def applyWordMonRaw (w : List (Fin 12)) : List (Fin 63) → Bool × List (Fin 63)
  | [] => (false, [])
  | a :: as =>
    let p := applyWord63 w a
    let rest := applyWordMonRaw w as
    (xor p.2 rest.1, p.1 :: rest.2)

def applyWordMon (w : List (Fin 12)) (m : List (Fin 63)) : Bool × List (Fin 63) :=
  let res := applyWordMonRaw w m
  (res.1, sortFin63 res.2)

lemma evalMon_actC3_word (w : List (Fin 12)) (m : List (Fin 63)) (x : Fin 63 → ℝ) :
    evalMon m (actC3 (wordToC3 w) x) =
      sgnReal (applyWordMon w m).1 * evalMon (applyWordMon w m).2 x := by
  have hraw : ∀ l : List (Fin 63),
      evalMon l (actC3 (wordToC3 w) x) =
        sgnReal (applyWordMonRaw w l).1 * evalMon (applyWordMonRaw w l).2 x := by
    intro l
    induction l with
    | nil => simp [evalMon, applyWordMonRaw, sgnReal]
    | cons a as ih =>
      simp only [evalMon_cons, applyWordMonRaw, sgnReal_xor]
      rw [ih, actC3]
      have hp := permOf_wordToC3 w a
      have hp1 : permOf (wordToC3 w).1 a = (applyWord63 w a).1 := congr_arg Prod.fst hp
      have hp2 : sgnBoolOf (wordToC3 w).1 a = (applyWord63 w a).2 := congr_arg Prod.snd hp
      rw [hp1, hp2]
      ring
  rw [hraw m]
  simp only [applyWordMon, evalMon_sort]

lemma AvC3_evalMon_of_word (w : List (Fin 12)) (m m' : List (Fin 63)) (neg : Bool)
    (h : applyWordMon w m = (neg, m')) (x : Fin 63 → ℝ) :
    AvC3 (evalMon m) x = sgnReal neg * AvC3 (evalMon m') x := by
  rw [← AvC3_word w (evalMon m) x]
  have heq : (fun y => evalMon m (actC3 (wordToC3 w) y)) = fun y => sgnReal neg * evalMon m' y := by
    ext y; rw [evalMon_actC3_word, h]
  rw [heq, AvC3_smul]

lemma AvC3_evalMon_eq_zero_of_selfNeg (w : List (Fin 12)) (m : List (Fin 63))
    (h : applyWordMon w m = (true, m)) (x : Fin 63 → ℝ) :
    AvC3 (evalMon m) x = 0 := by
  have h1 := AvC3_evalMon_of_word w m m true h x
  simp [sgnReal] at h1
  linarith

def monXor (m : List (Fin 63)) : Fin 64 :=
  m.foldl (fun acc a => pauliXor acc a.succ) 0

def pauliFlipWord (b : Fin 6) : List (Fin 12) :=
  match b.1 with
  | 0 => [1, 1]
  | 1 => [3, 3]
  | 2 => [5, 5]
  | 3 => [0, 1, 1, 0]
  | 4 => [2, 3, 3, 2]
  | _ => [4, 5, 5, 4]

def basisPauli (b : Fin 6) : Fin 64 :=
  match b.1 with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨4, by decide⟩
  | 3 => ⟨8, by decide⟩
  | 4 => ⟨16, by decide⟩
  | _ => ⟨32, by decide⟩

def checkPauliFlip : Bool :=
  allRangePow2 3 0 6 fun b =>
    if hb : b < 6 then
      allRangePow2 6 0 63 fun a =>
        if ha : a < 63 then
          let p := applyWord63 (pauliFlipWord ⟨b, hb⟩) ⟨a, ha⟩
          (p.1.1 == a) && (p.2 == sympIP (basisPauli ⟨b, hb⟩) ⟨a + 1, by omega⟩)
        else true
    else true

lemma checkPauliFlip_true : checkPauliFlip = true := by rfl

def checkSympNondeg : Bool :=
  allRangePow2 6 1 64 fun u =>
    if hu : u < 64 then
      sympIP (basisPauli 0) ⟨u, hu⟩ || sympIP (basisPauli 1) ⟨u, hu⟩ ||
      sympIP (basisPauli 2) ⟨u, hu⟩ || sympIP (basisPauli 3) ⟨u, hu⟩ ||
      sympIP (basisPauli 4) ⟨u, hu⟩ || sympIP (basisPauli 5) ⟨u, hu⟩
    else true

lemma checkSympNondeg_true : checkSympNondeg = true := by rfl

def checkSympLinBasis (bi : Fin 6) : Bool :=
  allRangePow2 6 0 64 fun v =>
    if hv : v < 64 then
      allRangePow2 6 0 64 fun w =>
        if hw : w < 64 then
          sympIP (basisPauli bi) (pauliXor ⟨v, hv⟩ ⟨w, hw⟩) ==
            xor (sympIP (basisPauli bi) ⟨v, hv⟩) (sympIP (basisPauli bi) ⟨w, hw⟩)
        else true
    else true

lemma checkSympLinBasis_0 : checkSympLinBasis 0 = true := by rfl
lemma checkSympLinBasis_1 : checkSympLinBasis 1 = true := by rfl
lemma checkSympLinBasis_2 : checkSympLinBasis 2 = true := by rfl
lemma checkSympLinBasis_3 : checkSympLinBasis 3 = true := by rfl
lemma checkSympLinBasis_4 : checkSympLinBasis 4 = true := by rfl
lemma checkSympLinBasis_5 : checkSympLinBasis 5 = true := by rfl

lemma sympIP_basis_xor (b : Fin 6) (v w : Fin 64) :
    sympIP (basisPauli b) (pauliXor v w) = xor (sympIP (basisPauli b) v) (sympIP (basisPauli b) w) := by
  have hlin : checkSympLinBasis b = true := by
    fin_cases b
    · exact checkSympLinBasis_0
    · exact checkSympLinBasis_1
    · exact checkSympLinBasis_2
    · exact checkSympLinBasis_3
    · exact checkSympLinBasis_4
    · exact checkSympLinBasis_5
  have h1 := allRangePow2_spec 6 0 64 _ hlin v.1 (Nat.zero_le _) v.2 (by omega)
  simp only [v.2, ↓reduceDIte] at h1
  have h2 := allRangePow2_spec 6 0 64 _ h1 w.1 (Nat.zero_le _) w.2 (by omega)
  simp only [w.2, ↓reduceDIte, beq_iff_eq] at h2
  exact h2

lemma AvC3_evalMon_eq_zero_of_xor_ne_zero (m : List (Fin 63)) (hx : monXor m ≠ 0) (x : Fin 63 → ℝ) :
    AvC3 (evalMon m) x = 0 := by
  have hex : ∃ b : Fin 6, sympIP (basisPauli b) (monXor m) = true := by
    have hpos : 0 < (monXor m).1 := Nat.pos_of_ne_zero (fun h0 => hx (Fin.ext h0))
    have h1 := allRangePow2_spec 6 1 64 _ checkSympNondeg_true (monXor m).1 hpos (monXor m).2 (by omega)
    simp only [(monXor m).2, ↓reduceDIte, Bool.or_eq_true] at h1
    rcases h1 with (((((h | h) | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  obtain ⟨b, hb⟩ := hex
  have hflip : ∀ a : Fin 63,
      applyWord63 (pauliFlipWord b) a = (a, sympIP (basisPauli b) a.succ) := by
    intro a
    have h1 := allRangePow2_spec 3 0 6 _ checkPauliFlip_true b.1 (Nat.zero_le _) b.2 (by omega)
    simp only [b.2, ↓reduceDIte] at h1
    have h2 := allRangePow2_spec 6 0 63 _ h1 a.1 (Nat.zero_le _) a.2 (by omega)
    simp only [a.2, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h2
    exact Prod.ext (Fin.ext h2.1) h2.2
  have hact : ∀ (y : Fin 63 → ℝ) (l : List (Fin 63)) (acc : Fin 64),
      evalMon l (actC3 (wordToC3 (pauliFlipWord b)) y) =
        sgnReal (xor (sympIP (basisPauli b) acc) (sympIP (basisPauli b) (l.foldl (fun u a => pauliXor u a.succ) acc))) *
        evalMon l y := by
    intro y l
    induction l with
    | nil => intro acc; simp [evalMon, sgnReal]
    | cons a as ih =>
      intro acc
      simp only [evalMon_cons, List.foldl_cons]
      rw [ih (pauliXor acc a.succ), actC3]
      have hp := permOf_wordToC3 (pauliFlipWord b) a
      rw [hflip a] at hp
      have hp1 : permOf (wordToC3 (pauliFlipWord b)).1 a = a := congr_arg Prod.fst hp
      have hp2 : sgnBoolOf (wordToC3 (pauliFlipWord b)).1 a = sympIP (basisPauli b) a.succ := congr_arg Prod.snd hp
      rw [hp1, hp2, sympIP_basis_xor b acc a.succ]
      have hbool : ∀ p q r : Bool, sgnReal q * sgnReal (xor (xor p q) r) = sgnReal (xor p r) := by
        intro p q r; cases p <;> cases q <;> cases r <;> norm_num [sgnReal]
      calc sgnReal (sympIP (basisPauli b) a.succ) * y a *
            (sgnReal (xor (xor (sympIP (basisPauli b) acc) (sympIP (basisPauli b) a.succ))
              (sympIP (basisPauli b) (as.foldl (fun u c => pauliXor u c.succ) (pauliXor acc a.succ)))) *
              evalMon as y)
          = (sgnReal (sympIP (basisPauli b) a.succ) *
              sgnReal (xor (xor (sympIP (basisPauli b) acc) (sympIP (basisPauli b) a.succ))
                (sympIP (basisPauli b) (as.foldl (fun u c => pauliXor u c.succ) (pauliXor acc a.succ))))) *
            (y a * evalMon as y) := by ring
        _ = sgnReal (xor (sympIP (basisPauli b) acc)
              (sympIP (basisPauli b) (as.foldl (fun u c => pauliXor u c.succ) (pauliXor acc a.succ)))) *
            (y a * evalMon as y) := by rw [hbool]
  have heq : (fun y => evalMon m (actC3 (wordToC3 (pauliFlipWord b)) y)) = fun y => -evalMon m y := by
    ext y
    have h0 := hact y m 0
    have hs0 : sympIP (basisPauli b) 0 = false := by fin_cases b <;> rfl
    rw [hs0, Bool.false_xor] at h0
    change evalMon m (actC3 (wordToC3 (pauliFlipWord b)) y) = sgnReal (sympIP (basisPauli b) (monXor m)) * evalMon m y at h0
    rw [h0, hb]
    simp [sgnReal]
  have hinv := AvC3_word (pauliFlipWord b) (evalMon m) x
  rw [heq, AvC3_neg] at hinv
  linarith

end Stab3Purity
