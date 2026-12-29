module

public import RechtReAMGM.DegreeSix.Bilinear
public import RechtReAMGM.DegreeSix.KroneckerSound

/-!
# Soundness of successive row combinations

The dot product truncates to the shorter input. Consequently its first
argument admits zero-padded addition, even when the two lengths differ.
A width hypothesis enters only when identifying a row with its contribution
to the transposed matrix.
-/

@[expose] public section

namespace RechtReAMGM.DegreeSix.Core.Box

private theorem dot_add : ∀ (r s w : ZPoly),
    dot (ZPoly.add r s) w = dot r w + dot s w
  | [], s, w => (zero_add (dot s w)).symm
  | a :: r, [], w => (add_zero (dot (a :: r) w)).symm
  | _ :: _, _ :: _, [] => rfl
  | a :: r, c :: s, x :: w => by
    change (a + c) * x + dot (ZPoly.add r s) w =
      (a * x + dot r w) + (c * x + dot s w)
    rw [dot_add r s w, add_mul, add_add_add_comm]

private theorem dot_smul (c : ℤ) : ∀ (r w : ZPoly),
    dot (ZPoly.smul c r) w = c * dot r w
  | [], _ => (mul_zero c).symm
  | _ :: _, [] => (mul_zero c).symm
  | a :: r, x :: w => by
    change c * a * x + dot (ZPoly.smul c r) w = c * (a * x + dot r w)
    rw [dot_smul c r w, mul_add, mul_assoc]

private theorem map_add (cols : IMat) (r s : ZPoly) :
    cols.map (dot (ZPoly.add r s)) = ZPoly.add (cols.map (dot r)) (cols.map (dot s)) := by
  induction cols with
  | nil => rfl
  | cons w cols ih => exact congrArg₂ List.cons (dot_add r s w) ih

private theorem map_smul (cols : IMat) (c : ℤ) (r : ZPoly) :
    cols.map (dot (ZPoly.smul c r)) = ZPoly.smul c (cols.map (dot r)) := by
  induction cols with
  | nil => rfl
  | cons w cols ih => exact congrArg₂ List.cons (dot_smul c r w) ih

private theorem first_row (k : ℕ) (M : IMat) (w r : ZPoly) (c : ℤ) (hw : w.length = k) :
    (transpose k (w :: M)).map (dot (c :: r)) =
      ZPoly.add (ZPoly.smul c w) ((transpose k M).map (dot r)) := by
  subst k
  induction w generalizing M with
  | nil => rfl
  | cons x w ih =>
    exact congrArg (List.cons (c * x + dot r (M.map fun v => v.headD 0))) (ih (M.map List.tail))

private theorem good_zeros (b : ℕ) (r : ZPoly) (h : ∀ x ∈ r, x = 0) : Good b r zero := by
  induction r with
  | nil => exact good_zero b
  | cons a r ih =>
    rw [List.forall_mem_cons] at h
    rw [h.1]
    obtain ⟨he, hs⟩ := ih h.2
    constructor
    · change ZPoly.eval r (Int.ofNat b) = 0 at he
      change (0 : ℤ) + (b : ℤ) * ZPoly.eval r (Int.ofNat b) = 0
      rw [he, mul_zero, zero_add]
    · change 0 + sumAbs r ≤ zero.2
      rw [Nat.zero_add]
      exact hs

private theorem dot_zeros (r w : ZPoly) (h : ∀ x ∈ r, x = 0) : dot r w = 0 := by
  induction r generalizing w with
  | nil => rfl
  | cons a r ih =>
    rw [List.forall_mem_cons] at h
    cases w with
    | nil => rfl
    | cons x w =>
      change a * x + dot r w = 0
      rw [h.1, ih w h.2, zero_mul, zero_add]

private theorem zeros (k : ℕ) (M : IMat) (r : ZPoly) (h : (∀ x ∈ r, x = 0) ∨ M = []) :
    ∀ x ∈ (transpose k M).map (dot r), x = 0 := by
  induction k generalizing M with
  | zero => simp [transpose]
  | succ k ih =>
    rw [transpose, List.map_cons, List.forall_mem_cons]
    refine ⟨?_, ih (M.map List.tail) (h.imp_right (by rintro rfl; rfl))⟩
    rcases h with hr | rfl
    · exact dot_zeros r _ hr
    · cases r <;> rfl

private theorem single_good (b k : ℕ) (M : IMat) (r : ZPoly)
    (hw : ∀ v ∈ M, v.length = k) :
    Good b ((transpose k M).map (dot r)) (lin r (M.map (ofPoly b))) := by
  induction r generalizing M with
  | nil => exact good_zeros b _ (zeros k M [] (.inl (by simp)))
  | cons c r ih =>
    cases M with
    | nil => exact good_zeros b _ (zeros k [] (c :: r) (.inr rfl))
    | cons w M =>
      rw [List.forall_mem_cons] at hw
      rw [first_row k M w r c hw.1]
      exact ((good_ofPoly b w).smul c).add (ih M hw.2)

/-- The packed action represents the coefficient vector of the row product r C T. -/
theorem action_good (b k : ℕ) (C T : IMat) (r : List ℤ)
    (hc : ∀ v ∈ C, v.length = k) (ht : ∀ v ∈ T, v.length = k) :
    Good b ((transpose k T).map (dot ((transpose k C).map (dot r)))) (action b C T r) := by
  unfold action
  induction r generalizing C with
  | nil => exact good_zeros b _ (zeros k T _ (.inl (zeros k C [] (.inl (by simp)))))
  | cons c r ih =>
    cases C with
    | nil => exact good_zeros b _ (zeros k T _ (.inl (zeros k [] (c :: r) (.inr rfl))))
    | cons w C =>
      rw [List.forall_mem_cons] at hc
      rw [first_row k C w r c hc.1, map_add, map_smul]
      exact ((single_good b k T w ht).smul c).add (ih C hc.2)

end RechtReAMGM.DegreeSix.Core.Box
