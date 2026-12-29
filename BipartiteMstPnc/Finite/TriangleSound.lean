module

public import BipartiteMstPnc.Finite.Triangle
public import BipartiteMstPnc.Finite.FastSound
public import BipartiteMstPnc.Finite.TestSound

/-!
# Correctness of the triangular fold

The invariant records the recurrence on completed rows and the current
prefix. Changing unfilled cells preserves it because every proper child,
after reflection, precedes the cell being computed. Symmetry of the
recurrence then gives the other half of the square.
-/

@[expose] public section

namespace MstDisjoint.Triangle

theorem mirror_of_le (R : ℕ → ℕ → ℕ) {i j : ℕ} (h : j ≤ i) :
    mirror R i j = R i j := by
  simp only [mirror, Bool.cond_eq_ite, Nat.ble_eq, ite_eq_left h]

theorem mirror_of_lt (R : ℕ → ℕ → ℕ) {i j : ℕ} (h : i < j) :
    mirror R i j = R j i := by
  simp only [mirror, Bool.cond_eq_ite, Nat.ble_eq, ite_eq_right (Nat.not_le_of_lt h)]

theorem mirror_comm (R : ℕ → ℕ → ℕ) (i j : ℕ) :
    mirror R i j = mirror R j i := by
  rcases lt_trichotomy i j with h | h | h
  · rw [mirror_of_lt R h, mirror_of_le R (Nat.le_of_lt h)]
  · rw [h]
  · rw [mirror_of_lt R h, mirror_of_le R (Nat.le_of_lt h)]

/-- The full rectangle never contributes to its own step. -/
theorem step_congr (N L z : ℕ) {T U : ℕ → ℕ → ℕ} {a b : ℕ}
    (h : ∀ i ≤ a, ∀ j ≤ b, ¬(i = a ∧ j = b) → T i j = U i j) :
    step N L z T a b = step N L z U a b := by
  unfold step
  refine congrArg₂ Nat.sub rfl ?_
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases he : i = a ∧ j = b
  · simp only [ite_eq_left he]
  · rw [h i (Finset.mem_range_succ_iff.mp hi) j (Finset.mem_range_succ_iff.mp hj) he]

theorem step_comm (N L z : ℕ) (R : ℕ → ℕ → ℕ) (a b : ℕ) :
    step N L z (mirror R) a b = step N L z (mirror R) b a := by
  unfold step
  rw [Nat.mul_comm b a, Nat.add_comm b a]
  refine congrArg₂ Nat.sub rfl ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : i = a ∧ j = b
  · have he' : j = b ∧ i = a := ⟨he.2, he.1⟩
    rw [ite_eq_left he, ite_eq_left he']
  · have he' : ¬(j = b ∧ i = a) := fun h => he ⟨h.2, h.1⟩
    have hb : boundary a b i j = boundary b a j i :=
      Nat.add_comm (i * (b - j)) (j * (a - i))
    have hm : mult a b i j = mult b a j i := by
      rw [← fastMult_eq a b i j, ← fastMult_eq b a j i]
      exact Nat.mul_comm (fastChoose a i) (fastChoose b j)
    rw [ite_eq_right he, ite_eq_right he', hb, hm, mirror_comm R i j]

/-- Entries of the lower triangle preceding the pair `(a,b)` satisfy the step. -/
def Valid (N L z a b : ℕ) (R : ℕ → ℕ → ℕ) : Prop :=
  ∀ i j, j ≤ i → (i < a ∨ i = a ∧ j < b) → R i j = step N L z (mirror R) i j

/-- Agreement before the next cell suffices for every step up to and including it. -/
theorem step_prefix (N L z : ℕ) {a b : ℕ} {R S : ℕ → ℕ → ℕ}
    (he : ∀ i j, j ≤ i → (i < a ∨ i = a ∧ j < b) → R i j = S i j)
    (i j : ℕ) (hji : j ≤ i) (hij : i < a ∨ i = a ∧ j ≤ b) :
    step N L z (mirror R) i j = step N L z (mirror S) i j := by
  apply step_congr
  intro p hp q hq hne
  rcases le_total q p with hqp | hpq
  · rw [mirror_of_le R hqp, mirror_of_le S hqp]
    exact he p q hqp (by omega)
  · rw [mirror_comm R p q, mirror_comm S p q, mirror_of_le R hpq, mirror_of_le S hpq]
    exact he q p hpq (by omega)

theorem keep_valid {N L z a b : ℕ} {R S : ℕ → ℕ → ℕ}
    (h : Valid N L z a b R)
    (he : ∀ i j, j ≤ i → (i < a ∨ i = a ∧ j < b) → R i j = S i j) :
    Valid N L z a b S := by
  intro i j hji hij
  calc
    S i j = R i j := (he i j hji hij).symm
    _ = step N L z (mirror R) i j := h i j hji hij
    _ = step N L z (mirror S) i j := step_prefix N L z he i j hji (by omega)

theorem advance {N L z a b : ℕ} {R : ℕ → ℕ → ℕ} {r : ℕ → ℕ}
    (h : Valid N L z a b (putRow R a r))
    (x : ℕ) (hx : x = step N L z (mirror (putRow R a r)) a b) :
    Valid N L z a (b + 1) (putRow R a (putCell r b x)) := by
  have he : ∀ i j, j ≤ i → (i < a ∨ i = a ∧ j < b) →
      putRow R a r i j = putRow R a (putCell r b x) i j := by
    intro i j _ hij
    rcases hij with hi | ⟨_, hj⟩
    · simp only [putRow, Bool.cond_eq_ite, Nat.beq_eq, ite_eq_right (Nat.ne_of_lt hi)]
    · simp only [putRow, putCell, Bool.cond_eq_ite, Nat.beq_eq, ite_eq_right (Nat.ne_of_lt hj)]
  intro i j hji hij
  by_cases hnew : i = a ∧ j = b
  · obtain ⟨hi, hj⟩ := hnew
    subst i
    subst j
    calc
      putRow R a (putCell r b x) a b = x := by
        simp only [putRow, putCell, Bool.cond_eq_ite, Nat.beq_eq, ite_true]
      _ = step N L z (mirror (putRow R a r)) a b := hx
      _ = _ := step_prefix N L z he a b hji (Or.inr ⟨rfl, le_rfl⟩)
  · exact keep_valid h he i j hji (by omega)

theorem fill_valid {N L z a : ℕ} {R : ℕ → ℕ → ℕ}
    (h : Valid N L z a 0 R) (b : ℕ) :
    Valid N L z a b (putRow R a (fillRow N L z R a b)) := by
  induction b with
  | zero =>
    change Valid N L z a 0 (putRow R a emptyRow)
    apply keep_valid h
    intro i j _ hij
    have hia : i ≠ a := by omega
    simp only [putRow, Bool.cond_eq_ite, Nat.beq_eq, ite_eq_right hia]
  | succ b ih =>
    exact advance ih _ (fastStep_eq N L z (mirror (putRow R a (fillRow N L z R a b))) a b)

theorem rows_valid (N L z a : ℕ) : Valid N L z a 0 (rows N L z a) := by
  induction a with
  | zero =>
    intro i j _ hij
    omega
  | succ a ih =>
    intro i j hji hij
    exact fill_valid ih (a + 1) i j hji (by omega)

/-- The reflected table passes the entire square check at every size. -/
theorem grid (N L z n : ℕ) : gridOK N L z (table N L z n) n = true := by
  let R := rows N L z (Nat.succ n)
  have half (i j : ℕ) (hi : i < Nat.succ n) (hji : j ≤ i) :
      mirror R i j = step N L z (mirror R) i j := by
    rw [mirror_of_le R hji]
    exact rows_valid N L z (Nat.succ n) i j hji (Or.inl hi)
  simp only [gridOK, rowOK, fastAll_iff, Nat.beq_eq, fastStep_eq]
  intro i hi j hj
  change mirror R i j = step N L z (mirror R) i j
  rcases le_total j i with hji | hij
  · exact half i j hi hji
  · rw [mirror_comm R i j, step_comm N L z R i j]
    exact half j i hj hij

end MstDisjoint.Triangle
