module

public import BipartiteMstPnc.RankBasic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace RankMST

variable {n : ℕ}

/-- A finite sum of statistics may be evaluated along the same random edge order. -/
private theorem draw_sum {ι : Type} (s : Finset ι) (F : ι → X n → ℝ)
    (t : ℕ) (P : Finset (E n)) (C : Vertex n → Vertex n → Prop) (x : X n) :
    rankDraw n (fun y => ∑ i ∈ s, F i y) t P C x =
      ∑ i ∈ s, rankDraw n (F i) t P C x := by
  induction t generalizing P C x with
  | zero => simp only [rankDraw]
  | succ t ih =>
    simp only [rankDraw]
    rw [← Finset.mul_sum, Finset.sum_comm (s := s) (t := P)]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : C (.inl e.1) (.inr e.2) <;> simp [h, ih]

private theorem avg_sum {ι : Type} (s : Finset ι) (F : ι → X n → ℝ) :
    avg (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, avg (F i) :=
  draw_sum s F _ _ _ _

private theorem avg_ite (p : Prop) [Decidable p] (F : X n → ℝ) :
    avg (fun x => if p then F x else 0) = if p then avg F else 0 := by
  have hz : avg (n := n) (fun _ => 0) = 0 := by
    simpa only [Finset.sum_empty] using
      avg_sum (n := n) (∅ : Finset Unit) (fun _ _ => 0)
  by_cases h : p <;> simp [h, hz]

private theorem adj_count (e : E n) (v : ℝ) :
    (∑ f : E n, if adj e f then v else 0) = 2 * ((n : ℝ) - 1) * v := by
  have split (f : E n) :
      (if adj e f then v else 0) =
      (if e.1 = f.1 then v else 0) + (if e.2 = f.2 then v else 0) -
        (if e = f then 2 * v else 0) := by
    by_cases he : e = f
    · subst f
      simp [adj, two_mul]
    by_cases h₁ : e.1 = f.1
    · have h₂ : e.2 ≠ f.2 := fun h₂ => he (Prod.ext h₁ h₂)
      simp [adj, he, h₁, h₂]
    simp [adj, he, h₁]
  simp_rw [split]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm (f := fun (u _ : Fin n) => if e.1 = u then v else 0)]
  simp
  ring

private theorem distinct_count (e : E n) (v : ℝ) :
    (∑ f : E n, if e ≠ f then v else 0) = ((n : ℝ) ^ 2 - 1) * v := by
  have split (f : E n) :
      (if e ≠ f then v else 0) = v - (if e = f then v else 0) := by
    by_cases h : e = f <;> simp [h]
  simp_rw [split, Finset.sum_sub_distrib]
  simp [E]
  ring

private theorem phi_sum (n : ℕ) :
    avg (phi (n := n)) = ∑ a : E n, ∑ b : E n,
      if adj a b then kruskalJoint n a b else 0 := by
  unfold phi
  simp_rw [avg_sum, avg_ite]
  rfl

private theorem distinct_sum (n : ℕ) :
    avg (distinct (n := n)) = ∑ a : E n, ∑ b : E n,
      if a ≠ b then kruskalJoint n a b else 0 := by
  unfold distinct
  simp_rw [avg_sum, avg_ite]
  rfl

private theorem adj_mass (e f : E n) (h : adj e f)
    (hj : ∀ a b c d : E n, a ≠ b → c ≠ d → (adj a b ↔ adj c d) →
      kruskalJoint n a b = kruskalJoint n c d) :
    avg (phi (n := n)) =
      kruskalJoint n e f * (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
  have term (a b : E n) :
      (if adj a b then kruskalJoint n a b else 0) =
      (if adj a b then kruskalJoint n e f else 0) := by
    by_cases hab : adj a b
    · rw [ite_eq_left hab, ite_eq_left hab, hj a b e f hab.1 h.1 (iff_of_true hab h)]
    rw [ite_eq_right hab, ite_eq_right hab]
  rw [phi_sum]
  simp_rw [term, adj_count]
  simp [E]
  ring

private theorem disj_mass (e f : E n) (h : e ≠ f) (h' : ¬adj e f)
    (hj : ∀ a b c d : E n, a ≠ b → c ≠ d → (adj a b ↔ adj c d) →
      kruskalJoint n a b = kruskalJoint n c d) :
    avg (distinct (n := n)) - avg (phi (n := n)) =
      kruskalJoint n e f * ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by
  have term (a b : E n) :
      (if a ≠ b then kruskalJoint n a b else 0) -
      (if adj a b then kruskalJoint n a b else 0) =
      (if a ≠ b then kruskalJoint n e f else 0) -
      (if adj a b then kruskalJoint n e f else 0) := by
    by_cases hab : adj a b
    · simp [hab, hab.1]
    by_cases hne : a ≠ b
    · rw [hj a b e f hne h (iff_of_false hab h')]
    simp [hab, hne]
  rw [distinct_sum, phi_sum]
  simp_rw [← Finset.sum_sub_distrib, term]
  simp_rw [Finset.sum_sub_distrib, distinct_count, adj_count]
  simp [E]
  ring

theorem identify (n : ℕ) (hn : 2 ≤ n)
    (ht : avg (total (n := n)) = 2 * (n : ℝ) - 1)
    (hd : avg (distinct (n := n)) = (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2))
    (hp : avg (phi (n := n)) = expectedPhi (initState n n (by omega) (by omega)))
    (hm : ∀ a b : E n, kruskalMarg n a = kruskalMarg n b)
    (hj : ∀ a b c d : E n, a ≠ b → c ≠ d → (adj a b ↔ adj c d) →
      kruskalJoint n a b = kruskalJoint n c d)
    (e f : E n) (h : e ≠ f) :
    kruskalMarg n e = p0 n n ∧ kruskalMarg n f = p0 n n ∧
      kruskalJoint n e f = (if e.1 = f.1 ∨ e.2 = f.2 then pAdj n else pDisj n) := by
  have hn₁ : 1 ≤ n := by omega
  have hn₂ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hpos : 0 < (n : ℝ) - 1 := sub_pos.mpr hn₂
  have marg (a : E n) : kruskalMarg n a = p0 n n := by
    have sum : avg (total (n := n)) = ∑ b : E n, kruskalMarg n b :=
      avg_sum Finset.univ (fun b x => x b)
    rw [p0, eq_div_iff (by positivity), ← two_mul, ← ht, sum]
    simp_rw [fun b => hm b a]
    simp [E, mul_comm]
  refine ⟨marg e, marg f, ?_⟩
  split
  · next ha =>
    rw [pAdj, dite_eq_left hn₁, eq_div_iff (by positivity), ← hp, adj_mass e f ⟨h, ha⟩ hj]
  · next ha =>
    rw [pDisj, dite_eq_left hn₁, eq_div_iff (by positivity), ← hd, ← hp,
      disj_mass e f h (fun he => ha he.2) hj]

end RankMST
