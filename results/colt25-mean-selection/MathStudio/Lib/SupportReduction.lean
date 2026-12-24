import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open BigOperators Finset

namespace MathStudio.Lib.SupportReduction

/-- Finite linear-algebra support reduction (Carathéodory pivot on the lower boundary):
Given a nonnegative probability distribution `p` on a finite set `s : Finset α` with
zero mean `∑ k ∈ s, p k * y k c = 0` (`c : Fin d`) and linear objective
`∑ k ∈ s, p k * f k ≤ V`, there exists a subset `s' ⊆ s` with `s'.card ≤ d + 1`
and nonnegative weights `p'` on `s'` preserving total mass `1` and zero mean while
not increasing the objective `∑ k ∈ s', p' k * f k ≤ V`. -/
theorem exists_sparse_weights {α : Type*} [DecidableEq α] {d : ℕ}
    (y : α → Fin d → ℝ) (f : α → ℝ) (V : ℝ) :
    ∀ (m : ℕ) (s : Finset α) (p : α → ℝ),
      s.card = m →
      (∀ k ∈ s, 0 ≤ p k) →
      (∑ k ∈ s, p k = 1) →
      (∀ c : Fin d, ∑ k ∈ s, p k * y k c = 0) →
      (∑ k ∈ s, p k * f k ≤ V) →
      ∃ (s' : Finset α) (p' : α → ℝ),
        s' ⊆ s ∧
        s'.card ≤ d + 1 ∧
        (∀ k ∈ s', 0 ≤ p' k) ∧
        (∑ k ∈ s', p' k = 1) ∧
        (∀ c : Fin d, ∑ k ∈ s', p' k * y k c = 0) ∧
        (∑ k ∈ s', p' k * f k ≤ V) := by
  intro m
  induction m with
  | zero =>
    intro s p hcard _ hsum _ _
    have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hs
    simp at hsum
  | succ m ih =>
    intro s p hcard hp_nn hsum hmean hobj
    by_cases hle : m + 1 ≤ d + 1
    · exact ⟨s, p, Finset.Subset.refl s, hcard ▸ hle, hp_nn, hsum, hmean, hobj⟩
    · have hgt : d + 1 < s.card := by omega
      by_cases hzero : ∃ k₀ ∈ s, p k₀ = 0
      · obtain ⟨k₀, hk₀s, hpk₀⟩ := hzero
        have hcard' : (s.erase k₀).card = m := by
          rw [Finset.card_erase_of_mem hk₀s, hcard]; omega
        obtain ⟨s', p', hs'sub, hs'card, hs'nn, hs'sum, hs'mean, hs'obj⟩ :=
          ih (s.erase k₀) p hcard'
            (fun k hk => hp_nn k (Finset.mem_of_mem_erase hk))
            (by
              have := Finset.add_sum_erase s p hk₀s
              linarith)
            (fun c => by
              have := Finset.add_sum_erase s (fun k => p k * y k c) hk₀s
              rw [hpk₀, zero_mul, zero_add] at this
              linarith [hmean c])
            (by
              have := Finset.add_sum_erase s (fun k => p k * f k) hk₀s
              rw [hpk₀, zero_mul, zero_add] at this
              linarith)
        exact ⟨s', p', Finset.Subset.trans hs'sub (Finset.erase_subset k₀ s),
          hs'card, hs'nn, hs'sum, hs'mean, hs'obj⟩
      · push Not at hzero
        have hp_pos : ∀ k ∈ s, 0 < p k :=
          fun k hk => lt_of_le_of_ne (hp_nn k hk) (Ne.symm (hzero k hk))
        let L : (s → ℝ) →ₗ[ℝ] (Option (Fin d) → ℝ) :=
          { toFun := fun v opt =>
              match opt with
              | none => ∑ k : s, v k
              | some c => ∑ k : s, v k * y k.1 c
            map_add' := fun v w => by
              ext opt
              cases opt with
              | none => simp [Finset.sum_add_distrib]
              | some c => simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun r v => by
              ext opt
              cases opt with
              | none => simp [Finset.mul_sum]
              | some c =>
                simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
        have hnotinj : ¬ Function.Injective L := by
          intro hinj
          have hr1 : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ (s → ℝ) :=
            LinearMap.finrank_range_of_inj hinj
          have hr2 : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Option (Fin d) → ℝ) :=
            Submodule.finrank_le (LinearMap.range L)
          have h1 : Module.finrank ℝ (s → ℝ) = s.card := by
            rw [Module.finrank_pi, Fintype.card_coe]
          have h2 : Module.finrank ℝ (Option (Fin d) → ℝ) = d + 1 := by
            rw [Module.finrank_pi, Fintype.card_option, Fintype.card_fin]
          omega
        have hexv : ∃ v : s → ℝ, v ≠ 0 ∧ L v = 0 := by
          by_contra hall
          push Not at hall
          apply hnotinj
          intro a b hab
          have hsub : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
          have hzero_ab : a - b = 0 := by
            by_contra hne
            exact hall (a - b) hne hsub
          exact sub_eq_zero.mp hzero_ab
        obtain ⟨v0, hv0_ne, hv0_ker⟩ := hexv
        have hv_exists : ∃ v : s → ℝ,
            v ≠ 0 ∧
            (∑ k : s, v k = 0) ∧
            (∀ c : Fin d, ∑ k : s, v k * y k.1 c = 0) ∧
            (∑ k : s, v k * f k.1 ≤ 0) := by
          have hv0_sum : ∑ k : s, v0 k = 0 := congrFun hv0_ker none
          have hv0_mean : ∀ c : Fin d, ∑ k : s, v0 k * y k.1 c = 0 := fun c => congrFun hv0_ker (some c)
          by_cases hle0 : ∑ k : s, v0 k * f k.1 ≤ 0
          · exact ⟨v0, hv0_ne, hv0_sum, hv0_mean, hle0⟩
          · refine ⟨-v0, neg_ne_zero.mpr hv0_ne, ?_, ?_, ?_⟩
            · rw [show (∑ k : s, (-v0) k) = -(∑ k : s, v0 k) by
                simp only [Pi.neg_apply, Finset.sum_neg_distrib], hv0_sum, neg_zero]
            · intro c
              rw [show (∑ k : s, (-v0) k * y k.1 c) = -(∑ k : s, v0 k * y k.1 c) by
                simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib], hv0_mean c, neg_zero]
            · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
              linarith
        obtain ⟨v, hv_ne, hv_sum, hv_mean, hv_obj⟩ := hv_exists
        have hneg_nonempty : (Finset.univ.filter (fun k : s => v k < 0)).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hv_nn : ∀ k : s, 0 ≤ v k := by
            intro k
            by_contra hlt
            push Not at hlt
            have hkmem : k ∈ Finset.univ.filter (fun k : s => v k < 0) := by simp [hlt]
            rw [hempty] at hkmem
            simp at hkmem
          have hv_all0 : ∀ k : s, v k = 0 := by
            intro k
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hv_nn j)).mp hv_sum k (Finset.mem_univ k)
          exact hv_ne (funext hv_all0)
        obtain ⟨kstar, hkstar_mem, hkstar_min⟩ :=
          Finset.exists_min_image (Finset.univ.filter (fun k : s => v k < 0))
            (fun k : s => p k.1 / (-v k)) hneg_nonempty
        have hvkstar_neg : v kstar < 0 := (Finset.mem_filter.mp hkstar_mem).2
        have hneg_vkstar_pos : 0 < -v kstar := by linarith
        let θ : ℝ := p kstar.1 / (-v kstar)
        have hθ_pos : 0 < θ := div_pos (hp_pos kstar.1 kstar.2) hneg_vkstar_pos
        let p' : α → ℝ := fun k => if hk : k ∈ s then p k + θ * v ⟨k, hk⟩ else 0
        have hp'_kstar : p' kstar.1 = 0 := by
          simp only [p', kstar.2, ↓reduceDIte, θ]
          have hne : -v kstar ≠ 0 := ne_of_gt hneg_vkstar_pos
          have hcancel : (p kstar.1 / (-v kstar)) * (-v kstar) = p kstar.1 := div_mul_cancel₀ _ hne
          linarith
        have hp'_nn : ∀ k ∈ s, 0 ≤ p' k := by
          intro k hk
          simp only [p', hk, ↓reduceDIte]
          by_cases hvk : v ⟨k, hk⟩ < 0
          · have hmem : (⟨k, hk⟩ : s) ∈ Finset.univ.filter (fun j : s => v j < 0) := by simp [hvk]
            have hle_ratio : θ ≤ p k / (-v ⟨k, hk⟩) := hkstar_min ⟨k, hk⟩ hmem
            have hpos_neg : 0 < -v ⟨k, hk⟩ := by linarith
            have hmul : θ * (-v ⟨k, hk⟩) ≤ p k := (le_div_iff₀ hpos_neg).mp hle_ratio
            linarith
          · push Not at hvk
            have h1 : 0 ≤ θ * v ⟨k, hk⟩ := mul_nonneg (le_of_lt hθ_pos) hvk
            linarith [hp_nn k hk]
        have hp'_sum_s : ∑ k ∈ s, p' k = 1 := by
          have hrew : ∑ k ∈ s, p' k = ∑ k : s, (p k.1 + θ * v k) := by
            rw [← Finset.sum_attach s p']
            refine Finset.sum_congr rfl (fun k _ => ?_)
            simp [p', k.2]
          rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, mul_zero, add_zero]
          have hcoe : (∑ k : s, p k.1) = ∑ k ∈ s, p k := Finset.sum_coe_sort s p
          rw [hcoe, hsum]
        have hp'_mean_s : ∀ c : Fin d, ∑ k ∈ s, p' k * y k c = 0 := by
          intro c
          have hrew : ∑ k ∈ s, p' k * y k c = ∑ k : s, (p k.1 * y k.1 c + θ * (v k * y k.1 c)) := by
            rw [← Finset.sum_attach s (fun k => p' k * y k c)]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            simp only [p', k.2, ↓reduceDIte]; ring
          rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hv_mean c, mul_zero, add_zero]
          have hcoe : (∑ k : s, p k.1 * y k.1 c) = ∑ k ∈ s, p k * y k c :=
            Finset.sum_coe_sort s (fun k => p k * y k c)
          rw [hcoe, hmean c]
        have hp'_obj_s : ∑ k ∈ s, p' k * f k ≤ V := by
          have hrew :
              ∑ k ∈ s, p' k * f k =
                ∑ k : s, (p k.1 * f k.1 + θ * (v k * f k.1)) := by
            rw [← Finset.sum_attach s (fun k => p' k * f k)]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            simp only [p', k.2, ↓reduceDIte]; ring
          rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hcoe : (∑ k : s, p k.1 * f k.1) = ∑ k ∈ s, p k * f k :=
            Finset.sum_coe_sort s (fun k => p k * f k)
          have h2 : θ * ∑ k : s, v k * f k.1 ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hθ_pos) hv_obj
          linarith
        have hcard' : (s.erase kstar.1).card = m := by
          rw [Finset.card_erase_of_mem kstar.2, hcard]; omega
        obtain ⟨s', p'', hs'sub, hs'card, hs'nn, hs'sum, hs'mean, hs'obj⟩ :=
          ih (s.erase kstar.1) p' hcard'
            (fun k hk => hp'_nn k (Finset.mem_of_mem_erase hk))
            (by
              have := Finset.add_sum_erase s p' kstar.2
              rw [hp'_kstar, zero_add] at this
              linarith)
            (fun c => by
              have := Finset.add_sum_erase s (fun k => p' k * y k c) kstar.2
              rw [hp'_kstar, zero_mul, zero_add] at this
              linarith [hp'_mean_s c])
            (by
              have := Finset.add_sum_erase s (fun k => p' k * f k) kstar.2
              rw [hp'_kstar, zero_mul, zero_add] at this
              linarith)
        exact ⟨s', p'', Finset.Subset.trans hs'sub (Finset.erase_subset kstar.1 s),
          hs'card, hs'nn, hs'sum, hs'mean, hs'obj⟩

end MathStudio.Lib.SupportReduction
