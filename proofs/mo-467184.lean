import OMAStatements.S_mo_467184
import Mathlib

open MeasureTheory Set Filter BigOperators
open scoped ENNReal
open OMA.S_mo_467184

theorem OMA.solution : type_of% @OMA.S_mo_467184.main := by
  intro μ _ _ hhalf
  classical
  have hmeas (s : Finset ℝ) : Measurable (modified s) := by
    unfold modified
    exact measurable_const.piecewise s.finite_toSet.measurableSet
      (measurable_const.piecewise measurableSet_Iic measurable_const)
  have hae (s : Finset ℝ) : modified s =ᵐ[μ] modified ∅ := by
    filter_upwards [s.countable_toSet.ae_notMem μ] with t ht
    have ht' : t ∉ s := ht
    simp [modified, ht']
  have hsquare (s : Finset ℝ) (t : ℝ) : modified s t ^ 2 = 1 := by
    unfold modified
    split_ifs <;> norm_num
  have hle (s : Finset ℝ) (t : ℝ) : modified s t ≤ 1 := by
    unfold modified
    split_ifs <;> norm_num
  have hsup (n : ℕ) (hn : 0 < n) (z : Fin n → ℝ) :
      (⨆ s : Finset ℝ, W n (modified s) z) = 1 := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hw (s : Finset ℝ) : W n (modified s) z = (∑ i, modified s (z i)) / n := by
      simp [W, hsquare, hn']
    have hu (s : Finset ℝ) : W n (modified s) z ≤ 1 := by
      rw [hw, div_le_iff₀ (by exact_mod_cast hn)]
      simpa using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hle s (z i)))
    have he : W n (modified (Finset.univ.image z)) z = 1 := by
      rw [hw]
      simp [modified, hn']
    exact le_antisymm (ciSup_le hu) (he ▸ le_ciSup ⟨1, Set.forall_mem_range.mpr hu⟩ (Finset.univ.image z))
  refine ⟨?_, hsup, ?_⟩
  · intro s
    refine ⟨hmeas s, ?_, ?_, hae s⟩
    · rw [integral_congr_ae (hae s)]
      have hb : modified ∅ = Set.indicator (Set.Iic (0 : ℝ)) (fun _ => (-2 : ℝ)) + fun _ => 1 := by
        funext t
        by_cases ht : t ≤ 0 <;> simp [modified, ht, Set.indicator_of_mem, Set.indicator_of_notMem] <;> norm_num
      rw [hb]
      change (∫ t, (Iic (0 : ℝ)).indicator (fun _ => (-2 : ℝ)) t + (1 : ℝ) ∂μ) = 0
      rw [integral_add ((integrable_const (μ := μ) (-2 : ℝ)).indicator measurableSet_Iic) (integrable_const (μ := μ) (1 : ℝ)), integral_indicator measurableSet_Iic]
      norm_num [integral_const, measureReal_def, hhalf]
    · simp [hsquare]
  · intro E α δ θ n₀ hα hδ hθ
    let D := 4 * α^2 * (1 + δ)
    have hα' : 0 < α := lt_of_le_of_lt (Real.sqrt_nonneg _) hα
    have hD : 0 < D := by dsimp [D]; positivity
    let x := Real.sqrt D
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    let r := max 1 (max (x / θ) (x + α * E))
    obtain ⟨m, hm⟩ := exists_nat_gt (r^2)
    let n := max m (max 1 n₀)
    have hn : 0 < n := by dsimp [n]; omega
    have hr : 0 ≤ r := le_trans (by norm_num) (le_max_left _ _)
    have hrs : r ≤ Real.sqrt n := by
      apply (Real.le_sqrt hr (by positivity)).2
      exact hm.le.trans (by exact_mod_cast (le_max_left m (max 1 n₀)))
    have hxr : x / θ ≤ r := (le_max_left _ _).trans (le_max_right _ _)
    have hEr : x + α * E ≤ r := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨n, x, by dsimp [n]; omega, hn, hx, ?_, ?_⟩
    · simpa [mul_comm] using (div_le_iff₀ hθ).mp (hxr.trans hrs)
    · have hset : {z | Real.sqrt (n : ℝ) * (⨆ s : Finset ℝ, W n (modified s) z) ≥ x + α * E} = Set.univ := by
        ext z
        simp [hsup n hn z, hEr.trans hrs]
      rw [hset, measure_univ]
      have hxx : x^2 = D := Real.sq_sqrt hD.le
      change ENNReal.ofReal (2 * Real.exp (-x^2 / D)) < 1
      rw [hxx, neg_div, div_self hD.ne']
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.2
      rw [Real.exp_neg, ← div_eq_mul_inv]
      apply (div_lt_iff₀ (Real.exp_pos _)).2
      have hh := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      norm_num at hh ⊢
      exact hh
