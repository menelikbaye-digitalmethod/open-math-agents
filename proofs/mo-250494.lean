import OMAStatements.S_mo_250494
import Mathlib
open MeasureTheory Set
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_250494.main := by
  have ci : ∀ (a b c : ℝ), IntegrableOn (fun _ : ℝ => c) (Ioo a b) := fun a b c =>
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ii : IntegrableOn (id : ℝ → ℝ) (Ioo (-1) 1) :=
    continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine ⟨id, ⟨ii, fun _ => 1, ci _ _ _, ?_⟩, ?_, 1/4, by norm_num, ?_⟩
  · intro φ hs ht
    have he (x : ℝ) (hx : x ∉ Ioo (-1 : ℝ) 1) : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (ht h))
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hv := hs.differentiable (by simp)
    have hd : Continuous (deriv φ) := hs.continuous_deriv (by simp)
    have eqn := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (-1 : ℝ)) (b := 1)
      (fun x _ => hasDerivAt_id x) (fun x _ => (hv x).hasDerivAt)
      (continuous_const.intervalIntegrable _ _) (hd.intervalIntegrable _ _)
    simpa [he (-1) (by simp), he 1 (by simp)] using eqn
  · have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_of_ae hn] with x hx
    simpa using hx
  · intro h hc hm hi
    have hn (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : h x ≠ 0 := by simpa using hm hx
    have hc0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    have hsign : (∀ x ∈ Ioo (-1 : ℝ) 1, 0 < h x) ∨ (∀ x ∈ Ioo (-1 : ℝ) 1, h x < 0) := by
      rcases (hn 0 hc0).lt_or_gt with h0 | h0
      · right
        intro x hx
        by_contra! hbad
        obtain ⟨y, hy, hy0⟩ := isPreconnected_Ioo.intermediate_value hc0 hx hc ⟨le_of_lt h0, hbad⟩
        exact hn y hy hy0
      · left
        intro x hx
        by_contra! hbad
        obtain ⟨y, hy, hy0⟩ := isPreconnected_Ioo.intermediate_value hx hc0 hc ⟨hbad, le_of_lt h0⟩
        exact hn y hy hy0
    have hint : IntegrableOn (fun x => ‖id x - h x‖) (Ioo (-1 : ℝ) 1) := (ii.sub hi).norm
    rcases hsign with hp | hp
    · have sub : Ioo (-1 : ℝ) (-(1/2)) ⊆ Ioo (-1 : ℝ) 1 := by
        intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩
      calc
        1/4 = ∫ x in Ioo (-1 : ℝ) (-(1/2)), (1/2 : ℝ) := by norm_num [setIntegral_const, measureReal_def, Real.volume_Ioo]
        _ ≤ ∫ x in Ioo (-1 : ℝ) (-(1/2)), ‖id x - h x‖ := by
          apply setIntegral_mono_on (ci _ _ _) (hint.mono_set sub) measurableSet_Ioo
          intro x hx
          rw [Real.norm_eq_abs]
          have hh := hp x (sub hx)
          exact le_trans (by dsimp; linarith [hx.2]) (neg_le_abs _)
        _ ≤ _ := setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ => norm_nonneg _) (ae_of_all _ sub)
    · have sub : Ioo (1/2 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := by
        intro x hx; exact ⟨by linarith [hx.1], hx.2⟩
      calc
        1/4 = ∫ x in Ioo (1/2 : ℝ) 1, (1/2 : ℝ) := by norm_num [setIntegral_const, measureReal_def, Real.volume_Ioo]
        _ ≤ ∫ x in Ioo (1/2 : ℝ) 1, ‖id x - h x‖ := by
          apply setIntegral_mono_on (ci _ _ _) (hint.mono_set sub) measurableSet_Ioo
          intro x hx
          rw [Real.norm_eq_abs]
          have hh := hp x (sub hx)
          exact le_trans (by dsimp; linarith [hx.1]) (le_abs_self _)
        _ ≤ _ := setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ => norm_nonneg _) (ae_of_all _ sub)
