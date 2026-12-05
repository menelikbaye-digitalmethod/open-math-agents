import OMAStatements.S_mo_231742
import Mathlib
open Filter MeasureTheory
open scoped Topology ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231742.main) := by
  intro h
  let b : ℝ → ℝ := fun x => (1 + x^2)⁻¹
  have hb : ContDiff ℝ ∞ b := by
    dsimp [b]
    apply ContDiff.inv
    · fun_prop
    · intro x; positivity
  have hp (x : ℝ) : 0 < b x := by dsimp [b]; positivity
  have hle (x : ℝ) : b x ≤ 1 := by
    dsimp [b]
    apply inv_le_one_of_one_le₀
    nlinarith [sq_nonneg x]
  have hlt (x : ℝ) (hx : x ≠ 0) : b x < 1 := by
    dsimp [b]
    apply inv_lt_one_of_one_lt₀
    nlinarith [sq_pos_of_ne_zero hx]
  let F : ℕ → ℝ → ℝ := fun k x => b x ^ k
  have hF (k : ℕ) : ContDiff ℝ ∞ (F k) := hb.pow k
  have hd : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun k => ∫ x, F k x * φ x) atTop (𝓝 0) := by
    intro φ hs hc
    have ht : Tendsto (fun k => ∫ x, F k x * φ x) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
      apply tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖)
      · intro k; exact ((hF k).continuous.mul hs.continuous).aestronglyMeasurable
      · exact (hs.continuous.integrable_of_hasCompactSupport hc).norm
      · intro k
        filter_upwards with x
        rw [norm_mul]
        apply mul_le_of_le_one_left (norm_nonneg _)
        simp only [F, norm_pow, Real.norm_eq_abs, abs_of_pos (hp x)]
        exact pow_le_one₀ (hp x).le (hle x)
      · have hn : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
        filter_upwards [hn] with x hx
        simpa [F] using (tendsto_pow_atTop_nhds_zero_of_lt_one (hp x).le (hlt x hx)).mul (tendsto_const_nhds (x := φ x))
    simpa using ht
  have hz := h F hF hd
  have he : Tendsto (fun k : ℕ => F k 1 - F k 0) atTop (𝓝 (0 - 1)) := by
    simpa [F, b] using (tendsto_pow_atTop_nhds_zero_of_lt_one (hp 1).le (hlt 1 one_ne_zero)).sub (tendsto_const_nhds (x := (1:ℝ)))
  have := tendsto_nhds_unique hz he
  norm_num at this
