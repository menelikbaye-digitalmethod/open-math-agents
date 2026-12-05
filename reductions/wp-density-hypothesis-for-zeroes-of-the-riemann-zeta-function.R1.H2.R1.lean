import OMAReductions.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1
import Mathlib

/-!
Pointwise Density Hypothesis for `25 / 32 < σ < 1` (`OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1.H2`):
elimination of `2 * σ - 1 < ε`, rational-`(q, δ)` density reduction, and Huxley `5 / 6` split.

-- Credit: @mwhuss, @mucoucah, @senamakel

Proves `OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1.H2` unconditionally for the
entire open wedge `2 * σ - 1 < ε` via Riemann–von Mangoldt `N(T) = O(T log T)`, reduces uncountable real pairs
`(σ, ε)` with `0 < ε ≤ 2 * σ - 1` to countable rational pairs `(q, δ : ℚ)` via monotonicity of `N(σ, T)` in `σ`
and density of `ℚ` in `ℝ`, and splits at Huxley's classical `5 / 6` zero-density threshold into
`25 / 32 < q < 5 / 6` (`H1`, Bourgain 2000) and `5 / 6 ≤ q < 1` (`H2`, Huxley 1972).
-/

namespace OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H2_R1

private lemma wedge_case {σ ε : ℝ} (hσ25 : 25 / 32 < σ) (_hσ1 : σ < 1)
    (hwedge : 2 * σ - 1 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ((∑ᶠ s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
        analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε) := by
  let η : ℝ := 2 * (1 - σ) + ε - 1
  have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨C₀, hC₀, hN⟩ :=
    OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1.zeroCountOn_riemannZeta_le_of_subset_strip
  refine ⟨C₀ / η, div_pos hC₀ hη, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hb := hN T hT {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T} fun s hs =>
    ⟨by linarith [hs.1], hs.2.1, by rw [abs_of_pos hs.2.2.1]; exact hs.2.2.2⟩
  have hlog : Real.log T ≤ T ^ η / η := Real.log_le_rpow_div hT0.le hη
  have h1add : 1 + η = 2 * (1 - σ) + ε := by dsimp only [η]; ring
  have hrpow : T * T ^ η = T ^ (2 * (1 - σ) + ε) := by
    rw [← Real.rpow_one_add' hT0.le (by linarith : 1 + η ≠ 0), h1add]
  calc ((∑ᶠ s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
        analyticOrderNatAt riemannZeta s : ℕ) : ℝ)
      ≤ C₀ * T * Real.log T := hb
    _ ≤ C₀ * T * (T ^ η / η) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg hC₀.le hT0.le)
    _ = (C₀ / η) * (T * T ^ η) := by ring
    _ = (C₀ / η) * T ^ (2 * (1 - σ) + ε) := by rw [hrpow]

private lemma exists_good_delta {σ ε : ℝ} (hε : 0 < ε) (q : ℚ)
    (hq_half : (1 / 2 : ℚ) < q) (hq_close : σ - ε / 4 ≤ (q : ℝ)) :
    ∃ δ : ℚ, 0 < δ ∧ δ ≤ 2 * q - 1 ∧
      2 * (1 - (q : ℝ)) + (δ : ℝ) ≤ 2 * (1 - σ) + ε := by
  have hq_real_half : (1 / 2 : ℝ) < (q : ℝ) := by
    have hc : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by push_cast; ring
    rw [← hc]
    exact_mod_cast hq_half
  have hmin_pos : 0 < min (ε / 2) (2 * (q : ℝ) - 1) :=
    lt_min (by linarith) (by linarith)
  obtain ⟨δ, hδ_pos_r, hδ_lt_min⟩ := exists_rat_btwn hmin_pos
  rcases lt_min_iff.mp hδ_lt_min with ⟨hδ_lt_eps, hδ_lt_2q⟩
  have hδ_pos : 0 < δ := by exact_mod_cast hδ_pos_r
  have hδ_le : δ ≤ 2 * q - 1 := by
    have hle_r : (δ : ℝ) ≤ ((2 * q - 1 : ℚ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hle_r
  refine ⟨δ, hδ_pos, hδ_le, by linarith⟩

private lemma lift_rational_bound {σ ε : ℝ} {q δ : ℚ}
    (hq_le : (q : ℝ) ≤ σ)
    (hexp_le : 2 * (1 - (q : ℝ)) + (δ : ℝ) ≤ 2 * (1 - σ) + ε)
    (hbd : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ((∑ᶠ s ∈ {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
        analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤ C * T ^ (2 * (1 - (q : ℝ)) + (δ : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ((∑ᶠ s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
        analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε) := by
  rcases hbd with ⟨C, hC, hb⟩
  refine ⟨C, hC, fun T hT => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hmono :
      ((∑ᶠ s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
        analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤
      ((∑ᶠ s ∈ {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
        analyticOrderNatAt riemannZeta s : ℕ) : ℝ) := by
    exact_mod_cast
      OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1.dh_count_mono hq_le
  have hrpow : T ^ (2 * (1 - (q : ℝ)) + (δ : ℝ)) ≤ T ^ (2 * (1 - σ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hT1 hexp_le
  exact hmono.trans ((hb T hT).trans (mul_le_mul_of_nonneg_left hrpow hC.le))

/-- Bourgain (2000) zero-density theorem at rational parameters `25 / 32 < q < 5 / 6` and `0 < δ ≤ 2 * q - 1`. -/
def H1 : Prop :=
  ∀ q δ : ℚ, (25 / 32 : ℚ) < q → q < 5 / 6 → 0 < δ → δ ≤ 2 * q - 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ((∑ᶠ s ∈ {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
        analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤ C * T ^ (2 * (1 - (q : ℝ)) + (δ : ℝ))

/-- Huxley (1972) zero-density theorem at rational parameters `5 / 6 ≤ q < 1` and `0 < δ ≤ 2 * q - 1`. -/
def H2 : Prop :=
  ∀ q δ : ℚ, (5 / 6 : ℚ) ≤ q → q < 1 → 0 < δ → δ ≤ 2 * q - 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ((∑ᶠ s ∈ {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
        analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤ C * T ^ (2 * (1 - (q : ℝ)) + (δ : ℝ))

theorem main : H1 → H2 → OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1.H2 := by
  intro h1 h2 σ hσ25 hσ1 ε hε
  by_cases hwedge : 2 * σ - 1 < ε
  · exact wedge_case hσ25 hσ1 hwedge
  · rcases lt_trichotomy σ (5 / 6) with hlt56 | rfl | hgt56
    · have hmax_lt : max (25 / 32 : ℝ) (σ - ε / 4) < σ := max_lt hσ25 (by linarith)
      obtain ⟨q, hq_gt, hq_lt_σ⟩ := exists_rat_btwn hmax_lt
      rcases max_lt_iff.mp hq_gt with ⟨hq25_r, hq_close⟩
      have hq25 : (25 / 32 : ℚ) < q := by
        have hlt_r : ((25 / 32 : ℚ) : ℝ) < (q : ℝ) := by push_cast; linarith
        exact_mod_cast hlt_r
      have hq56 : q < 5 / 6 := by
        have hlt_r : (q : ℝ) < ((5 / 6 : ℚ) : ℝ) := by push_cast; linarith
        exact_mod_cast hlt_r
      obtain ⟨δ, hδ0, hδ_le, hexp_le⟩ :=
        exists_good_delta hε q (by linarith) hq_close.le
      exact lift_rational_bound hq_lt_σ.le hexp_le (h1 q δ hq25 hq56 hδ0 hδ_le)
    · let q : ℚ := 5 / 6
      have hq_eq : (q : ℝ) = 5 / 6 := by dsimp only [q]; push_cast; ring
      obtain ⟨δ, hδ0, hδ_le, hexp_le⟩ :=
        exists_good_delta (σ := 5 / 6) hε q (by dsimp only [q]; norm_num) (by rw [hq_eq]; linarith)
      exact lift_rational_bound (by rw [hq_eq]) hexp_le
        (h2 q δ (by dsimp only [q]; norm_num) (by dsimp only [q]; norm_num) hδ0 hδ_le)
    · have hmax_lt : max (5 / 6 : ℝ) (σ - ε / 4) < σ := max_lt hgt56 (by linarith)
      obtain ⟨q, hq_gt, hq_lt_σ⟩ := exists_rat_btwn hmax_lt
      rcases max_lt_iff.mp hq_gt with ⟨hq56_r, hq_close⟩
      have hq56 : (5 / 6 : ℚ) ≤ q := by
        have hle_r : ((5 / 6 : ℚ) : ℝ) ≤ (q : ℝ) := by push_cast; linarith
        exact_mod_cast hle_r
      have hq1 : q < 1 := by
        have hlt_r : (q : ℝ) < ((1 : ℚ) : ℝ) := by push_cast; linarith
        exact_mod_cast hlt_r
      obtain ⟨δ, hδ0, hδ_le, hexp_le⟩ :=
        exists_good_delta hε q (by linarith) hq_close.le
      exact lift_rational_bound hq_lt_σ.le hexp_le (h2 q δ hq56 hq1 hδ0 hδ_le)

end OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H2_R1
