import OMAReductions.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1
import Mathlib

/-!
Pointwise Density Hypothesis for `1 / 2 < σ ≤ 25 / 32` (`OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1.H1`):
elimination of `2 * σ - 1 < ε`, rational-`(q, δ)` density reduction, and Ingham `3 / 4` split.

-- Credit: @mwhuss, @mucoucah, @senamakel

Proves `OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1.H1` unconditionally for the
entire open wedge `2 * σ - 1 < ε` via Riemann–von Mangoldt `N(T) = O(T log T)`, reduces uncountable real pairs
`(σ, ε)` with `0 < ε ≤ 2 * σ - 1` to countable rational pairs `(q, δ : ℚ)` via monotonicity of `N(σ, T)` in `σ`
and density of `ℚ` in `ℝ`, and splits at Ingham's classical `3 / 4` zero-density threshold into
`1 / 2 < q ≤ 3 / 4` (`H1`, critical-strip Ingham regime) and `3 / 4 < q ≤ 25 / 32` (`H2`, Guth–Maynard / Jutila
large-values regime).
-/

namespace OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1

private lemma large_eps_density_bound {σ ε : ℝ} (hσ : 1 / 2 < σ) (hwedge : 2 * σ - 1 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ((∑ᶠ s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
        analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε) := by
  let η : ℝ := 2 * (1 - σ) + ε - 1
  have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨C₀, hC₀, hN⟩ :=
    OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1.zeroCountOn_riemannZeta_le_of_subset_strip
  refine ⟨C₀ / η, div_pos hC₀ hη, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hb :
      ((∑ᶠ s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
          analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤ C₀ * T * Real.log T :=
    hN T hT {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T} fun s hs =>
      ⟨by linarith [hs.1], hs.2.1, by rw [abs_of_pos hs.2.2.1]; exact hs.2.2.2⟩
  have hlog : Real.log T ≤ T ^ η / η := Real.log_le_rpow_div hT0.le hη
  have hexp : T * T ^ η = T ^ (2 * (1 - σ) + ε) := by
    have hsum : 1 + η = 2 * (1 - σ) + ε := by dsimp only [η]; ring
    rw [← hsum, Real.rpow_one_add' hT0.le (by linarith)]
  calc ((∑ᶠ s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
          analyticOrderNatAt riemannZeta s : ℕ) : ℝ)
      ≤ C₀ * T * Real.log T := hb
    _ ≤ C₀ * T * (T ^ η / η) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg hC₀.le hT0.le)
    _ = C₀ / η * (T * T ^ η) := by ring
    _ = C₀ / η * T ^ (2 * (1 - σ) + ε) := by rw [hexp]

/-- Pointwise Density Hypothesis at rational parameters `1 / 2 < q ≤ 3 / 4` and `0 < δ ≤ 2 * q - 1` (Ingham critical-strip regime). -/
def H1 : Prop :=
  ∀ q δ : ℚ, (1 / 2 : ℚ) < q → q ≤ 3 / 4 → 0 < δ → δ ≤ 2 * q - 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ((∑ᶠ s ∈ {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
        analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤ C * T ^ (2 * (1 - (q : ℝ)) + (δ : ℝ))

/-- Pointwise Density Hypothesis at rational parameters `3 / 4 < q ≤ 25 / 32` and `0 < δ ≤ 2 * q - 1` (Guth–Maynard / Jutila regime). -/
def H2 : Prop :=
  ∀ q δ : ℚ, (3 / 4 : ℚ) < q → q ≤ 25 / 32 → 0 < δ → δ ≤ 2 * q - 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ((∑ᶠ s ∈ {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
        analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤ C * T ^ (2 * (1 - (q : ℝ)) + (δ : ℝ))

theorem main : H1 → H2 → OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1.H1 := by
  intro h1 h2 σ hσ_lo hσ_hi ε hε_pos
  rcases lt_or_ge (2 * σ - 1) ε with hwedge | hwedge_le
  · exact large_eps_density_bound hσ_lo hwedge
  · have hlt_σ : max (1 / 2 : ℝ) (σ - ε / 4) < σ := max_lt hσ_lo (by linarith)
    obtain ⟨q, hq_gt, hq_lt_σ⟩ := exists_rat_btwn hlt_σ
    have hq_half_real : (1 / 2 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_gt
    have hq_near : σ - ε / 4 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_gt
    have hq_le_σ : (q : ℝ) ≤ σ := hq_lt_σ.le
    have hq_25_real : (q : ℝ) ≤ 25 / 32 := hq_lt_σ.le.trans hσ_hi
    have hq_half : (1 / 2 : ℚ) < q := by
      rw [← Rat.cast_lt (K := ℝ)]
      push_cast
      exact hq_half_real
    have hq_25 : q ≤ 25 / 32 := by
      rw [← Rat.cast_le (K := ℝ)]
      push_cast
      exact hq_25_real
    have hmin_pos : 0 < min (ε / 2) (2 * (q : ℝ) - 1) :=
      lt_min (by linarith) (by linarith)
    obtain ⟨δ, hδ_pos_real, hδ_lt_min⟩ := exists_rat_btwn hmin_pos
    have hδ_pos : 0 < δ := by
      rw [← Rat.cast_lt (K := ℝ)]
      push_cast
      exact hδ_pos_real
    have hδ_eps : (δ : ℝ) < ε / 2 := lt_of_lt_of_le hδ_lt_min (min_le_left _ _)
    have hδ_wedge_real : (δ : ℝ) ≤ 2 * (q : ℝ) - 1 :=
      (lt_of_lt_of_le hδ_lt_min (min_le_right _ _)).le
    have hδ_wedge : δ ≤ 2 * q - 1 := by
      rw [← Rat.cast_le (K := ℝ)]
      push_cast
      exact hδ_wedge_real
    have hexC : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
        ((∑ᶠ s ∈ {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
          analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤ C * T ^ (2 * (1 - (q : ℝ)) + (δ : ℝ)) := by
      rcases le_or_gt q (3 / 4) with hq34 | hq34
      · exact h1 q δ hq_half hq34 hδ_pos hδ_wedge
      · exact h2 q δ hq34 hq_25 hδ_pos hδ_wedge
    obtain ⟨C, hC_pos, hC_bound⟩ := hexC
    refine ⟨C, hC_pos, fun T hT => ?_⟩
    have hT1 : (1 : ℝ) ≤ T := by linarith
    have hmono :
        ((∑ᶠ s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
            analyticOrderNatAt riemannZeta s : ℕ) : ℝ) ≤
          ((∑ᶠ s ∈ {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
            analyticOrderNatAt riemannZeta s : ℕ) : ℝ) := by
      exact_mod_cast
        OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1.dh_count_mono hq_le_σ
    have hexp : T ^ (2 * (1 - (q : ℝ)) + (δ : ℝ)) ≤ T ^ (2 * (1 - σ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    exact hmono.trans ((hC_bound T hT).trans (mul_le_mul_of_nonneg_left hexp hC_pos.le))

end OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1
