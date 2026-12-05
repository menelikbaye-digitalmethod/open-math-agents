import OMAReductions.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2

-- Credit: @Oceanswave

/-!
# Density Hypothesis (Above `25/32`): Boundary Vanishing and Full Discrete Reduction

`DensityHypothesis.density_hypothesis_zeta_zeros.R2.H2` asks, for every real abscissa
`σ ∈ (25/32, 1]` and every real `ε > 0`, for a constant `C > 0` such that
`N(σ, T) ≤ C * T ^ (2 * (1 - σ) + ε)` for all real `T ≥ 2`.

This reduction eliminates the boundary line `σ = 1` unconditionally and discretizes all three
continuous real parameters `(σ, ε, T)`:
1. At `σ = 1`, `riemannZeta_ne_zero_of_one_le_re` implies `N(1, T) = 0` for every `T : ℝ`.
2. For `25/32 < σ < 1` and `ε > 0`, choosing a rational `q ∈ (max (25/32) (σ - ε/4), σ)` and
   `m : ℕ` with `1 / (m + 1) < ε / 2`, monotonicity of `N(·, ·)` in both arguments plus dyadic
   bracketing `2^(k - 1) ≤ T ≤ 2^k` reduces the continuous bound for all `T ≥ 2` to dyadic
   heights `T = 2^k` (`1 ≤ k`) at rational abscissae `q` and reciprocal slack `1 / (m + 1)`.

* `H1`: Bridge proving `N(1, T) = 0` and the monotonicity + dyadic-height transfer from
  `(q, m, 2^k)` to `(σ, ε, T)`.
* `H2`: Purely discrete density bound at rational `q ∈ (25/32, 1)`, `ε = 1 / (m + 1)`, and
  dyadic heights `T = 2^k` (`1 ≤ k`).
-/

namespace OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H2_R1

/-- Bridge: vanishing on `Re(s) = 1` via `riemannZeta_ne_zero_of_one_le_re`, plus monotonicity and
dyadic-height transfer from `(q, m, 2^k)` to `(σ, ε, T)`. -/
def H1 : Prop :=
  (∀ T : ℝ,
    Complex.zeroCountOn riemannZeta
      {s : ℂ | 1 ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T} = 0) ∧
  (∀ (q : ℚ) (m : ℕ) (σ ε C : ℝ),
    (25 / 32 : ℚ) < q → q < 1 → (q : ℝ) ≤ σ →
    2 * (1 - (q : ℝ)) + 1 / ((m : ℝ) + 1) ≤ 2 * (1 - σ) + ε → 0 < C →
    (∀ k : ℕ, 1 ≤ k →
      (Complex.zeroCountOn riemannZeta
        {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ (2 : ℝ) ^ k} : ℝ) ≤
        C * ((2 : ℝ) ^ k) ^ (2 * (1 - (q : ℝ)) + 1 / ((m : ℝ) + 1))) →
    ∃ C' : ℝ, 0 < C' ∧ ∀ T : ℝ, 2 ≤ T →
      (Complex.zeroCountOn riemannZeta
        {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T} : ℝ) ≤
        C' * T ^ (2 * (1 - σ) + ε))

/-- Discretized density bound above `25/32`: rational abscissae `q ∈ (25/32, 1)`, reciprocal
exponent slack `1 / (m + 1)`, and dyadic heights `T = 2^k` (`1 ≤ k`). -/
def H2 : Prop :=
  ∀ q : ℚ, (25 / 32 : ℚ) < q → q < 1 → ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    (Complex.zeroCountOn riemannZeta
      {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ (2 : ℝ) ^ k} : ℝ) ≤
      C * ((2 : ℝ) ^ k) ^ (2 * (1 - (q : ℝ)) + 1 / ((m : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2.H2 := by
  intro h1 h2 σ hσ25 hσ1 ε hε
  obtain ⟨hzero1, htrans⟩ := h1
  rcases eq_or_lt_of_le hσ1 with rfl | hσlt
  · refine ⟨1, one_pos, fun T hT => ?_⟩
    rw [hzero1 T]
    simp only [Nat.cast_zero, one_mul]
    exact Real.rpow_nonneg (by linarith) _
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 2 by linarith)
    have hlt : max (25 / 32 : ℝ) (σ - ε / 4) < σ := max_lt hσ25 (by linarith)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlt
    have hq25 : (25 / 32 : ℚ) < q := by
      have hR : ((25 / 32 : ℚ) : ℝ) < (q : ℝ) := by
        push_cast
        exact lt_of_le_of_lt (le_max_left _ _) hq_lo
      exact Rat.cast_lt.mp hR
    have hq1 : q < 1 := by
      have hR : (q : ℝ) < ((1 : ℚ) : ℝ) := by
        push_cast
        exact hq_hi.trans hσlt
      exact Rat.cast_lt.mp hR
    have hexp : 2 * (1 - (q : ℝ)) + 1 / ((m : ℝ) + 1) ≤ 2 * (1 - σ) + ε := by
      have hq_eps : σ - ε / 4 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
      linarith
    obtain ⟨C, hC, hdyad⟩ := h2 q hq25 hq1 m
    exact htrans q m σ ε C hq25 hq1 hq_hi.le hexp hC hdyad

end OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H2_R1
