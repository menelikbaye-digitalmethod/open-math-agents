import Mathlib

/-!
# Existence of an α-regular measure on binary digits without limiting frequency

Source: https://mathoverflow.net/questions/453132

Let
$$X = \left\{ \sum_{n=1}^{\infty} a_n 2^{-n} : a_n \in \{0, 1\},\;
\liminf_{n \to \infty} \frac{1}{n} \sum_{i=1}^{n} a_i <
\limsup_{n \to \infty} \frac{1}{n} \sum_{i=1}^{n} a_i \right\}.$$

Two assertions hold:
1. There exists `α ∈ (0, 1)` and a Borel probability measure `μ` on `ℝ` supported in `[0, 1]` that
   is Ahlfors `α`-regular (`∃ c C > 0`, `c r^α ≤ μ (Metric.ball x r) ≤ C r^α` for every
   `x ∈ μ.support` and `r ∈ (0, 1]`) and assigns positive measure `0 < μ X`.
2. The Hausdorff dimension of `X` is `dimH X = 1`.
-/

namespace OMA.S_mo_453132

open MeasureTheory Set Filter

/-- Binary series evaluation `∑' n, a n * 2^(-(n+1))` for `a : ℕ → Bool`. -/
noncomputable def binaryValue (a : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if a n then (2 : ℝ)⁻¹ ^ (n + 1) else 0

/-- Empirical frequency `(1 / n) ∑_{i < n} a i` of `1`-digits in the first `n` binary places. -/
noncomputable def digitFreq (a : ℕ → Bool) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, if a i then (1 : ℝ) else 0) / (n : ℝ)

/-- The set `X ⊆ [0, 1]` of real numbers having a binary expansion without a limiting digit
frequency. -/
def nonConvergentDigitSet : Set ℝ :=
  {x : ℝ | ∃ a : ℕ → Bool, x = binaryValue a ∧
    Filter.liminf (digitFreq a) Filter.atTop < Filter.limsup (digitFreq a) Filter.atTop}

/-- A Borel measure `μ` on `ℝ` is Ahlfors `α`-regular (for radii `r ∈ (0, 1]`) if there exist
constants `c, C > 0` such that `c * r ^ α ≤ μ (Metric.ball x r) ≤ C * r ^ α` for all
`x ∈ μ.support` and `r ∈ (0, 1]`. -/
def IsAhlforsRegular (α : ℝ) (μ : Measure ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ x ∈ μ.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (c * r ^ α) ≤ μ (Metric.ball x r) ∧
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ α)

/-- Both parts of MathOverflow 453132:
1. There exist `α ∈ (0, 1)` and an Ahlfors `α`-regular Borel probability measure `μ` supported in
   `[0, 1]` with `0 < μ nonConvergentDigitSet`.
2. The Hausdorff dimension of `nonConvergentDigitSet` equals `1`. -/
theorem main :
    (∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ μ : Measure ℝ,
      IsProbabilityMeasure μ ∧ μ.support ⊆ Set.Icc (0 : ℝ) 1 ∧
      IsAhlforsRegular α μ ∧ 0 < μ nonConvergentDigitSet) ∧
    dimH nonConvergentDigitSet = 1 := by
  sorry

end OMA.S_mo_453132
