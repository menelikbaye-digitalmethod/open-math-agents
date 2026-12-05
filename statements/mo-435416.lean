import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Bounds for the logarithm of a truncated binomial coefficient

Question by Tom Solberg, MathOverflow 435416, November 2022.
https://mathoverflow.net/questions/435416/log-of-a-truncated-binomial

The question asks for natural bounds or approximations to a ratio of two
expectations for X with binomial parameters n and p. Each expectation below
uses the binomial probability mass function. Natural subtraction is the
positive part of x-k. The denominator is positive for k<n and p>0.
The proposed bounds refine the two endpoint values using the probability
masses at k+1 and n. The last two assertions identify the sharp uniform
endpoints. The coefficient-ratio principle underlying monotonicity is
classical (Biernacki and Krzyż, 1955).
-/
namespace OMA.S_mo_435416
open Finset
open scoped BigOperators Topology

/-- Binary binomial probability mass function on x=0,...,n. -/
noncomputable def mass (n : ℕ) (p : ℝ) (x : ℕ) : ℝ :=
  (n.choose x : ℝ)*p^x*(1-p)^(n-x)

noncomputable def sourceNumerator (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ x ∈ range (n+1), mass n p x * Real.log (x.choose (x-k) : ℝ)
noncomputable def sourceDenominator (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ x ∈ range (n+1), mass n p x * (x-k : ℕ)
noncomputable def sourceRatio (n k : ℕ) (p : ℝ) : ℝ :=
  sourceNumerator n k p / sourceDenominator n k p

noncomputable def lowerBound (n k : ℕ) : ℝ := Real.log (n.choose k : ℝ) / ((n-k : ℕ) : ℝ)
noncomputable def upperBound (k : ℕ) : ℝ := Real.log ((k : ℝ)+1)

theorem main : ∀ n k : ℕ, k < n →
    (∀ p : ℝ, 0 < p → p ≤ 1 →
      0 < sourceDenominator n k p ∧
      lowerBound n k + (upperBound k - lowerBound n k) * mass n p (k+1) /
        sourceDenominator n k p ≤ sourceRatio n k p ∧
      sourceRatio n k p ≤ upperBound k - (upperBound k - lowerBound n k) *
        ((n-k : ℕ) : ℝ) * p^n / sourceDenominator n k p) ∧
    (∀ p q : ℝ, 0 < k → k+1 < n → 0 < p → p < q → q ≤ 1 →
      sourceRatio n k q < sourceRatio n k p) ∧
    Filter.Tendsto (sourceRatio n k) (𝓝[>] (0:ℝ)) (𝓝 (upperBound k)) ∧
    Filter.Tendsto (sourceRatio n k) (𝓝[<] (1:ℝ)) (𝓝 (lowerBound n k)) := by
  sorry

end OMA.S_mo_435416
