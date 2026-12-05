import Mathlib

/-!
# Pooled and selector-specific predictions for three coins

Source: https://mathoverflow.net/questions/258499/best-estimator-for-a-3-coin-problem
Credit: @romechenko

The tosses are independent. We compare absolute losses for predicting a
fresh toss, with its selector available to the selector-specific predictor.
Conditioning on the training selector count leaves `k` observations from
the first coin and `n-k` from the second. Both means are defined when
`0 < k < n`.
-/

namespace OMA.S_mo_258499

open scoped BigOperators

def binomialMass (n j : ℕ) (p : ℝ) : ℝ :=
  (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

noncomputable def trainingExpectation (n k : ℕ) (p q : ℝ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (n - k + 1),
    binomialMass k j p * binomialMass (n - k) l q * f j l

def coinLoss (p prediction : ℝ) : ℝ :=
  p * |prediction - 1| + (1 - p) * |prediction|

noncomputable def pooledRisk (n k : ℕ) (p q z : ℝ) : ℝ :=
  trainingExpectation n k p q fun j l =>
    coinLoss (z * p + (1 - z) * q) (((j + l : ℕ) : ℝ) / n)

noncomputable def selectorRisk (n k : ℕ) (p q z : ℝ) : ℝ :=
  trainingExpectation n k p q fun j l =>
    z * coinLoss p ((j : ℝ) / k) +
      (1 - z) * coinLoss q ((l : ℝ) / (n - k : ℕ))

theorem main :
    (∀ (n k : ℕ), 0 < k → k < n → ∀ (p q z : ℝ),
      p ∈ Set.Icc 0 1 → q ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
      pooledRisk n k p q z - selectorRisk n k p q z =
        2 * z * (1 - z) * (p - q)^2 +
          ((k : ℝ) / n - z) * (p - q) * (1 - 2 * (z * p + (1 - z) * q))) ∧
    ∀ (n k : ℕ), 0 < k → k < n →
      ((∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
        pooledRisk n k p q (1 / 2) < selectorRisk n k p q (1 / 2)) ↔ 2 * k ≠ n) ∧
      ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
        selectorRisk n k p q (1 / 2) < pooledRisk n k p q (1 / 2) := by
  sorry

end OMA.S_mo_258499
