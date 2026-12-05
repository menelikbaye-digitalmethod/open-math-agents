import Mathlib

open PowerSeries

namespace OMA.S_mo_474865

private def signedStirling (j i : ℕ) : ℤ :=
  (-1 : ℤ) ^ (j - i) * (Nat.stirlingFirst j i : ℤ)

/-- The stated recurrence, including the initial value b(0) = 1. -/
private def satisfiesRecurrence (q : ℕ) (b : ℕ → ℤ) : Prop :=
  b 0 = 1 ∧ ∀ m n k : ℕ,
    b (2 ^ m * (2 ^ n * (2 * k + 1) - 1)) =
      ∑ i ∈ Finset.Icc 1 (m + 1), b (2 ^ i * k) * (-(q : ℤ)) ^ (m + 1 - i) *
        ∑ j ∈ Finset.Icc i (m + 1),
          (j : ℤ) ^ n * signedStirling j i * (Nat.stirlingSecond (m + 1) j : ℤ)

/-- Series with constant term 1 and coefficient s_q(k-1)/k! at degree k ≥ 1. -/
private def partialSumEGF (b : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun
    | 0 => 1
    | n + 1 => (↑((∑ k ∈ Finset.range (2 ^ n), b k) : ℤ) : ℚ) /
        ((n + 1).factorial : ℚ)

private def exponent (q : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun
    | 0 => 0
    | n + 1 => (∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) * ((q : ℚ) - 1) ^ (n - k)) /
        ((n + 1).factorial : ℚ)

/-- MathOverflow 474865. The q = 2 partial sums give A014307 shifted by
one term, and the update gives the stated exponential series for general q. -/
theorem main :
    (∀ b, satisfiesRecurrence 2 b →
      partialSumEGF b ^ 2 * (2 - exp ℚ) = exp ℚ) ∧
    ∀ q : ℕ, 0 < q →
      (∃ b, satisfiesRecurrence q b) ∧
      ∀ b, satisfiesRecurrence q b →
        partialSumEGF b = (exp ℚ).subst (exponent q) := by
  sorry

end OMA.S_mo_474865
