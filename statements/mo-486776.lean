import Mathlib

/-!
# A sequence that sums up to A196148

Source: https://mathoverflow.net/questions/486776
Credit: @datdzrgb

The formula for a(n) is the coefficient of x^n in E(x)^2 multiplied by
(n + 1)! (2n + 1)!, via the Cauchy product.
-/

namespace OMA.S_mo_486776

def denominator (n : ℕ) : ℕ := (n + 1).factorial * (2 * n + 1).factorial

def a (n : ℕ) : ℚ :=
  (denominator n : ℚ) *
    ∑ j ∈ Finset.range (n + 1), (1 : ℚ) / (denominator j * denominator (n - j) : ℕ)

theorem main :
    ∃ b : ℕ → ℤ, b 0 = 1 ∧
      (∀ m k : ℕ, b (2 ^ m * (2 * k + 1)) = ∑ j ∈ Finset.range (m + 1), b (2 ^ j * k)) ∧
      ∀ n : ℕ, (∑ i ∈ Finset.range (2 ^ n), (b i : ℚ) ^ 2) = a n := by
  sorry

end OMA.S_mo_486776
