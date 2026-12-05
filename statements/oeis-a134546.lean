import Mathlib

/-!
# A134546: a prime interval conjecture

Source: https://oeis.org/A134546
Credit: @stoyanov-x

The triangle is `T(n,k) = sum_{j=0}^n floor(j/k)`. The source conjectures that
when `n >= k^(3/2)`, the interval from `T(n-1,k+1)` to `T(n,k)` contains a
prime. The triangle begins at `k = 1`, which is made explicit here.
-/

namespace OMA.S_oeis_a134546

/-- The row-`n`, column-`k` entry of the triangle. -/
def T (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), j / k

theorem main :
    ∀ n k : ℕ, 1 ≤ k → (n : ℝ) ≥ (k : ℝ) ^ ((3 : ℝ) / 2) →
      ∃ p : ℕ, p.Prime ∧ T (n - 1) (k + 1) ≤ p ∧ p ≤ T n k := by
  sorry

end OMA.S_oeis_a134546
