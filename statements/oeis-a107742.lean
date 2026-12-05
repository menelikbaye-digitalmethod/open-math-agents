import Mathlib

/-!
# A107742: logarithmic asymptotic of a divisor-indexed partition product

Source: https://oeis.org/A107742
Credit: @stoyanov-x

The generating function is
`Product_{j >= 1} Product_{i >= 1} (1 + x^(i * j))`, equivalently
`Product_{k >= 1} (1 + x^k)^d(k)`, where `d(k)` is the number of divisors of
`k`. The coefficient of `x^n` depends only on the factors with `k <= n`.
-/

namespace OMA.S_oeis_a107742

/-- The coefficient of `x^n` in the defining product. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).prod fun k =>
    ((1 : Polynomial ℕ) + Polynomial.X ^ (k + 1)) ^
      (Nat.divisors (k + 1)).card).coeff n

theorem main :
    Filter.Tendsto
      (fun n : ℕ =>
        Real.log (a n : ℝ) /
          Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6))
      Filter.atTop (nhds Real.pi) := by
  sorry

end OMA.S_oeis_a107742
