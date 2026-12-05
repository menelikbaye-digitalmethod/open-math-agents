import Mathlib

/-!
# OEIS A277439: a modified recurrence for the exponential of the von Mangoldt function

Source: https://oeis.org/A277439
Credit: Sudharsan Rajendiran

A277439(n) is the numerator of `T(n, 1)`, where the array `T(n, k)` (`n, k ≥ 1`) is defined by
`T(1, 1) = 1`, `T(n, 1) = n / (Product_{i=1..n-1} T(n+1, 1+i)) / (Product_{i=1..n-1} T(n-1, 1+i))`,
and for `k > 1`, `T(n, k) = T(n/k, 1)` if `k` divides `n` and `T(n, k) = 1` otherwise
(A277440 gives the denominators). Mats Granvik conjectured that for `n > 2` the ratio
`T(n, 1)` equals `n` if and only if `n` is the average of a twin prime pair, i.e. `n - 1` and
`n + 1` are both prime.

Conventions: `c n = T(n, 1)` as a rational number. Every `T(m, 1+i)` with `i ≥ 1` that occurs in
the recurrence for `n ≥ 2` has `m/(1+i) < n`, so `c` is well defined by strong recursion; the
guard `m < n` in the definition is always true where it is used (it only makes the recursion
visibly well founded). For `n = 1` both products are empty, giving `c 1 = 1`. The definition
reproduces the listed numerators, and the equivalence was checked for `3 ≤ n < 200`.
-/

namespace OMA.S_oeis_a277439

/-- `c n = T(n, 1)`. -/
def c (n : ℕ) : ℚ :=
  (n : ℚ) /
    (∏ i ∈ Finset.Icc 1 (n - 1),
      if h : (n + 1) / (i + 1) < n then (if (i + 1) ∣ (n + 1) then c ((n + 1) / (i + 1)) else 1)
      else 1) /
    (∏ i ∈ Finset.Icc 1 (n - 1),
      if h : (n - 1) / (i + 1) < n then (if (i + 1) ∣ (n - 1) then c ((n - 1) / (i + 1)) else 1)
      else 1)

/-- A277439(n), the numerator of `T(n, 1)`. -/
def a (n : ℕ) : ℤ := (c n).num

/-- For `n > 2`, `T(n, 1) = n` if and only if `n - 1` and `n + 1` are twin primes. -/
theorem main : ∀ n : ℕ, 2 < n → (c n = n ↔ (n - 1).Prime ∧ (n + 1).Prime) := by
  sorry

end OMA.S_oeis_a277439
