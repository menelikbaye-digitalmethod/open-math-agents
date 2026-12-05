import Mathlib

/-!
# OEIS A162972, conjectured recurrence (R. J. Mathar, Jul 26 2022)

A162972: "Number of cycles in all non-derangement permutations of {1,2,...,n}."
The sequence starts `1, 2, 9, 38, 210, 1339, 9870, 82368, ...` (offset 1).

The OEIS entry gives the exponential generating function

  `E.g.f.: (z*exp(-z) + (exp(-z)-1)*log(1-z)) / (1-z)`

and the conjecture

  `a(n) + (-3*n+8)*a(n-1) + (n-3)*(3*n-14)*a(n-2) + (-n^3+19*n^2-98*n+156)*a(n-3)`
  `+ (-4*n^3+56*n^2-258*n+395)*a(n-4) + (-6*n^3+84*n^2-395*n+624)*a(n-5)`
  `- (n-5)*(4*n^2-41*n+106)*a(n-6) - (n-5)*(n-6)^2*a(n-7) = 0`.

Here `a(n)` is `n!` times the coefficient of `z^n` in the e.g.f., written with formal power
series over `ℚ`. The recurrence is stated for `n ≥ 8`, where all indices are at least the
offset `1`.
-/

namespace OMA.S_oeis_a162972

open PowerSeries

/-- `exp(-z) = Σ_{n ≥ 0} (-1)^n z^n / n!`. -/
noncomputable def expNeg : PowerSeries ℚ := mk fun n => (-1 : ℚ) ^ n / (n.factorial : ℚ)

/-- `log(1-z) = -Σ_{n ≥ 1} z^n / n`. -/
noncomputable def logOneSub : PowerSeries ℚ := mk fun n => if n = 0 then 0 else -1 / (n : ℚ)

/-- `1/(1-z) = Σ_{n ≥ 0} z^n`. -/
noncomputable def geom : PowerSeries ℚ := mk fun _ => (1 : ℚ)

/-- The e.g.f. `(z*exp(-z) + (exp(-z)-1)*log(1-z)) / (1-z)` of A162972. -/
noncomputable def egf : PowerSeries ℚ := (X * expNeg + (expNeg - 1) * logOneSub) * geom

/-- A162972: `a(n) = n! [z^n] egf`. -/
noncomputable def a (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n egf

/-- Mathar's conjectured recurrence for A162972. -/
theorem main : ∀ n : ℕ, 8 ≤ n →
    a n + (-3 * (n : ℚ) + 8) * a (n - 1) + ((n : ℚ) - 3) * (3 * (n : ℚ) - 14) * a (n - 2)
      + (-(n : ℚ) ^ 3 + 19 * (n : ℚ) ^ 2 - 98 * (n : ℚ) + 156) * a (n - 3)
      + (-4 * (n : ℚ) ^ 3 + 56 * (n : ℚ) ^ 2 - 258 * (n : ℚ) + 395) * a (n - 4)
      + (-6 * (n : ℚ) ^ 3 + 84 * (n : ℚ) ^ 2 - 395 * (n : ℚ) + 624) * a (n - 5)
      - ((n : ℚ) - 5) * (4 * (n : ℚ) ^ 2 - 41 * (n : ℚ) + 106) * a (n - 6)
      - ((n : ℚ) - 5) * ((n : ℚ) - 6) ^ 2 * a (n - 7) = 0 := by
  sorry

end OMA.S_oeis_a162972
