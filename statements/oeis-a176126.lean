import Mathlib

/-!
# A176126: Mathar's recurrence for the numerators of -A127276(n)/A001788(n)

Source: https://oeis.org/A176126
Credit: @ivillar

Status: open conjecture (R. J. Mathar, Dec 12 2010)

A176126 (offset 0): numerator of -A127276(n)/A001788(n), where A001788(n) = n*(n+1)*2^(n-2) and
A127276(n) = 2^n - A001788(n). The fractions start -1/0, -1/1, 1/3, 2/3, 4/5, 13/15, ...; data
-1, -1, 1, 2, 4, 13, 19, 13, 17, 43, 53, 32, 38, 89, 103, 59, 67, 151, 169, 94, ...

Conjecture (R. J. Mathar, Dec 12 2010): a(n) = 3*a(n-1) - 6*a(n-2) + 10*a(n-3) - 12*a(n-4)
+ 12*a(n-5) - 10*a(n-6) + 6*a(n-7) - 3*a(n-8) + a(n-9), with g.f.
(x^4-x^3+3*x^2-x+1)*(x^4-x^3-2*x^2-x+1)/((x-1)^3*(x^2+1)^3).

Formalization notes:
* A001788(n) is written n*(n+1)*2^n/4 over ℚ. This equals n*(n+1)*2^(n-2) for every n ≥ 0
  (the value is 0 at n = 0 and 1 at n = 1).
* For n ≥ 1, `a n` is the reduced numerator `Rat.num` of -A127276(n)/A001788(n), as `numer` in the
  entry's Maple program. At n = 0 the fraction is -1/0 and the entry (data and Maple program) takes
  a(0) = -1; `a 0 = -1` likewise.
* The recurrence is stated for every n ≥ 9, the first n at which all of its terms are defined; it
  uses a(0) at n = 9. The g.f. is the rational function determined by the recurrence and the initial
  terms a(0), ..., a(8); it is not restated.
-/

namespace OMA.S_oeis_a176126

/-- A001788: `n*(n+1)*2^(n-2)`, written as `n*(n+1)*2^n/4` over `ℚ`. -/
noncomputable def A001788 (n : ℕ) : ℚ := (n : ℚ) * ((n : ℚ) + 1) * 2 ^ n / 4

/-- A127276: `2^n - A001788(n)`. -/
noncomputable def A127276 (n : ℕ) : ℚ := 2 ^ n - A001788 n

/-- A176126: the numerator of `-A127276(n)/A001788(n)`, with `a(0) = -1` (the fraction `-1/0`). -/
noncomputable def a (n : ℕ) : ℤ := if n = 0 then -1 else (-A127276 n / A001788 n).num

/-- Mathar's conjectured recurrence for A176126, for every `n ≥ 9`. -/
theorem main : ∀ n : ℕ, 9 ≤ n →
    a n = 3 * a (n - 1) - 6 * a (n - 2) + 10 * a (n - 3) - 12 * a (n - 4) + 12 * a (n - 5) -
      10 * a (n - 6) + 6 * a (n - 7) - 3 * a (n - 8) + a (n - 9) := by
  sorry

end OMA.S_oeis_a176126
