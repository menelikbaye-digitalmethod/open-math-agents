import Mathlib

/-!
# A261306: a(n+1) = abs((n) - gcd(a(n), 6*n+5)), a(1) = 1.

Source: https://oeis.org/A261306
Credit: @jarrettbranch

A261306 is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 6n+5)|`. The entry records:
*It is conjectured that for all n, a(n) = 0 implies that a(n+1) = 6n+5 is prime, cf. A186258.*

Conventions:
* `a 0` is not part of the sequence (offset 1) and is set to `1` only to make the definition total.
  `a 1 = 1`, and for `n ≥ 1`, `a (n + 1)` is the absolute value of the integer
  `a n - gcd (a n) (6 * n + 5)`.
* When `a(n) = 0`, `gcd(0, 6n+5) = 6n+5`, so `a(n+1) = 6n+5`. The conjecture therefore says
  that `6n+5` is prime whenever `a(n) = 0`, for n ≥ 1, which is what `main` states.
* The name of the entry prints `abs((n) - gcd(a(n), 6*n+5))`. The data (`1, 0, 17, 16, 15, 10, ...`) follow `a(n+1) = abs(a(n) - gcd(a(n), 6n+5))`, the rule of the whole family A261301-A261310 (e.g. `a(4) = 17 - gcd(17, 23) = 16`), and that is the rule used here.
-/

namespace OMA.S_oeis_a261306

/-- The sequence A261306: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (6 * n + 5)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (6 * n + 5) : ℤ))

/-- OEIS A261306 conjecture: for n ≥ 1, `a n = 0` implies that `6n+5` is prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = 0 → (6 * n + 5).Prime := by
  sorry

end OMA.S_oeis_a261306
