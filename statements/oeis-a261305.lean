import Mathlib

/-!
# A261305: a(n+1) = abs(a(n) - gcd(a(n), 5*n+4)), u(1) = 1.

Source: https://oeis.org/A261305
Credit: @jarrettbranch

A261305 is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 5n+4)|`. The entry records:
*It is conjectured that a(n) = 0 implies that 5n+4 = a(n+1) is prime for n > 2, cf. A186256.*

Conventions:
* `a 0` is not part of the sequence (offset 1) and is set to `1` only to make the definition total.
  `a 1 = 1`, and for `n ≥ 1`, `a (n + 1)` is the absolute value of the integer
  `a n - gcd (a n) (5 * n + 4)`.
* When `a(n) = 0`, `gcd(0, 5n+4) = 5n+4`, so `a(n+1) = 5n+4`. The conjecture therefore says
  that `5n+4` is prime whenever `a(n) = 0`, for n > 2, which is what `main` states.
* The entry writes `u(1) = 1` for `a(1) = 1` (the sequence is the `u(n)` of A186256).
* The bound `n > 2` is part of the conjecture: `a(2) = 0`, while `5 * 2 + 4` is composite.
-/

namespace OMA.S_oeis_a261305

/-- The sequence A261305: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (5 * n + 4)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (5 * n + 4) : ℤ))

/-- OEIS A261305 conjecture: for n > 2, `a n = 0` implies that `5n+4` is prime. -/
theorem main : ∀ n : ℕ, 2 < n → a n = 0 → (5 * n + 4).Prime := by
  sorry

end OMA.S_oeis_a261305
