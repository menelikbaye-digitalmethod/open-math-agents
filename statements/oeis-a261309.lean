import Mathlib

/-!
# A261309: a(n+1) = abs(a(n) - gcd(a(n), 9n+8)), u(1) = 1.

Source: https://oeis.org/A261309
Credit: @jarrettbranch

A261309 is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 9n+8)|`. The entry records:
*It is conjectured that for all n > 2, u(n) = 0 implies that u(n+1) = 9n+8 is prime, cf. A186261.*

Conventions:
* `a 0` is not part of the sequence (offset 1) and is set to `1` only to make the definition total.
  `a 1 = 1`, and for `n ≥ 1`, `a (n + 1)` is the absolute value of the integer
  `a n - gcd (a n) (9 * n + 8)`.
* When `a(n) = 0`, `gcd(0, 9n+8) = 9n+8`, so `a(n+1) = 9n+8`. The conjecture therefore says
  that `9n+8` is prime whenever `a(n) = 0`, for n > 2, which is what `main` states.
* The entry writes `u(1) = 1` for `a(1) = 1` (the sequence is the `u(n)` of A186261).
* The bound `n > 2` is part of the conjecture: `a(2) = 0`, while `9 * 2 + 8` is composite.
-/

namespace OMA.S_oeis_a261309

/-- The sequence A261309: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (9 * n + 8)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (9 * n + 8) : ℤ))

/-- OEIS A261309 conjecture: for n > 2, `a n = 0` implies that `9n+8` is prime. -/
theorem main : ∀ n : ℕ, 2 < n → a n = 0 → (9 * n + 8).Prime := by
  sorry

end OMA.S_oeis_a261309
