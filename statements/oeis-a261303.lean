import Mathlib

/-!
# A261303: a(n+1) = abs(a(n) - gcd(a(n), 3n+2)), a(1) = 1.

Source: https://oeis.org/A261303
Credit: @jarrettbranch

A261303 is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 3n+2)|`. The entry records:
*It is conjectured that a(n) = 0 implies that 3n+2 = a(n+1) is prime, for all n > 2, cf. A186255.*

Conventions:
* `a 0` is not part of the sequence (offset 1) and is set to `1` only to make the definition total.
  `a 1 = 1`, and for `n ≥ 1`, `a (n + 1)` is the absolute value of the integer
  `a n - gcd (a n) (3 * n + 2)`.
* When `a(n) = 0`, `gcd(0, 3n+2) = 3n+2`, so `a(n+1) = 3n+2`. The conjecture therefore says
  that `3n+2` is prime whenever `a(n) = 0`, for n > 2, which is what `main` states.
* The bound `n > 2` is part of the conjecture: `a(2) = 0`, while `3 * 2 + 2` is composite.
-/

namespace OMA.S_oeis_a261303

/-- The sequence A261303: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (3 * n + 2)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (3 * n + 2) : ℤ))

/-- OEIS A261303 conjecture: for n > 2, `a n = 0` implies that `3n+2` is prime. -/
theorem main : ∀ n : ℕ, 2 < n → a n = 0 → (3 * n + 2).Prime := by
  sorry

end OMA.S_oeis_a261303
