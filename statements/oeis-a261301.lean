import Mathlib

/-!
# A261301: a(n+1) = abs(a(n) - gcd(a(n), n)), a(1) = 1.

Source: https://oeis.org/A261301
Credit: @jarrettbranch

A261301 is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), n)|`. The entry records:
*It is conjectured that a(n) = 0 implies that n is prime, see A186253.*

Conventions:
* `a 0` is not part of the sequence (offset 1) and is set to `1` only to make the definition total.
  `a 1 = 1`, and for `n ≥ 1`, `a (n + 1)` is the absolute value of the integer
  `a n - gcd (a n) (n)`.
* When `a(n) = 0`, `gcd(0, n) = n`, so `a(n+1) = n`. The conjecture therefore says
  that `n` is prime whenever `a(n) = 0`, for n ≥ 1, which is what `main` states.
-/

namespace OMA.S_oeis_a261301

/-- The sequence A261301: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (n)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (n) : ℤ))

/-- OEIS A261301 conjecture: for n ≥ 1, `a n = 0` implies that `n` is prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = 0 → (n).Prime := by
  sorry

end OMA.S_oeis_a261301
