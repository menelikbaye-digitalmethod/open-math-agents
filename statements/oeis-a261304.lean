import Mathlib

/-!
# A261304: a(n+1) = abs(a(n) - gcd(a(n), 4n+3)), a(1) = 1.

Source: https://oeis.org/A261304
Credit: @jarrettbranch

A261304 is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 4n+3)|`. The entry records:
*It is conjectured that a(n) = 0 implies that 4n+3 = a(n+1) is prime, cf. A186256.*

Conventions:
* `a 0` is not part of the sequence (offset 1) and is set to `1` only to make the definition total.
  `a 1 = 1`, and for `n ≥ 1`, `a (n + 1)` is the absolute value of the integer
  `a n - gcd (a n) (4 * n + 3)`.
* When `a(n) = 0`, `gcd(0, 4n+3) = 4n+3`, so `a(n+1) = 4n+3`. The conjecture therefore says
  that `4n+3` is prime whenever `a(n) = 0`, for n ≥ 1, which is what `main` states.
-/

namespace OMA.S_oeis_a261304

/-- The sequence A261304: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (4 * n + 3)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (4 * n + 3) : ℤ))

/-- OEIS A261304 conjecture: for n ≥ 1, `a n = 0` implies that `4n+3` is prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = 0 → (4 * n + 3).Prime := by
  sorry

end OMA.S_oeis_a261304
