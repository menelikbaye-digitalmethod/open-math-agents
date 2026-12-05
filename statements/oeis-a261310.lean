import Mathlib

/-!
# A261310: a(n+1) = abs(a(n) - gcd(a(n), 10n+9)), a(1) = 1.

Source: https://oeis.org/A261310
Credit: @jarrettbranch

A261310 is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 10n+9)|`. The entry records:
*It is conjectured that for all n, a(n) = 0 implies that a(n+1) = 10n+9 is prime, cf. A186263.*

Conventions:
* `a 0` is not part of the sequence (offset 1) and is set to `1` only to make the definition total.
  `a 1 = 1`, and for `n ≥ 1`, `a (n + 1)` is the absolute value of the integer
  `a n - gcd (a n) (10 * n + 9)`.
* When `a(n) = 0`, `gcd(0, 10n+9) = 10n+9`, so `a(n+1) = 10n+9`. The conjecture therefore says
  that `10n+9` is prime whenever `a(n) = 0`, for n ≥ 1, which is what `main` states.
-/

namespace OMA.S_oeis_a261310

/-- The sequence A261310: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (10 * n + 9)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (10 * n + 9) : ℤ))

/-- OEIS A261310 conjecture: for n ≥ 1, `a n = 0` implies that `10n+9` is prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = 0 → (10 * n + 9).Prime := by
  sorry

end OMA.S_oeis_a261310
