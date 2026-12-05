import Mathlib

/-!
# A261308: a(n+1) = abs(a(n) - gcd(a(n), 8n+7)), a(1) = 1.

Source: https://oeis.org/A261308
Credit: @jarrettbranch

A261308 is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 8n+7)|`. The entry records:
*It is conjectured that for all n, a(n) = 0 implies that 8n+7 = a(n+1) is prime, cf. A186260.*

Conventions:
* `a 0` is not part of the sequence (offset 1) and is set to `1` only to make the definition total.
  `a 1 = 1`, and for `n ≥ 1`, `a (n + 1)` is the absolute value of the integer
  `a n - gcd (a n) (8 * n + 7)`.
* When `a(n) = 0`, `gcd(0, 8n+7) = 8n+7`, so `a(n+1) = 8n+7`. The conjecture therefore says
  that `8n+7` is prime whenever `a(n) = 0`, for n ≥ 1, which is what `main` states.
-/

namespace OMA.S_oeis_a261308

/-- The sequence A261308: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (8 * n + 7)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (8 * n + 7) : ℤ))

/-- OEIS A261308 conjecture: for n ≥ 1, `a n = 0` implies that `8n+7` is prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = 0 → (8 * n + 7).Prime := by
  sorry

end OMA.S_oeis_a261308
