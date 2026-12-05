import Mathlib

/-!
# OEIS A186255: 3 b(n) + 2 over the zeros b(n) of u(n+1) = |u(n) - gcd(u(n), 3n+2)|

Source: https://oeis.org/A186255
Credit: Sudharsan Rajendiran

A186255(n) = `3 b_3(n) + 2`, where `b_3` lists the zeros of the sequence A261303:
`u(1) = 1`, `u(n+1) = |u(n) - gcd(u(n), 3n + 2)|`. Benoit Cloitre conjectured the general
statement for all `m` (that is the content of the sibling entry A186254, stated there); for this
entry (`m = 3`) it appears that `a(n)` is prime for `n ≥ 2`. We state this `m = 3` claim.

Conventions: `u n` for `n ≥ 1` with `u 1 = 1` and `u n = |u (n-1) - gcd(u (n-1), 3n - 1)|` for
`n ≥ 2` (the same recurrence, reindexed; `u 0 = 1` is junk and unused). The first zero is at
`n = 2` (`a(1) = 8`), so the claim is: every zero `n > 2` of `u` has `3n + 2` prime.
-/

namespace OMA.S_oeis_a186255

/-- `u 1 = 1`, `u n = |u (n-1) - gcd(u (n-1), 3n - 1)|` for `n ≥ 2` (A261303). -/
def u : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => Int.natAbs ((u (n + 1) : ℤ) - (Nat.gcd (u (n + 1)) (3 * (n + 2) - 1) : ℤ))

/-- Conjecture: for every zero `n` of `u` other than the first one (`n = 2`), `3n + 2` is prime. -/
theorem main : ∀ n : ℕ, 2 < n → u n = 0 → (3 * n + 2).Prime := by
  sorry

end OMA.S_oeis_a186255
