import Mathlib

/-!
# A212210: Triangle read by rows: T(n,k) = pi(n) + pi(k) - pi(n+k), n >= 1, 1 <= k <= n, where pi() = A000720().

Source: https://oeis.org/A212210
Credit: @Cameron-Lyons

The comments of A212210 carry one conjecture (the second Hardy–Littlewood conjecture):

*It is conjectured that pi(x) + pi(y) >= pi(x+y) for 1 < y <= x.*

Here pi = A000720 is the prime-counting function, `Nat.primeCounting` (the number of primes
`≤ n`). As everywhere in this entry, whose terms are indexed by integers n, k, the variables x and
y range over the natural numbers; the range `1 < y ≤ x` is kept exactly as written.

Written with Antigravity (AI-assisted).
-/

namespace OMA.S_oeis_a212210

theorem main :
    ∀ x y : ℕ, 1 < y → y ≤ x → Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  sorry

end OMA.S_oeis_a212210
