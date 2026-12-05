import Mathlib

/-!
# A202996: least prime `q` with `prime(n)^2 - q^2 - 1` and `prime(n)^2 - q^2 + 1` twin primes

Source: https://oeis.org/A202996
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A202996(n) (offset 1) is the least prime `q` such that `prime(n)^2 - q^2 - 1` and
`prime(n)^2 - q^2 + 1` are twin primes, or 0 if there is no solution:
0, 0, 0, 0, 7, 0, 7, 7, 17, 23, 19, 7, 19, 19, 11, ... For instance, for `prime(5) = 11`,
`11^2 - 7^2 - 1 = 71` and 71, 73 are twin primes.

Conjecture (OEIS comment): `a(n) > 0` for `n > 6`.

Formalization notes:
* `prime(n)` is `Nat.nth Nat.Prime (n - 1)`. The subtractions are in the natural numbers; a
  prime `q >= prime(n)` gives the values 0 and 1, which are not prime, so only `q < prime(n)`
  can occur.
* The second conjecture of the entry (on the sums of the `q` and of the primes) is not stated.
-/

namespace OMA.S_oeis_a202996

/-- For every `n > 6` some prime `q` makes `p^2 - q^2 - 1` and `p^2 - q^2 + 1` prime,
where `p = prime(n)`. -/
theorem main :
    ∀ n : ℕ, 6 < n → ∃ q : ℕ, q.Prime ∧
      ((Nat.nth Nat.Prime (n - 1)) ^ 2 - q ^ 2 - 1).Prime ∧
      ((Nat.nth Nat.Prime (n - 1)) ^ 2 - q ^ 2 + 1).Prime := by
  sorry

end OMA.S_oeis_a202996
