import Mathlib

/-!
# Are these inequalities for primes equivalent?

Source: https://mathoverflow.net/questions/207236
Credit: @JeremyDevs

Question (MathOverflow 207236, 2015). Let `p_n` be the `n`th prime, let `L` consist of the
primes satisfying `p_{n+2} - 2 p_{n+1} + p_n > 0`, and let `Q` consist of the primes satisfying
`p_{n+1}^2 < p_n p_{n+2}`. Is `L = Q`? (The inclusion `Q ⊆ L` follows from the arithmetic-geometric
mean inequality; the inequalities were verified equivalent for the first 4,000,000 primes.)

`main` states that the two inequalities are equivalent for every index `n`, i.e. `L = Q`.

Conventions:
* `p_n` is `Nat.nth Nat.Prime n`, which is 0-based (`Nat.nth Nat.Prime 0 = 2`); since the claim is
  for every index, the shift from the 1-based source does not change the statement.
* `p_{n+2} - 2 p_{n+1} + p_n > 0` is written without subtraction as
  `2 * p_{n+1} < p_{n+2} + p_n` in `ℕ`.
-/

namespace OMA.S_mo_207236

/-- For consecutive primes, `p_{n+2} - 2 p_{n+1} + p_n > 0` holds if and only if
`p_{n+1}^2 < p_n p_{n+2}`. -/
theorem main : ∀ n : ℕ,
    (2 * Nat.nth Nat.Prime (n + 1) < Nat.nth Nat.Prime (n + 2) + Nat.nth Nat.Prime n) ↔
    Nat.nth Nat.Prime (n + 1) ^ 2 < Nat.nth Nat.Prime n * Nat.nth Nat.Prime (n + 2) := by
  sorry

end OMA.S_mo_207236
