import Mathlib

/-!
# OEIS A135430: Ramanujan's tau function never takes the values 2 and -2

Source: https://oeis.org/A135430
A135430 lists the numbers `k` for which Ramanujan's function `tau(k) = A000594(k)` is an odd prime
(negative values whose absolute value is prime count as prime): 63001, 458329, 942841, ...
Comment (Olivier Rozier, Feb 03 2016): the terms are `p^(q-1)` with `p`, `q` odd primes, a
consequence of the multiplicativity of `tau` and of `tau(p^(k-1))` being the `k`-th term of a
Lucas sequence. "It is conjectured that the equation |tau(n)|=2 has no solution."

Conventions. `tau` is A000594 (offset 1), defined by its generating function
`∑_{n ≥ 1} tau(n) q^n = q ∏_{m ≥ 1} (1 - q^m)^24`: `tau n` is the coefficient of `q^(n-1)` in the
finite product `∏_{m=1}^{n} (1 - q^m)^24` over `ℤ` (factors with `m ≥ n` do not change that
coefficient). This reproduces the 30 listed terms of A000594, 1, -24, 252, -1472, 4830, -6048,
... The equation is over the positive integers `n`; `tau 0` is a junk value and is not used.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a135430

/-- Ramanujan's tau function: `tau n` is the coefficient of `q^n` in `q ∏_{m ≥ 1} (1 - q^m)^24`,
computed as the coefficient of `q^(n-1)` in `∏_{m=1}^{n} (1 - q^m)^24`. -/
noncomputable def tau (n : ℕ) : ℤ :=
  (∏ m ∈ Finset.range n, (1 - Polynomial.X ^ (m + 1) : Polynomial ℤ) ^ 24).coeff (n - 1)

theorem main : ∀ n : ℕ, 0 < n → |tau n| ≠ 2 := by
  sorry

end OMA.S_oeis_a135430
