import Mathlib

/-!
# OEIS A339185: `n` consecutive primes whose sum has exactly `n` prime factors

Source: https://oeis.org/A339185
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the least prime `p` such that the sum of `n` consecutive primes starting with `p` has
exactly `n` prime factors, counted with multiplicity, or `0` if no such `p` exists (offset 1:
`2, 0, 137, 5, 41, 109, 4253, …`; e.g. `137 + 139 + 149 = 425 = 5^2 · 7`, so `a(3) = 137`). The
entry states the conjecture: such `p` exists for every `n > 2`.

Conventions:
* The primes are enumerated as `Nat.nth Nat.Prime i` (`i = 0, 1, …`); the `n` consecutive primes
  starting with the `i`-th prime are those with indices `i, i + 1, …, i + n - 1`.
* The number of prime factors counted with multiplicity is `primeFactorsList.length`.
-/

namespace OMA.S_oeis_a339185

/-- The sum of the `n` consecutive primes starting with the `i`-th prime (from `i = 0`). -/
noncomputable def consecSum (i n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, Nat.nth Nat.Prime (i + j)

/-- The conjecture stated in the entry: for every `n > 2` some sum of `n` consecutive primes has
exactly `n` prime factors counted with multiplicity. -/
theorem main : ∀ n : ℕ, 2 < n → ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n := by
  sorry

end OMA.S_oeis_a339185
