import Mathlib

/-!
# OEIS A090304: finitely many n yield no prime by subtracting 2, 3, 5, 7, …

Source: https://oeis.org/A090304
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

A090303(n): begin with `n` and consider the numbers obtained by successively subtracting
`2, 3, 5, 7, 11, …`; `A090303(n)` is the largest prime that arises, i.e. the largest prime of
the form `n - (prime(1) + ⋯ + prime(r))`, or `0` if no such prime exists. A090304 lists the
indices `n` with `A090303(n) = 0` (`1, 2, 3, 6, 11, 14, 26, 32, …`; the last one found is
`a(214) = 16866`, with no more terms up to `10^9`). Conjecture: the sequence is finite.

Conventions:
* `primeSum r = prime(1) + ⋯ + prime(r) = ∑_{i < r} Nat.nth Nat.Prime i` (A007504).
* At least one prime is subtracted (`r ≥ 1`): e.g. `A090303(7) = 5`, not `7`.
* `A090303(n) = 0` iff `n - primeSum r` is prime for no `r ≥ 1`. Natural-number subtraction
  is harmless here: once `primeSum r ≥ n` the difference is `0`, which is not prime.
* The conjecture: the set of `n ≥ 1` with `A090303(n) = 0` is finite.
-/

namespace OMA.S_oeis_a090304

/-- A007504: the sum of the first `r` primes. -/
noncomputable def primeSum (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, Nat.nth Nat.Prime i

/-- `A090303(n) = 0`: no number `n - (2 + 3 + ⋯ + prime(r))` with `r ≥ 1` is prime. -/
def NoPrime (n : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ¬ (n - primeSum r).Prime

/-- A090304 is finite. -/
theorem main : {n : ℕ | 1 ≤ n ∧ NoPrime n}.Finite := by
  sorry

end OMA.S_oeis_a090304
