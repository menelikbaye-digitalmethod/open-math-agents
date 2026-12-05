import Mathlib

/-!
# A293978: orbit of 443 under the PrimeLatz map (Angelini's PrimeLatz conjecture)

Source: https://oeis.org/A293978 (OEIS Foundation, CC BY-SA 4.0)
Credit: @leonidasbuechler

A293978: *Start with 443; if even, divide by 2; if odd, add next three primes: Orbit of 443 under
iterations of A174221, the "PrimeLatz" map.* Data: 443, 1810, 905, 3642, ...
(443 + 449 + 457 + 461 = 1810.)

The entry records the conjecture stated here:
  *Angelini conjectures that the orbit under A174221 becomes periodic for any initial value. He
  calls this the PrimeLatz conjecture (as a tribute to L. Collatz, known for the 3n+1 conjecture).*

(The orbit of 443 itself is reported in the entry to be periodic from a(9066) = 26 on; the
conjecture is the general statement for every initial value.)

Reading of the source:
* A174221 (offset 0): `a(n) = n/2` if `n` is even, otherwise `n` plus the next three primes `> n`.
  `nextPrime m` is the least prime `> m` (primes are unbounded, so the `sInf` is attained); the next
  three primes `> n` are `nextPrime n`, `nextPrime (nextPrime n)`, `nextPrime (nextPrime (nextPrime n))`.
* "any initial value": every natural number `n` (A174221 has offset 0; `0` is a fixed point).
* "the orbit becomes periodic": there are `K` and `p > 0` with `f^[K + p] n = f^[K] n`.
-/

namespace OMA.S_oeis_a293978

/-- The least prime greater than `m`. -/
noncomputable def nextPrime (m : ℕ) : ℕ := sInf {q | m < q ∧ q.Prime}

/-- A174221, the PrimeLatz map: `n / 2` for even `n`, otherwise `n` plus the next three
primes `> n`. -/
noncomputable def primeLatz (n : ℕ) : ℕ :=
  if Even n then n / 2
  else n + nextPrime n + nextPrime (nextPrime n) + nextPrime (nextPrime (nextPrime n))

/-- Angelini's PrimeLatz conjecture (as recorded in OEIS A293978): for every initial value `n`,
the orbit of `n` under A174221 becomes periodic. -/
theorem main : ∀ n : ℕ, ∃ K p : ℕ, 0 < p ∧ primeLatz^[K + p] n = primeLatz^[K] n := by
  sorry

end OMA.S_oeis_a293978
