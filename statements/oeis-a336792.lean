import Mathlib

/-!
# A336792: Values of odd prime numbers, D, for incrementally largest values of minimal positive y satisfying the equation x^2 - D*y^2 = -2.

Source: https://oeis.org/A336792

Conjecture (from the entry, comment by Wolfdieter Lang, Dec 22 2020): "For solutions of this
Diophantine equation it is sufficient to consider the odd primes p(n) := A007520(n), for n >= 1,
the primes 3 (mod 8). [...] The conjecture is that each p(n) leads to solutions."

Formalization notes.
* A007520 lists the primes congruent to 3 modulo 8, so p(n) ranges over exactly the primes p
  with `p % 8 = 3`.
* "Leads to solutions" means that x^2 - p*y^2 = -2 has an integer solution; the entry speaks of
  the minimal positive y, so the solution is asked with y > 0 (any solution has y != 0, and the
  sign of y can be flipped, so this is the same claim).
* The equation is stated over the integers.
-/

namespace OMA.S_oeis_a336792

theorem main : ∀ p : ℕ, p.Prime → p % 8 = 3 →
    ∃ x y : ℤ, 0 < y ∧ x ^ 2 - (p : ℤ) * y ^ 2 = -2 := by
  sorry

end OMA.S_oeis_a336792
