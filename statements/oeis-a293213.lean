import Mathlib

/-!
# A293213: Primes p with phi(p-1) a primitive root modulo p, where phi(.) is Euler's totient function (A000010).

Source: https://oeis.org/A293213
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A293213 (Zhi-Wei Sun, Oct 02 2017): Conjecture: The
sequence contains infinitely many terms.

Conventions:
* The sequence has offset 1 (data 2, 5, 23, 43, 47, 67, 101, 149, 167, 211, 229, 263, ...).
* phi is the Euler totient function `Nat.totient`.
* An integer g is a primitive root modulo a prime P when its residue class has multiplicative
  order P - 1 in `ZMod P` (`orderOf`).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a293213

/-- p is a term of A293213. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ orderOf ((Nat.totient (p - 1) : ℕ) : ZMod p) = p - 1

/-- The conjecture recorded in A293213. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a293213
