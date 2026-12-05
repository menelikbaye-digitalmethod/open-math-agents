import Mathlib

/-!
# A382261: Golden-ratio Mills-type prime generator

Sources: https://oeis.org/A382261 ("Conjecture: All terms are prime
numbers") and https://oeis.org/A382260, which defines `x` as the smallest
number for which `floor(x^(phi^k))` is prime for every `k > 0`, where
`phi = (1 + sqrt 5) / 2`, assuming Oppermann's conjecture holds. A382261
states that the terms `a(n) = floor(x^(phi^n))` for this `x` are all prime.

Modelling note: the two source statements are one claim about the set `S`
of positive reals that generate primes at the golden-ratio exponents.
Membership in `S` is exactly the A382261 claim (every term is prime); the
A382260 constant is the least element of `S`. Since `IsLeast` includes
membership, the existence of the least element asserts both that the
constant of A382260 exists and that its sequence A382261 is prime-valued.
-/

namespace OMA.S_oeis_a382261

/-- The golden ratio `phi = (1 + sqrt 5) / 2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- A positive real `x` generates primes at the golden-ratio exponents:
`floor(x^(phi^n))` is prime for every `n >= 1`. -/
def IsPrimeGenerator (x : ℝ) : Prop :=
  0 < x ∧ ∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊x ^ (phi ^ n)⌋₊

/-- The constant of A382260 exists, and by membership every term of A382261
built from it is prime. -/
theorem main : ∃ x, IsLeast { x : ℝ | IsPrimeGenerator x } x := by
  sorry

end OMA.S_oeis_a382261
