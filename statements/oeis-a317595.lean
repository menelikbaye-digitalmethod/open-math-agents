import Mathlib

/-!
# OEIS A317595: definedness for n ≥ 2 (Goldbach)

Source: https://oeis.org/A317595

Credit: @max-otc

The sequence A317595 counts primes between 2n and the largest prime p such that 2n - p is also prime.
The site's remark is that, if the Goldbach Conjecture holds, the sequence is defined for all n ≥ 2.
Definedness for n ≥ 2 means that for each such n there is a prime p with 2n - p also prime (so a largest such p exists).
Stated here: for every n ≥ 2 there are primes p and q with p + q = 2n.
Not stated here: the implication from Goldbach itself, which would be vacuous, and the counting part of the sequence.
-/

namespace OMA.S_oeis_a317595

/-- The definedness condition for A317595 at index n: some prime p has 2n - p prime. -/
def DefinedAt (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

theorem main : ∀ n : ℕ, 2 ≤ n → DefinedAt n := by
  sorry

end OMA.S_oeis_a317595
