import Mathlib

/-!
# OEIS A236183 related conjecture: sums of two q-th powers mod p

Source: https://oeis.org/A236183
Credit: @max-otc

Claim: for every prime q, there are only finitely many primes p such that not every residue
mod p is the sum of two q-th powers mod p.
Conventions: residues are elements of ZMod p, and q-th powers include 0 (x^q for x : ZMod p).
Not stated here: the sequence A236183 itself (primes p such that this holds for every prime q dividing p-1).
-/

namespace OMA.S_oeis_a236183

/-- Every residue mod p is a sum of two q-th powers mod p. -/
def AllSumsTwoPowers (p q : ℕ) : Prop :=
  ∀ a : ZMod p, ∃ x y : ZMod p, x ^ q + y ^ q = a

theorem main :
    ∀ q : ℕ, q.Prime →
      {p : ℕ | p.Prime ∧ ¬ AllSumsTwoPowers p q}.Finite := by
  sorry

end OMA.S_oeis_a236183
