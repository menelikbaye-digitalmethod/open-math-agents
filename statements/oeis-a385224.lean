import Mathlib

/-!
# OEIS A385224: primes `p` such that the multiplicative order of `-4` modulo `p` is odd

Source: https://oeis.org/A385224
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the primes `p` such that the multiplicative order of `-4` modulo `p` is odd
(offset 1: `5, 13, 29, 37, 41, 53, 61, 101, 109, …`). The entry states the conjecture: this sequence has density `1/3`
among the primes.

Conventions:
* The multiplicative order of `-4` modulo `p` is `orderOf ((-4 : ℤ) : ZMod p)`. When `p ∣ 4`
  the residue `-4 mod p` is `0`, which has no multiplicative order; Mathlib's `orderOf` is then `0`,
  an even number, so such `p` are not in the sequence, in agreement with the data.
* Density among the primes means natural density relative to the primes: the number of terms
  `≤ x` divided by the number of primes `≤ x` (`Nat.primeCounting x`) tends to `1/3` as
  `x → ∞`.
-/

namespace OMA.S_oeis_a385224

open Filter Topology

/-- `p` is a term: a prime such that the multiplicative order of `-4` modulo `p` is odd. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ Odd (orderOf ((-4 : ℤ) : ZMod p))

/-- The number of terms `≤ x`. -/
noncomputable def termCount (x : ℕ) : ℕ :=
  by classical exact ((Finset.range (x + 1)).filter IsTerm).card

/-- The conjecture stated in the entry: the sequence has density `1/3` among the primes. -/
theorem main :
    Tendsto (fun x : ℕ => (termCount x : ℝ) / (Nat.primeCounting x : ℝ)) atTop (𝓝 (1 / 3)) := by
  sorry

end OMA.S_oeis_a385224
