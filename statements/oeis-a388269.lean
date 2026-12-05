import Mathlib

/-!
# A388269: Odd numbers k for which A000005(k) >= A017665(k)

Source: https://oeis.org/A388269

Name of the entry: odd numbers k for which A000005(k) >= A017665(k), where A000005 is the number of
divisors function, and A017665 is the numerator of the abundancy ratio, sigma(k)/k.

The comment stated here: All odd terms of A001599 and of A007691 are also included in this
sequence.

`main` is that comment. A001599 is the sequence of harmonic (Ore) numbers, the n > 0 for which
sigma(n) divides n * tau(n); A007691 is the sequence of multiply-perfect numbers, the n > 0 that
divide sigma(n). Here sigma is `ArithmeticFunction.sigma 1` and tau(n) is the number of divisors,
`(Nat.divisors n).card`.

Asks left out: the next sentence of the comment (the conjecture that A001599 and A007691 each
contain only the odd term 1), and the question whether the sequence is a subsequence of A388277.

The comment is stated in the entry without proof. This is an OEIS entry, so there is no accepted
answer; it was read on 2026-11-29 UTC. The proof here is this submission's own, not taken from the
source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a388269

/-- A388269: odd k whose number of divisors is at least the numerator of sigma(k)/k. -/
def A388269 : Set ℕ :=
  {k | Odd k ∧ ((Nat.divisors k).card : ℤ) ≥ ((ArithmeticFunction.sigma 1 k : ℚ) / (k : ℚ)).num}

/-- A001599: harmonic (Ore) numbers, sigma(n) divides n * tau(n). -/
def A001599 : Set ℕ :=
  {n | 0 < n ∧ ArithmeticFunction.sigma 1 n ∣ n * (Nat.divisors n).card}

/-- A007691: multiply-perfect numbers, n divides sigma(n). -/
def A007691 : Set ℕ :=
  {n | 0 < n ∧ n ∣ ArithmeticFunction.sigma 1 n}

theorem main :
    (∀ k ∈ A001599, Odd k → k ∈ A388269) ∧ (∀ k ∈ A007691, Odd k → k ∈ A388269) := by
  sorry

end OMA.S_oeis_a388269
