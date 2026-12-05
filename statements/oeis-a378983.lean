import Mathlib

/-!
# A378983: Numbers k such that (A003961(k)-2*k) divides (A003961(k)-(1+sigma(k)))

Source: https://oeis.org/A378983
Author of the entry: Antti Karttunen, Dec 13 2024.

Name: "Numbers k such that (A003961(k)-2*k) divides (A003961(k)-(1+sigma(k))), where
A003961 is fully multiplicative with a(prime(i)) = prime(i+1), and sigma is the sum of
divisors function."

Conjecture (from the entry): "Conjecture: A202274 gives all terms of A028982 that occur
in this sequence."

* A028982: "Squares and twice squares." (positive terms).
* A202274: "Numbers k for which sigma(k) = 2^m - 1 for some m."

Formalization notes.
* Offset 1: the terms are positive integers k.
* `nextPrime p` is the least prime greater than p, so `A003961 n` (the product of
  `nextPrime p` over the prime factors p of n, with repetition) is the fully multiplicative
  function sending prime(i) to prime(i+1), with A003961(1) = 1.
* The divisibility is taken in the integers, as in the entry's examples (for k = 25 the
  divisor is -1; a zero divisor divides only zero).
* The conjecture says that the set of terms of A378983 lying in A028982 is exactly
  A202274, stated as an equivalence for every positive k.
-/

namespace OMA.S_oeis_a378983

open ArithmeticFunction

/-- The least prime greater than p. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q : ℕ | p < q ∧ q.Prime}

/-- A003961: fully multiplicative with prime(i) ↦ prime(i+1). -/
noncomputable def A003961 (n : ℕ) : ℕ := (n.primeFactorsList.map nextPrime).prod

/-- k is a term of A378983. -/
def InA378983 (k : ℕ) : Prop :=
  0 < k ∧ ((A003961 k : ℤ) - 2 * k) ∣ ((A003961 k : ℤ) - (1 + (sigma 1 k : ℤ)))

/-- k is a term of A028982 (a positive square or twice a square). -/
def InA028982 (k : ℕ) : Prop := 0 < k ∧ ((∃ m : ℕ, k = m ^ 2) ∨ ∃ m : ℕ, k = 2 * m ^ 2)

/-- k is a term of A202274. -/
def InA202274 (k : ℕ) : Prop := 0 < k ∧ ∃ m : ℕ, sigma 1 k = 2 ^ m - 1

theorem main : ∀ k : ℕ, (InA028982 k ∧ InA378983 k) ↔ InA202274 k := by
  sorry

end OMA.S_oeis_a378983
