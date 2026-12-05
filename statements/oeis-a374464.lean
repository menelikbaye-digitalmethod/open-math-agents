import Mathlib

/-!
# OEIS A374464: odd part of k equals odd part of sigma(A003961(k))

Source: https://oeis.org/A374464
Credit: @max-otc

Conjecture: the set of positive integers k such that the odd part of k equals the odd part of
sigma(A003961(k)) is finite. Here A003961 is the completely multiplicative map sending the
i-th prime to the (i+1)-th prime.
Conventions: k ranges over positive integers; the odd part of n is n / 2^(v_2(n)).
-/

namespace OMA.S_oeis_a374464

/-- The next prime after a prime p, as the prime of index (count of primes below p) + 1. -/
noncomputable def nextPrime (p : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)

/-- A003961: completely multiplicative, prime(i) maps to prime(i+1). -/
noncomputable def A003961 (k : ℕ) : ℕ :=
  k.factorization.prod (fun p e => nextPrime p ^ e)

/-- The odd part of n (A000265). -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ padicValNat 2 n

/-- The set of positive k whose odd part equals the odd part of sigma(A003961 k). -/
def S : Set ℕ :=
  {k | 0 < k ∧ oddPart k = oddPart (ArithmeticFunction.sigma 1 (A003961 k))}

theorem main : S.Finite := by
  sorry

end OMA.S_oeis_a374464
