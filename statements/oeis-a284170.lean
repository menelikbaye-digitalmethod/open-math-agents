import Mathlib

/-!
# A284170: the sequences a(1)=prime(i), a(2)=prime(j), a(n)=gpf(a(n-1)+a(n-2)+1) always eventually repeat

Source: https://oeis.org/A284170

Credit: @max-otc

Claim: for all i, j ≥ 1, the sequence a(1)=prime(i), a(2)=prime(j), a(n)=A006530(a(n-1)+a(n-2)+1) for n ≥ 3 is eventually periodic. This is equivalent to T(i,j) > 0, i.e. the sequence does not contain arbitrarily large primes.
Conventions: the sequence is stored 0-indexed (pairSeq p q m = a(m+1)). prime(i) is Nat.nth Nat.Prime (i-1) for i ≥ 1. A006530 is the greatest prime factor, computed as the max of primeFactors; the arguments are always at least 5, so the value 1 never arises.
-/

namespace OMA.S_oeis_a284170

/-- Greatest prime factor (A006530) for n ≥ 2, as the maximum of the prime factors. -/
def gpf (n : ℕ) : ℕ := n.primeFactors.sup id

/-- The sequence started from p, q (0-indexed): f 0 = p, f 1 = q, f (m+2) = gpf (f m + f (m+1) + 1). -/
def pairSeq (p q : ℕ) : ℕ → ℕ
  | 0 => p
  | 1 => q
  | (n + 2) => gpf (pairSeq p q n + pairSeq p q (n + 1) + 1)

/-- The sequence is eventually periodic. -/
theorem main : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
    ∃ N P : ℕ, 0 < P ∧ ∀ n ≥ N,
      pairSeq (Nat.nth Nat.Prime (i - 1)) (Nat.nth Nat.Prime (j - 1)) (n + P)
        = pairSeq (Nat.nth Nat.Prime (i - 1)) (Nat.nth Nat.Prime (j - 1)) n := by
  sorry

end OMA.S_oeis_a284170
