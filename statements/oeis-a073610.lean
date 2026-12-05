import Mathlib

/-!
# A073610: Number of primes of the form n-p where p is a prime.

Source: https://oeis.org/A073610
Credit: @xor2k

Comment section of A073610 (no author given in the entry):
  a(2k+1) = 2 if (2k-1) is prime, else a(2k+1)=0 (for any k). This sequence can be used to
  re-describe a couple of conjectures: the Goldbach conjecture == a(2n) > 0 for all n>=2; twin
  primes conjecture == for any n, there is a prime p>n s.t. a(p)>0.

Only the first sentence, a(2k+1) = 2 if (2k-1) is prime, else a(2k+1) = 0 (for any k), is
formalized. The remarks on the Goldbach conjecture and the twin primes conjecture restate open
problems in terms of the sequence; they are left out.

Conventions:
* offset 1; `a n` is the number of primes p such that n - p is prime (equivalently the number of
  ordered ways of writing n as a sum of two primes, as another comment of the entry says). Such a
  p satisfies p < n, so p ranges over `Finset.range n`; the subtraction `n - p` is then exact.
* For any k: every k : ℕ, so the indices 2k+1 are exactly the odd n ≥ 1, all in the offset range.
* `2 * k - 1` is natural subtraction. It is exact for k ≥ 1. For k = 0 the integer 2k-1 is -1,
  which is not a prime, and the truncated value 0 is not a prime either, so the formal condition
  agrees with the sentence for every k (k = 0: a(1) = 0; k = 1: 2k-1 = 1 is not prime, a(3) = 0;
  k = 2: 2k-1 = 3 is prime, a(5) = 2).

Numerical check: a Python copy of the definition gives 0, 0, 0, 1, 2, 1, 2, 2, 2, 3, 0, 2, 2, 3,
2, 4, 0, 4, 2, 4, ... for a(1), a(2), ...; compared with DATA: identical for the first 98 terms
(all terms of the entry). The claim was checked for all k < 800, including k = 0, 1, 2.
-/

namespace OMA.S_oeis_a073610

/-- A073610 (offset 1): the number of primes p such that n - p is prime. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card

/-- a(2k+1) = 2 if 2k-1 is prime, else a(2k+1) = 0, for any k. -/
theorem main : ∀ k : ℕ, a (2 * k + 1) = if Nat.Prime (2 * k - 1) then 2 else 0 := by
  sorry

end OMA.S_oeis_a073610
