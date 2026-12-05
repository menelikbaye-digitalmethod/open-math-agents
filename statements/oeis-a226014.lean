import Mathlib

/-!
# A226014: Primes p such that A179382((p+1)/2) = (p-1)/(2^x) for some x>0.

Source: https://oeis.org/A226014
Credit: @rantech-za

The conjecture in the comments (Lear Young, with contributions from Peter Košinár,
Giovanni Resta and Charles R Greathouse IV, May 22 2013): let n be an odd number such that
the period of 1/n is n-1 or a divisor of n-1. Call c = A179382((n+1)/2) the cycle length
of n. If c divides n-1 (with (n-1)/c = 2^x, x > 0, as in the name of the sequence) or
n+1 = 2^x for some x > 0, then n is prime.

Conventions used here:
* A179382(m) is the smallest period of the pseudo-arithmetic progression with initial term 1
  and difference d = 2m-1, where each step maps t to the odd part of t + d. So
  c = A179382((n+1)/2) is the least k > 0 whose k-th iterate of t ↦ oddpart(t + n),
  started at 1, returns to 1. The odd part of m is m / 2 ^ (m.factorization 2).
* The period of 1/n is `orderOf (10 : ZMod n)`. Mathlib gives 0 when 10 is not a unit mod n,
  so the hypothesis forces gcd(n, 10) = 1, matching the PARI program of the entry, which only
  runs over n coprime to 10 (its step pattern [4,2,2,2] skips multiples of 5, and it calls
  znorder(Mod(10, n))). A literal decimal-period reading would be refuted at once by n = 15:
  1/15 = 0.0666... has period 1, which divides 14, and 15 + 1 = 2^4.
* Reading of c divides n-1: the comment says c divides n-1, but the name of the
  sequence, the example (929: (929-1)/2^2 = 232 = c) and the PARI program
  (oddres((n-1)/x) == 1) all require (n-1)/c to be a power of 2. The weak reading (c merely
  divides n-1) is false: n = 451 = 11 * 41 has 10^450 = 1 mod 451 and c = 5 divides 450. So we
  state the power-of-2 reading the conjecture was fitted to: n-1 = c * 2^x with x > 0.
  (x = 0 would need c = n-1, impossible since c is at most (n-1)/2.)
* n ranges over odd n > 1 (the PARI program starts at n = 3; n = 1 is not prime but trivially
  satisfies 1 + 1 = 2^1).
-/

namespace OMA.S_oeis_a226014

theorem main :
    ∀ n : ℕ, 1 < n → Odd n → orderOf (10 : ZMod n) ∣ n - 1 →
      ((∃ x : ℕ, 0 < x ∧
          n - 1 = sInf {k : ℕ | 0 < k ∧
            (fun t : ℕ => (t + n) / 2 ^ (t + n).factorization 2)^[k] 1 = 1} * 2 ^ x) ∨
        (∃ x : ℕ, 0 < x ∧ n + 1 = 2 ^ x)) →
      n.Prime := by
  sorry

end OMA.S_oeis_a226014
