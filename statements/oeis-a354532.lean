import Mathlib

/-!
# A354532 — k with 2*(2^k-1) in A354525, and k not a Mersenne exponent

https://oeis.org/A354532 lists the numbers `k` that are not Mersenne exponents (A000043, the `k`
with `2^k - 1` prime) and such that `2*(2^k-1)` belongs to A354525; the listed terms are
`1, 9, 67, 137, 727`. Its conjecture is: all terms beyond `a(2) = 9` are primes, i.e. every term
other than `1` and `9` is prime.

A354525 is given at https://oeis.org/A354525 by the three equivalent descriptions

  `A354512(k) = A001221(k)`,
  for every prime factor `p` of `k`, `gpf(k + p) = p` (gpf = A006530),
  for every prime factor `p` of `k`, `k + p` is `p`-smooth,

and its PARI program is `isA354525(n) = my(f=factor(n)[, 1]); for(i=1, #f,
if(gpf(n+f[i])!=f[i], return(0))); 1`. Since `p | k + p` always, `gpf(k+p) = p` is the same as
`k + p` having no prime factor larger than `p`, which is the definition used below. The PARI
program of A354532 (`isA354532`) tests exactly this for `N = 2^n - 1` after rejecting prime
`N`, together with the extra `lim` shortcuts that only speed the huge cases up.

The condition `1 ≤ k` is the offset of A354532 (which starts at `k = 1`); it also rules out
`k = 0`, where `2*(2^0-1) = 0` has no prime factors and the smoothness condition would hold
vacuously.
Credit: @trnorga
-/

namespace OMA.S_oeis_a354532

/-- `m` is `p`-smooth: every prime factor of `m` is at most `p`. -/
def Smooth (p m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p

/-- A354525: for every prime factor `p` of `m`, the number `m + p` is `p`-smooth (equivalently
`gpf(m + p) = p`, since `p` divides `m + p`). -/
def A354525 (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → Smooth p (m + p)

/-- A354532: `k ≥ 1`, `2^k - 1` is not prime (so `k` is not a Mersenne exponent, A000043), and
`2*(2^k-1)` is in A354525. -/
def A354532 (k : ℕ) : Prop := 1 ≤ k ∧ ¬ (2 ^ k - 1).Prime ∧ A354525 (2 * (2 ^ k - 1))

/-- The conjecture of https://oeis.org/A354532: all terms beyond `a(2) = 9` are primes. -/
theorem main : ∀ k : ℕ, A354532 k → k ≠ 1 → k ≠ 9 → k.Prime := by
  sorry

end OMA.S_oeis_a354532
