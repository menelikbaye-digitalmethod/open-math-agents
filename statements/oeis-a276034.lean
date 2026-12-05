import Mathlib

/-!
# A276034: a(n) is the number of decompositions of 2n into an unordered sum of two primes in
A274987

Source: https://oeis.org/A276034
Credit: @trnorga

A274987 is: primes p such that A274601(p) is a prime, where A274601(m) = 2*3^(s-1) - m with `s`
the number of trits of `m`, i.e. A274601(m) = 2*3^(floor(log_3(2m-1))) - m.

The OEIS entry conjectures (quote): the primes in A274987 (a subset of all primes) are sufficient to
decomposite even numbers into two primes in A274987 when n > 958. `main` states
exactly that: every `2*n` with `n > 958` is a sum of two (not necessarily distinct) primes from
A274987.

Counting convention. An unordered decomposition of `2*n` is a pair `(p, q)` with `p <= q` and
`p + q = 2*n`, so the count runs over `p` in `2, ..., n`, each unordered pair being counted once.
This reproduces the entry's data: a(1..20) = 0,0,1,1,2,1,2,2,2,2,2,2,2,2,2,0,3,2,1,2, with the
zero terms at the indices 1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856,
958 listed in the entry.
-/

namespace OMA.S_oeis_a276034

/-- Membership in OEIS A274987: `p` is prime and `A274601 p = 2 * 3 ^ (log_3 (2p - 1)) - p` is
prime. -/
def inA274987 (p : ℕ) : Prop := p.Prime ∧ (2 * 3 ^ Nat.log 3 (2 * p - 1) - p).Prime

/-- `a n`, OEIS A276034: the number of unordered ways of writing `2*n` as `p + q` with `p <= q`
and both `p` and `q` in A274987. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 2 n).filter (fun p => inA274987 p ∧ inA274987 (2 * n - p))).card

/-- The conjecture of OEIS A276034: `a n > 0` for every `n > 958`. -/
theorem main : ∀ n : ℕ, 958 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a276034
