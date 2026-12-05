import Mathlib

/-!
# A331546: number of residues `k^(k+1) + (k+1)^k (mod prime(n))`, `k = 0..prime(n)-1`

Source: https://oeis.org/A331546
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A331546(n) (offset 1) is `|{k^(k+1)+(k+1)^k (mod prime(n)): k = 0..prime(n)-1}|`:
1, 3, 5, 6, 7, 9, 11, 15, 15, 17, ... For instance `a(2) = 3` since
`{0^1+1^0, 1^2+2^1, 2^3+3^2} = {1, 3, 17}` is a complete system of residues modulo 3.

Conjecture (OEIS comment): `|{k^(k+1)+(k+1)^k (mod p): k = 0..p-1}| = (1-1/e)*p + O(p^(1/2))`,
where `p` denotes a prime.

Formalization notes:
* `c p` is the number of distinct residues for the modulus `p`, so that
  `A331546(n) = c (prime(n))`. Lean's `0 ^ 0 = 1` gives the term `0^1 + 1^0 = 1` for `k = 0`.
* The error term is stated along the sequence of primes: `Nat.nth Nat.Prime n` is the
  `(n+1)`-th prime, and the difference `c p - (1 - 1/e) p` is big-O of `sqrt p` as `n` tends
  to infinity.
-/

namespace OMA.S_oeis_a331546

/-- The number of residues `k^(k+1) + (k+1)^k mod p` for `k = 0, ..., p-1`. -/
def c (p : ℕ) : ℕ :=
  ((Finset.range p).image fun k : ℕ => (k ^ (k + 1) + (k + 1) ^ k) % p).card

/-- `c(p) = (1 - 1/e) p + O(√p)` along the primes `p`. -/
theorem main :
    (fun n : ℕ => (c (Nat.nth Nat.Prime n) : ℝ) -
        (1 - Real.exp (-1)) * (Nat.nth Nat.Prime n : ℝ)) =O[Filter.atTop]
      fun n : ℕ => Real.sqrt (Nat.nth Nat.Prime n : ℝ) := by
  sorry

end OMA.S_oeis_a331546
