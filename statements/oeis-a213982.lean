import Mathlib

/-!
# A213982: Least k >= 1 such that prime(n) +- k = 2^m * q, m >= 0, where q >= 2 is prime.

Source: https://oeis.org/A213982
Credit: @rantech-za

Conjecture (V. Shevelev, in the entry): on average, `a(n)` is approximately `c * log(n)`
with `c` in `(0,1)` (calculations up to `10^6` by P. J. C. Moses suggest `c < 0.298`;
the numerical bound is a heuristic remark, not part of the conjecture).

Encoding.
* `prime(n)` is the `n`-th prime, `prime(1) = 2` (offset 1), i.e. `Nat.nth Nat.Prime (n - 1)`.
* An integer `x` has the form `2^m * q` with `m >= 0` and `q >= 2` prime when
  `∃ m q, q.Prime ∧ x = 2^m * q` (so the powers of two `>= 2` qualify, with `q = 2`).
  The difference `prime(n) - k` is taken in `ℤ`, so it is never truncated; a value `<= 0`
  never qualifies. `k = prime(n)` always works (`2 * prime(n)`), so the minimum exists and
  is at most `prime(n)`; hence `prime(n) - k >= 0` at the minimum, and the negative primes
  accepted by the entry's Mathematica program (`PrimeQ[-3]` is true there) never matter.
  A Python port of this rule reproduces the whole b-file (n = 1..10000).
* On average, `a(n)` is approximately `c * log(n)` is read as the mean
  `(a(1) + ... + a(N)) / N` being asymptotic to `c * log(N)`, i.e.
  `(a(1) + ... + a(N)) / (N * log N) → c`. The Python port gives this ratio as
  `0.3028` at `N = 10^4` and `0.3004` at `N = 10^5`.
* The comment also cites A192869 (Broughan and Qizhi) only as motivation; the definition
  here follows the entry's own name and %t program, not any cross-referenced A-number.
-/

namespace OMA.S_oeis_a213982

open Filter

/-- `x = 2^m * q` for some `m >= 0` and some prime `q`. -/
def IsPowTwoTimesPrime (x : ℤ) : Prop :=
  ∃ m q : ℕ, q.Prime ∧ x = 2 ^ m * (q : ℤ)

/-- `a(n)`: the least `k >= 1` such that `prime(n) + k` or `prime(n) - k` has the form
`2^m * q`, `q` prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧
    (IsPowTwoTimesPrime ((Nat.nth Nat.Prime (n - 1) : ℤ) + k) ∨
      IsPowTwoTimesPrime ((Nat.nth Nat.Prime (n - 1) : ℤ) - k))}

/-- Shevelev's conjecture: the average of `a(1), ..., a(N)` is asymptotic to `c * log N`
for some constant `c` with `0 < c < 1`. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) / ((N : ℝ) * Real.log N))
        atTop (nhds c) := by
  sorry

end OMA.S_oeis_a213982
