import Mathlib

/-!
# A188550: Maximal number of divisors d>1 of n-k such that n-d is a multiple of k, when k runs through values 2, 3, ..., floor(sqrt(n)).

Source: https://oeis.org/A188550
Credit: @xor2k

Vladimir Shevelev (Apr 10 2011), in the comment section of A188550:

  Conjecture: if the definition is changed so that k runs through values 2, 3, ...,
  floor((n-2)/2) then, beginning with n=6, the sequence remains without changes.

THIS CONJECTURE IS FALSE as written; the target is `OMA.disproof`. Counterexample n = 208:
with the range of the entry (k = 2, ..., floor(sqrt(208)) = 14) the maximum is a(208) = 4
(attained at k = 4 and k = 13), while with the extended range (k = 2, ..., floor(206/2) = 103)
the maximum is 6, attained at k = 16: the divisors 16, 32, 48, 64, 96, 192 of 208 - 16 = 192
all satisfy 16 | 208 - d. The conjecture holds for 6 <= n <= 207; the failures up to 520 are
n = 208, 221, 312, 391, 504.

Conventions:
* Offset 4. `cnt n k` is the number of divisors d > 1 of n - k with k | n - d (d <= n - k <= n,
  so the truncated subtractions never matter for 2 <= k <= n). `a n` is the maximum of `cnt n k`
  over k = 2, ..., floor(sqrt(n)), as in the name and the Maple program of the entry; `b n` is the
  maximum over k = 2, ..., floor((n-2)/2), the changed definition of the conjecture. The maximum
  is `Finset.sup` (0 for an empty range; the ranges are nonempty for n >= 4 resp. n >= 6).
* `main` is the conjecture: b(n) = a(n) for every n >= 6.
* Robustness of the counterexample (python, n < 520): the claim also fails at n = 208 when the
  upper bound of the extended range is read as ceiling((n-2)/2), floor((n-1)/2), floor(n/2),
  floor((n-3)/2), n-2 or n-1, when the original range is read as k <= ceiling(sqrt(n)) or
  k < sqrt(n), when d >= 1 is allowed, and no index shift of -2, ..., 2 repairs it.
* The later comment of the same author (Jan 21 2013, `Other conjectures: 1) ... 2) ... 3) ...`,
  about primes p with a(p) = 1 or 2 and about squares) is a separate, separately signed comment
  and is not part of this statement.

Numerical check: a Python copy of the definition gives, for n = 4, 5, ...,
1, 1, 2, 1, 2, 2, 3, 2, 2, 1, 4, 3, 2, 3, 4, 2, 3, 4, 4, 3, 2, 3, ...; compared with DATA:
identical for all 117 terms of the entry (n = 4, ..., 120).
-/

namespace OMA.S_oeis_a188550

/-- The number of divisors d > 1 of n - k such that n - d is a multiple of k. -/
def cnt (n k : ℕ) : ℕ :=
  ((Nat.divisors (n - k)).filter (fun d => 1 < d ∧ k ∣ n - d)).card

/-- A188550 (offset 4): the maximum of `cnt n k` over k = 2, ..., floor(sqrt(n)). -/
def a (n : ℕ) : ℕ := (Finset.Icc 2 (Nat.sqrt n)).sup (cnt n)

/-- The changed definition: the maximum of `cnt n k` over k = 2, ..., floor((n-2)/2). -/
def b (n : ℕ) : ℕ := (Finset.Icc 2 ((n - 2) / 2)).sup (cnt n)

/-- Shevelev's conjecture (false, see the header): beginning with n = 6, the changed definition
gives the same sequence. -/
theorem main : ∀ n : ℕ, 6 ≤ n → b n = a n := by
  sorry

end OMA.S_oeis_a188550
