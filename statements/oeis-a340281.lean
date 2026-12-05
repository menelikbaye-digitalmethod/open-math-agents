import Mathlib

/-!
# A340281: a(n) is the smallest prime p such that the number of distinct values of the ratio (number of nonnegative m < p such that m^k == m (mod p))/(number of nonnegative m < p such that -m^k == m (mod p)) is equal to n for some nonnegative k.

Source: https://oeis.org/A340281
Credit: @xor2k

Comment in A340281 (the entry follows it with a proof sketch by Jinyuan Wang, Jan 23 2021):
  Conjecture: a(n) is the smallest prime p such that the number of distinct values of the ratio
  T(p, k) = (number of nonnegative m < p such that m^k == m (mod p))/(number of nonnegative m < p
  such that -m^k == m (mod p)) is equal to n for some 0 <= k <= floor((p + 2)/3).

Conventions and reading choices:
* T is A334006: T(n,k) = (the number of nonnegative bases m < n such that m^k == m (mod n))/(the
  number of nonnegative bases m < n such that -m^k == m (mod n)), as a rational number, with
  -m^k = -(m^k) and 0^0 = 1 as in the PARI, Magma and Mathematica programs of A334006. The
  denominator is never 0 for n >= 1 (m = 0 if k >= 1, m = n - 1 if k = 0).
* The number of distinct values of T(p, k) for a range of k is the cardinality (Set.ncard) of the
  set of rationals T(p, k) with k in that range. Only n >= 1 is considered (offset 1), so a set
  with ncard = n is finite and nonempty.
* a(n) of the entry is read in two ways, both stated: by the name (k runs over all nonnegative
  integers; predicate `full`), and by the first comment of the entry, a(n) is the least prime p
  such that there are n distinct terms in the p-th row of A334006 (0 <= k < p; predicate `row`,
  also the PARI program of the entry up to the value at k = p).
* The conjecture replaces the range of k by 0 <= k <= floor((p + 2)/3) (predicate `restr`). It is
  stated without assuming that a(n) exists: for every n >= 1 and every p, p is the least prime
  with n distinct values in the original sense if and only if p is the least prime with n
  distinct values for 0 <= k <= floor((p + 2)/3). So for every n, a(n) exists iff the restricted
  least prime exists, and then they are equal. (Existence of a(n) for every n is not part of the
  conjecture and is not claimed.)

Numerical check: a Python copy of T reproduces the DATA of A334006 (all 97 terms identical:
1, 1, 1, 1, 3, 1, 1, 2, 1, 3, 1, 5, 1, 1, 1, 1, 3, 1, 3, 1, 3, 1, 7, 1, 3, 1, 3, 1, 1, 4, ...).
For every prime p < 900 the three numbers of distinct values (k <= 2p + 1, k < p,
k <= floor((p + 2)/3)) coincide, and the least primes p < 900 with n distinct values are
a(1..7) = 2, 3, 7, 19, 31, 163, 127, a(9) = 211, a(10) = 883, a(11) = 811, a(13) = 631,
identical with the DATA of A340281 (2, 3, 7, 19, 31, 163, 127, 1459, 211, 883, 811, 472393, 631,
...; the other terms of DATA exceed the search bound 900).
-/

namespace OMA.S_oeis_a340281

/-- A334006: (number of m < n with m^k == m mod n) / (number of m < n with -m^k == m mod n). -/
def T (n k : ℕ) : ℚ :=
  (((Finset.range n).filter (fun m : ℕ => (m : ℤ) ^ k ≡ (m : ℤ) [ZMOD (n : ℤ)])).card : ℚ) /
    (((Finset.range n).filter (fun m : ℕ => -(m : ℤ) ^ k ≡ (m : ℤ) [ZMOD (n : ℤ)])).card : ℚ)

/-- p is prime and T(p, k) takes exactly n distinct values over all nonnegative k. -/
def full (n p : ℕ) : Prop := p.Prime ∧ {t : ℚ | ∃ k : ℕ, T p k = t}.ncard = n

/-- p is prime and T(p, k) takes exactly n distinct values over the p-th row, 0 ≤ k < p. -/
def row (n p : ℕ) : Prop := p.Prime ∧ {t : ℚ | ∃ k : ℕ, k < p ∧ T p k = t}.ncard = n

/-- p is prime and T(p, k) takes exactly n distinct values over 0 ≤ k ≤ floor((p + 2)/3). -/
def restr (n p : ℕ) : Prop := p.Prime ∧ {t : ℚ | ∃ k : ℕ, k ≤ (p + 2) / 3 ∧ T p k = t}.ncard = n

/-- The conjecture: the least prime with n distinct values of T(p, k) is the same when k is
restricted to 0 ≤ k ≤ floor((p + 2)/3), for both readings of a(n). -/
theorem main : ∀ n p : ℕ, 1 ≤ n →
    (IsLeast {q : ℕ | full n q} p ↔ IsLeast {q : ℕ | restr n q} p) ∧
    (IsLeast {q : ℕ | row n q} p ↔ IsLeast {q : ℕ | restr n q} p) := by
  sorry

end OMA.S_oeis_a340281
