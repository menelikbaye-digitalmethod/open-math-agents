import Mathlib

/-!
# OEIS A238737: a(n) = 2n + 2 - A224911(n)

Source: https://oeis.org/A238737
Credit: Sudharsan Rajendiran

A238737(n) (offset 0) is `2n + 2 - A224911(n)`, where A224911(n) is the greatest prime dividing
A190339(n), the denominator of `T(n, n+1)` in the difference table of the Bernoulli numbers:
`T(0, m) = B(m)` (Bernoulli numbers with `B(1) = +1/2`, i.e. A164555/A027642) and
`T(n, m) = T(n-1, m+1) - T(n-1, m)`. The OEIS entry conjectures that the 1's of this sequence
occur exactly at the positions A005097(n+1), i.e. at the indices `(p - 1)/2` for the odd primes
`p`. We state this as: for every `n`, `a(n) = 1` if and only if `2n + 1` is prime.

Conventions: Mathlib's `bernoulli'` is the Bernoulli sequence with `B(1) = +1/2`; the `n`-th
difference is written explicitly as `T(n, m) = ∑_{k ≤ n} (-1)^(n-k) C(n,k) B(m+k)`; the greatest
prime factor of `d` is `d.primeFactors.sup id`; `a n` is an integer.
-/

namespace OMA.S_oeis_a238737

/-- The difference table of the Bernoulli numbers (with `B(1) = +1/2`):
`T(n, m) = ∑_{k=0}^{n} (-1)^(n-k) C(n,k) B(m+k)`, which satisfies `T(0, m) = B(m)` and
`T(n, m) = T(n-1, m+1) - T(n-1, m)`. -/
def T (n m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * bernoulli' (m + k)

/-- A190339(n): the denominator of `T(n, n+1)`. -/
def A190339 (n : ℕ) : ℕ := (T n (n + 1)).den

/-- A224911(n): the greatest prime dividing A190339(n). -/
def A224911 (n : ℕ) : ℕ := (A190339 n).primeFactors.sup id

/-- A238737(n) = 2n + 2 - A224911(n). -/
def a (n : ℕ) : ℤ := 2 * (n : ℤ) + 2 - (A224911 n : ℤ)

theorem main : ∀ n : ℕ, a n = 1 ↔ Nat.Prime (2 * n + 1) := by
  sorry

end OMA.S_oeis_a238737
