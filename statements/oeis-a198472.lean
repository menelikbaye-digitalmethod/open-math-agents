import Mathlib

/-!
# OEIS A198472: a Collatz-like map built from sums of two practical numbers

Source: https://oeis.org/A198472
Credit: Sudharsan Rajendiran

A198472: `a(n) = q(n)` if `4 | q(n) - 2`, and `a(n) = q(n)/2` if `4 | q(n)`, where `q(n)` is the
least practical number `q > n` with `2(n+1) - q` practical (offset 1). Zhi-Wei Sun conjectured: if
`b(1) >= 4` is an integer and `b(k+1) = a(b(k))` for `k = 1, 2, 3, ...`, then `b(n) = 4` for some
`n > 0` (a conjecture with the flavor of the Collatz conjecture).

Conventions: a positive integer `N` is practical if every `k` with `1 <= k <= N` is a sum of
distinct divisors of `N`. `q n` is the `sInf` of the set of practical `q > n` with
`q < 2(n+1)` and `2(n+1) - q` practical (the set is nonempty since every even number is a sum of
two practical numbers, by Melfi; practical numbers are positive, so `q < 2(n+1)` is implicit in
the OEIS definition). Practical numbers greater than 1 are even, so `q(n)` is even and the two
OEIS cases are exhaustive; we write `a n = if 4 ∣ q n then q n / 2 else q n`. The conjecture is
stated as: every `m >= 4` reaches `4` under some number of iterations of `a` (taking `b(1) = m`,
`b(j+1) = a^[j] m`).
-/

namespace OMA.S_oeis_a198472

/-- `N` is a practical number: `N > 0` and every `1 ≤ k ≤ N` is a sum of distinct divisors of `N`. -/
def IsPractical (N : ℕ) : Prop :=
  0 < N ∧ ∀ k, 1 ≤ k → k ≤ N → ∃ s ⊆ N.divisors, ∑ d ∈ s, d = k

/-- `q(n)`: the least practical `q > n` with `2(n+1) - q` practical. -/
noncomputable def q (n : ℕ) : ℕ :=
  sInf {x | n < x ∧ x < 2 * (n + 1) ∧ IsPractical x ∧ IsPractical (2 * (n + 1) - x)}

/-- A198472(n): `q(n)` if `q(n) ≡ 2 (mod 4)` and `q(n)/2` if `4 ∣ q(n)`. -/
noncomputable def a (n : ℕ) : ℕ := if 4 ∣ q n then q n / 2 else q n

theorem main : ∀ m : ℕ, 4 ≤ m → ∃ j : ℕ, a^[j] m = 4 := by
  sorry

end OMA.S_oeis_a198472
