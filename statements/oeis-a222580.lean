import Mathlib

/-!
# OEIS A222580: alternating sums of consecutive primes with practical neighbours

Source: https://oeis.org/A222580
Credit: Sudharsan Rajendiran

A222580(n) is the number of ways to write `n = p_m - p_{m-1} + ... + (-1)^(m-k) p_k` with `k < m`
and `p_m ≤ 3n`, and `p_m + 1` and `p_k - 1` both practical, where `p_j` denotes the `j`-th prime
(offset 1). Zhi-Wei Sun conjectured (Feb 25 2013) that all the terms are positive, i.e.
`a(n) > 0` for all `n ≥ 1`.

Conventions: `p j = Nat.nth Nat.Prime (j - 1)` is the `j`-th prime for `j ≥ 1` (`p 1 = 2`). A
practical number is a positive integer `N` such that every `m ≤ N` is a sum of distinct divisors
of `N`. A way is a pair `(k, m)` with `1 ≤ k < m`; since `p_m ≤ 3n` forces `m ≤ 3n`, both indices
are taken in `[1, 3n]`. The alternating sum is computed in `ℤ`.
-/

namespace OMA.S_oeis_a222580

/-- The `j`-th prime, for `j ≥ 1` (`p 1 = 2`). -/
noncomputable def p (j : ℕ) : ℕ := Nat.nth Nat.Prime (j - 1)

/-- `N` is practical: `N > 0` and every `m ≤ N` is a sum of distinct divisors of `N`. -/
def IsPractical (N : ℕ) : Prop :=
  0 < N ∧ ∀ m ≤ N, ∃ s ⊆ N.divisors, ∑ d ∈ s, d = m

open Classical in
/-- A222580(n): the number of pairs `(k, m)` with `1 ≤ k < m`, `p_m ≤ 3n`,
`p_m - p_{m-1} + ... + (-1)^(m-k) p_k = n`, and `p_m + 1`, `p_k - 1` practical. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (3 * n) ×ˢ Finset.Icc 1 (3 * n)).filter (fun km =>
    km.1 < km.2 ∧ p km.2 ≤ 3 * n ∧
      ∑ j ∈ Finset.Icc km.1 km.2, (-1 : ℤ) ^ (km.2 - j) * (p j : ℤ) = n ∧
      IsPractical (p km.2 + 1) ∧ IsPractical (p km.1 - 1))).card

/-- Sun's conjecture: all terms are positive. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a222580
