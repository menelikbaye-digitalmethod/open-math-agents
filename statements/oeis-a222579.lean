import Mathlib

/-!
# OEIS A222579: Alternating sums of consecutive primes between practical-adjacent primes

Source: https://oeis.org/A222579
Credit: Sudharsan Rajendiran

A222579(n) (offset 1) is the least prime `p_m` with `p_m + 1` practical such that
`n = p_m - p_{m-1} + ... + (-1)^(m-k) p_k` for some `0 < k < m` with `p_k - 1` practical
(`p_j` is the `j`-th prime, `p_1 = 2`). Zhi-Wei Sun conjectured that a(n) <= 3n for all n > 0
(he also conjectured limits of a(2n-1)/(2n-1) and a(2n)/(2n); these asymptotic claims are not
stated). We state: for every `n > 0` there are `0 < k < m` with `p_m + 1` and `p_k - 1` practical,
`n` equal to the alternating sum, and `p_m <= 3n`. This is equivalent to a(n) existing and being
at most `3n`.

Conventions: `p j = Nat.nth Nat.Prime (j - 1)`, so `p 1 = 2`. The alternating sum is computed in
`ℤ` as `∑ j ∈ Icc k m, (-1)^(m-j) p_j`. A practical number is a positive integer `N` such that every
`k` with `1 <= k <= N` is a sum of distinct divisors of `N` (so `1` is practical, as in the example
a(7) = 19 with `p_1 - 1 = 1`). The definitions reproduce the listed data (checked numerically), and
the bound holds for `n <= 1000`.
-/

namespace OMA.S_oeis_a222579

/-- `N` is a practical number: `N > 0` and every `k` with `1 <= k <= N` is a sum of distinct
divisors of `N`. -/
def IsPractical (N : ℕ) : Prop :=
  0 < N ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N → ∃ s ⊆ N.divisors, ∑ d ∈ s, d = k

/-- The `j`-th prime, 1-indexed: `p 1 = 2`, `p 2 = 3`, ... -/
noncomputable def p (j : ℕ) : ℕ := Nat.nth Nat.Prime (j - 1)

/-- The alternating sum `p_m - p_{m-1} + ... + (-1)^(m-k) p_k`. -/
noncomputable def altSum (k m : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (p j : ℤ)

theorem main :
    ∀ n : ℕ, 0 < n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ IsPractical (p m + 1) ∧
      IsPractical (p k - 1) ∧ altSum k m = (n : ℤ) ∧ p m ≤ 3 * n := by
  sorry

end OMA.S_oeis_a222579
