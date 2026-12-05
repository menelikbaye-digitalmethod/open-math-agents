import Mathlib

/-!
# OEIS A291191: Representations of 2n+1 as x^2 + y^2 + z^2 + w^2 with 2^(x+y) + 2^(z+w) + 1 prime

Source: https://oeis.org/A291191
Credit: Sudharsan Rajendiran

A291191(n) (offset 1) is the number of ways to write `2n + 1` as `x^2 + y^2 + z^2 + w^2` with
`x, y, z, w` nonnegative integers, `x <= y`, `z <= w`, `x + y < z + w`, and `2^(x+y) + 2^(z+w) + 1`
prime. The OEIS entry (Zhi-Wei Sun) conjectures:
(i) `a(n) > 0` for all `n > 0`, and `a(n) = 1` only for
`n = 1, 2, 3, 6, 7, 11, 12, 16, 19, 20, 23, 26, 63, 75, 98`;
(ii) any integer `n > 1` can be written as `x^2 + y^2 + z^2 + w^2` (nonnegative integers) with
`2^(x+y) + 2^(z+w)` a practical number;
(iii) any positive odd integer can be written as `x^2 + y^2 + z^2 + w^2` with `2^(x+y) + 3^(z+w)`
prime;
(iv) any positive integer not divisible by 32 can be written as `x^2 + y^2 + z^2 + w^2` with
`2^x + 3^y + 4^z` prime.
We state all four as a conjunction. In (i), the list consists exactly of the `n` with `a(n) = 1`
(each listed value does have `a(n) = 1`), so it is stated as an equivalence.

Conventions: representations are ordered quadruples of naturals (each coordinate is at most
`2n + 1`, so counting over `range (2n + 2)` is exhaustive). A practical number is a positive
integer `N` such that every `k` with `1 <= k <= N` is a sum of distinct divisors of `N`.
-/

namespace OMA.S_oeis_a291191

/-- A291191(n): the number of `(x, y, z, w)` with `x^2 + y^2 + z^2 + w^2 = 2n + 1`, `x <= y`,
`z <= w`, `x + y < z + w` and `2^(x+y) + 2^(z+w) + 1` prime. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (2 * n + 2) ×ˢ Finset.range (2 * n + 2) ×ˢ Finset.range (2 * n + 2) ×ˢ
      Finset.range (2 * n + 2)).filter fun q =>
    q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 2 * n + 1 ∧ q.1 ≤ q.2.1 ∧
      q.2.2.1 ≤ q.2.2.2 ∧ q.1 + q.2.1 < q.2.2.1 + q.2.2.2 ∧
      (2 ^ (q.1 + q.2.1) + 2 ^ (q.2.2.1 + q.2.2.2) + 1).Prime).card

/-- `N` is a practical number: `N > 0` and every `k` with `1 <= k <= N` is a sum of distinct
divisors of `N`. -/
def IsPractical (N : ℕ) : Prop :=
  0 < N ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N → ∃ s ⊆ N.divisors, ∑ d ∈ s, d = k

theorem main :
    (∀ n : ℕ, 0 < n → 0 < a n) ∧
    (∀ n : ℕ, 0 < n →
      (a n = 1 ↔ n ∈ ({1, 2, 3, 6, 7, 11, 12, 16, 19, 20, 23, 26, 63, 75, 98} : Finset ℕ))) ∧
    (∀ n : ℕ, 1 < n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsPractical (2 ^ (x + y) + 2 ^ (z + w))) ∧
    (∀ n : ℕ, 0 < n → Odd n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (2 ^ (x + y) + 3 ^ (z + w)).Prime) ∧
    (∀ n : ℕ, 0 < n → ¬ 32 ∣ n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (2 ^ x + 3 ^ y + 4 ^ z).Prime) := by
  sorry

end OMA.S_oeis_a291191
