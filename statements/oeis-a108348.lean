import Mathlib

/-!
# A108348: Numbers of the form p^k + p^(k-1) + ... + p + 1 (where p is a prime and k>=0) in ascending order

Source: https://oeis.org/A108348
Credit: @sobrien032

The terms are the numbers `N = p^k + p^(k-1) + ... + p + 1` with `p` prime and `k ≥ 0`, listed in
ascending order (offset 1): 1, 3, 4, 6, 7, 8, 12, 13, 14, 15, ... Here
`p^k + ... + p + 1 = ∑_{i=0}^{k} p^i`, written below as `∑ i ∈ Finset.range (k + 1), p ^ i`; for
`k = 0` it is `1`.

A representation of a term `N` is a pair `(p, k)` with `p` prime, `k ≥ 0` and
`N = p^k + ... + p + 1`; different pairs are different representations. The entry's comment:
31 = 2^4 + 2^3 + 2^2 + 2 + 1 = 5^2 + 5 + 1 admits two representations, `(2, 4)` and `(5, 2)`. The
term 1 has the representation `(p, 0)` for every prime `p`, so it has infinitely many.

The entry's comment (Jianing Song, Nov 22 2022): "Goormaghtigh conjecture implies that 31 is the
only term with 2 representations; see the Wikipedia link below."

A term with 2 representations is a term whose set of representations has exactly 2 elements. The
number of representations is `Set.encard`, which takes values in `ℕ∞`, so an infinite set of
representations (that of 1) never counts as 2. Counting the expressions with `k = 0`, which all
read 1, as a single representation would give 1 one representation, again not 2; for `N > 1` every
representation has `k ≥ 1`, and different pairs give different expressions.

The Goormaghtigh conjecture, in the form on the Wikipedia page that the entry links: the
equation `(x^m - 1)/(x - 1) = (y^n - 1)/(y - 1)` in integers `x, y > 1`, `x ≠ y`, with exponents
`m, n > 2`, written with the convention `x > y > 1` (then `n > m > 2` follows), has only the
solutions `(x, y, m, n) = (5, 2, 3, 5)` and `(90, 2, 3, 13)`, that is
`31 = (5^3 - 1)/(5 - 1) = (2^5 - 1)/(2 - 1)` and `8191 = (90^3 - 1)/(90 - 1) = (2^13 - 1)/(2 - 1)`.
For `x > 1` the quotient `(x^m - 1)/(x - 1)` is exactly `1 + x + ... + x^(m-1)`, so both sides
are written below as such sums, without division.

The statement: if the Goormaghtigh conjecture holds, then for every term `N`, `N` has exactly 2
representations if and only if `N = 31`.
-/

namespace OMA.S_oeis_a108348

/-- The Goormaghtigh conjecture: if `x > y > 1`, `m > 2`, `n > 2` and
`1 + x + ... + x^(m-1) = 1 + y + ... + y^(n-1)`, then `(x, y, m, n)` is `(5, 2, 3, 5)` or
`(90, 2, 3, 13)`. -/
def GoormaghtighConjecture : Prop :=
  ∀ x y m n : ℕ, 1 < y → y < x → 2 < m → 2 < n →
    ∑ i ∈ Finset.range m, x ^ i = ∑ i ∈ Finset.range n, y ^ i →
      (x = 5 ∧ y = 2 ∧ m = 3 ∧ n = 5) ∨ (x = 90 ∧ y = 2 ∧ m = 3 ∧ n = 13)

/-- `N` is a term of A108348: `N = p^k + ... + p + 1` for some prime `p` and some `k ≥ 0`. -/
def IsTerm (N : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ N = ∑ i ∈ Finset.range (k + 1), p ^ i

/-- The representations of `N`: the pairs `(p, k)` with `p` prime, `k ≥ 0` and
`N = p^k + ... + p + 1`. -/
def representations (N : ℕ) : Set (ℕ × ℕ) :=
  {r | r.1.Prime ∧ N = ∑ i ∈ Finset.range (r.2 + 1), r.1 ^ i}

/-- Under the Goormaghtigh conjecture, 31 is the only term with 2 representations. -/
theorem main : GoormaghtighConjecture →
    ∀ N : ℕ, IsTerm N → ((representations N).encard = 2 ↔ N = 31) := by
  sorry

end OMA.S_oeis_a108348
