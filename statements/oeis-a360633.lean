import Mathlib

/-!
# OEIS A360633: greedy multiplication table, every integer appears

Source: https://oeis.org/A360633

Credit: @max-otc

Claim: with A360613 the lexicographically earliest sequence of positive integers whose products a(2u-1)*a(2v) are all distinct, every positive integer equals A360613(2n-1) * A360613(2k) for some n, k > 0.
Conventions: A360613 has offset 1 and is built greedily, taking each term as the least positive integer keeping all products distinct. This is assumed to equal the lexicographically earliest sequence, since every finite prefix can be extended. The array has n, k > 0.
Not stated here: the antidiagonal reading order (it does not affect the claim).
-/

namespace OMA.S_oeis_a360633

/-- All products of a term at an odd 1-based position with a term at an even 1-based position
(0-based: even index with odd index) are distinct for pairs of positions. -/
def good (l : List ℕ) : Prop :=
  ∀ i j i' j' : ℕ, i < l.length → j < l.length → i' < l.length → j' < l.length →
    i % 2 = 0 → j % 2 = 1 → i' % 2 = 0 → j' % 2 = 1 →
    l.getD i 0 * l.getD j 0 = l.getD i' 0 * l.getD j' 0 → i = i' ∧ j = j'

/-- Greedy prefixes: append the least positive integer keeping the list good. -/
noncomputable def prefixList : ℕ → List ℕ
  | 0 => []
  | n + 1 => prefixList n ++ [sInf {m : ℕ | 0 < m ∧ good (prefixList n ++ [m])}]

/-- A360613(n), offset 1. -/
noncomputable def a360613 (n : ℕ) : ℕ := (prefixList n).getD (n - 1) 0

/-- A360633(n, k) = A360613(2n-1) * A360613(2k). -/
noncomputable def A (n k : ℕ) : ℕ := a360613 (2 * n - 1) * a360613 (2 * k)

theorem main : ∀ m : ℕ, 0 < m → ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ A n k = m := by
  sorry

end OMA.S_oeis_a360633
