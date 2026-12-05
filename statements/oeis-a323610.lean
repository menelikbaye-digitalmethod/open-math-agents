import Mathlib

/-!
# A323610: List of 5-powerful numbers

Source: https://oeis.org/A323610
Definition of k-powerful (from A323395): a positive integer n is k-powerful when
{1, 2, ..., n} admits a partition into A and B such that the sum of the j-th powers of A
equals the sum of the j-th powers of B, for all j = 0, 1, ..., k.

Conjecture (as recorded in the entry): "The sequence consists of the multiples of 8 that are
greater than or equal to 64, together with 48. The result is due to D. Boyd, Berend, and
Golan. It had been conjectured that the sequence began with 64, but Boyd discovered the set
{1,2,7,10,11,12,13,14,16,17,21,22,27,28,32,33,35,36,37,38,39,42,47,48}, which shows that 48
is 5-powerful."

The statement below is the earlier conjecture quoted there: the sequence of 5-powerful
numbers began with 64, that is, 64 is the least 5-powerful number.

Formalization notes.
* `IsPowerful k n`: some `A ⊆ {1, ..., n}` has, for every `j ≤ k`, the same sum of j-th
  powers as its complement `B = {1, ..., n} \ A`. The case j = 0 says |A| = |B|.
* "The sequence began with 64": 64 is 5-powerful and no positive n < 64 is.
-/

namespace OMA.S_oeis_a323610

/-- `n` is `k`-powerful: `{1, ..., n}` splits into two parts with equal sums of `j`-th
powers for every `j = 0, ..., k`. -/
def IsPowerful (k n : ℕ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧
    ∀ j : ℕ, j ≤ k → ∑ a ∈ A, a ^ j = ∑ b ∈ Finset.Icc 1 n \ A, b ^ j

theorem main : IsPowerful 5 64 ∧ ∀ n : ℕ, 0 < n → n < 64 → ¬ IsPowerful 5 n := by
  sorry

end OMA.S_oeis_a323610
