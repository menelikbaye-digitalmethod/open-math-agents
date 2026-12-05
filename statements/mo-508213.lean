import Mathlib

/-!
# Orderings with vanishing alternating sum and positive partial alternating sums

Source: https://mathoverflow.net/questions/508213
Credit: @yhay81

Given a multiset `A` of `n` positive integers, the question asks for the complexity of
deciding whether there is an ordering `a₁, …, aₙ` of `A` with

* `∑_{j=1}^{n} (-1)^j a_j = 0`, and
* `∑_{j=1}^{k} (-1)^{k-j} a_j > 0` for `k = 1, …, n - 1`.

Its Remark 2 observes that, unlike for the related partition problem, a partition into two
halves of equal sum is not enough: in a valid ordering a `1` can only stand at the beginning or
at the end, so `A` contains at most two `1`s, and `A = {1, 1, 1, 1, 2, 2}` has no valid ordering
although it has such a partition.

Remark 2 is stated here: in every valid ordering of positive integers, an entry equal to `1`
is the first or the last one; and no ordering of `{1, 1, 1, 1, 2, 2}` is valid. Orderings are
lists, and `l.getD (j - 1) 0` is the `j`-th entry `a_j`.

Not stated here: the complexity question (P or NP-complete), which is what the question asks.
-/

namespace OMA.S_mo_508213

/-- `∑_{j=1}^{k} (-1)^{k-j} a_j` for the ordering `l`. -/
def partialAlt (l : List ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 k, (-1) ^ (k - j) * l.getD (j - 1) 0

/-- The two conditions of the question for the ordering `l = [a₁, …, aₙ]`. -/
def Valid (l : List ℤ) : Prop :=
  (∑ j ∈ Finset.Icc 1 l.length, (-1) ^ j * l.getD (j - 1) 0) = 0 ∧
    ∀ k, 1 ≤ k → k ≤ l.length - 1 → 0 < partialAlt l k

/-- Remark 2: a `1` can only be the first or the last entry of a valid ordering, and
`{1, 1, 1, 1, 2, 2}` has no valid ordering. -/
theorem main :
    (∀ l : List ℤ, (∀ x ∈ l, 0 < x) → Valid l →
      ∀ i, i < l.length → l.getD i 0 = 1 → i = 0 ∨ i = l.length - 1) ∧
    ¬ ∃ l : List ℤ, l.Perm [1, 1, 1, 1, 2, 2] ∧ Valid l := by
  sorry

end OMA.S_mo_508213
