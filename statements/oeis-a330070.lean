import Mathlib

/-!
# OEIS A330070: greedy sequence avoiding subset sums and multiples of earlier terms

Source: https://oeis.org/A330070
Credit: Sudharsan Rajendiran

A330070(n) (offset 1) is the smallest integer `k > 1` that is neither a sum of distinct earlier terms
nor a multiple of any earlier term; it begins 2, 3, 7, 11, 17, 25, 59, 67, 185, ... J. Stauduhar
conjectured (Nov 30 2019) that every composite term `k > 25` has either two or six nontrivial divisors
(divisors `d` with `1 < d < k`), i.e. exactly 4 or 8 divisors in total.

Conventions: the sequence is given by the hypothesis `IsSeq a` (indices from 1; `a 0` is unused), which
says that for every `n ≥ 1`, `a n` is the least element of the set of `k > 1` such that `k` is not
`∑ i ∈ s, a i` for any `s ⊆ {1, ..., n-1}` and no `a i` with `1 ≤ i ≤ n-1` divides `k`. This set is
always nonempty (for instance `m * P + 1` with `P` the product of the earlier terms and `m` large), so
`IsSeq` determines the terms `a n`, `n ≥ 1`, uniquely by strong induction. Composite `k > 25` is
written as `25 < a n ∧ ¬ (a n).Prime`.
-/

namespace OMA.S_oeis_a330070

/-- The set of admissible values for the `n`-th term, given the earlier terms `a 1, ..., a (n-1)`. -/
def Admissible (a : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {k | 1 < k ∧ (∀ s ⊆ Finset.Icc 1 (n - 1), k ≠ ∑ i ∈ s, a i) ∧
    ∀ i ∈ Finset.Icc 1 (n - 1), ¬ a i ∣ k}

/-- `a` is A330070: each term `a n`, `n ≥ 1`, is the least admissible value. -/
def IsSeq (a : ℕ → ℕ) : Prop :=
  ∀ n, 1 ≤ n → IsLeast (Admissible a n) (a n)

theorem main : ∀ a : ℕ → ℕ, IsSeq a → ∀ n, 1 ≤ n → 25 < a n → ¬ (a n).Prime →
    (a n).divisors.card = 4 ∨ (a n).divisors.card = 8 := by
  sorry

end OMA.S_oeis_a330070
