import Mathlib

/-!
# Permutations which change the value of a convergent series

Source: https://mathoverflow.net/questions/452771
Credit: @journeyseeker29-dotcom

For a permutation `σ` of `ℕ`, when is there a convergent series `∑ aₙ` of reals such that the
rearranged series `∑ a_{σ(n)}` also converges, but to a different value?

The asker proves a necessary condition: there must NOT exist an increasing filtration of `ℕ` by sets
`S_i = A^i_1 ∪ ... ∪ A^i_{m_i}` (unions of intervals of consecutive integers) with
`σ(S_i) = B^i_1 ∪ ... ∪ B^i_{n_i}` (again unions of intervals) and with `m_i`, `n_i` bounded.
The question is whether this condition is also sufficient. We state the positive answer.

Conventions and reading choices:
* A permutation of `ℕ` is an `Equiv.Perm ℕ`; indices start at `0`.
* An interval is a set of consecutive integers `{l, l+1, ..., r}` (`Set.Icc l r`); the intervals in
  the source are finite, since sums over them are taken. The empty union (`m = 0`) is allowed.
* "Bounded" means one bound `K` for all `m_i` and `n_i`; "increasing filtration of `ℕ`" means
  `S_i ⊆ S_{i+1}` and `⋃ S_i = ℕ`.
* A series converges to `s` when its partial sums `∑_{i<n}` tend to `s`.
-/

namespace OMA.S_mo_452771

/-- `S` is a union of at most `K` intervals of consecutive natural numbers. -/
def IsUnionOfIntervals (K : ℕ) (S : Set ℕ) : Prop :=
  ∃ m ≤ K, ∃ l r : Fin m → ℕ, S = ⋃ j, Set.Icc (l j) (r j)

/-- The asker's interval-filtration condition (whose absence is necessary for `σ` to change the
value of some convergent series). -/
def IntervalCondition (σ : Equiv.Perm ℕ) : Prop :=
  ∃ K : ℕ, ∃ S : ℕ → Set ℕ, Monotone S ∧ (⋃ i, S i) = Set.univ ∧
    ∀ i, IsUnionOfIntervals K (S i) ∧ IsUnionOfIntervals K (σ '' S i)

/-- The series `∑ a n` converges to `s`. -/
def SeriesTendsTo (a : ℕ → ℝ) (s : ℝ) : Prop :=
  Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds s)

/-- Sufficiency: if the interval condition fails for `σ`, then some convergent series has a
convergent rearrangement by `σ` with a different sum. -/
theorem main : ∀ σ : Equiv.Perm ℕ, ¬ IntervalCondition σ →
    ∃ (a : ℕ → ℝ) (s t : ℝ), SeriesTendsTo a s ∧ SeriesTendsTo (fun n => a (σ n)) t ∧ s ≠ t := by
  sorry

end OMA.S_mo_452771
