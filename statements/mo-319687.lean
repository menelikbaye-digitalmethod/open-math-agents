import Mathlib

/-!
# How many partition values are prime?

Source: https://mathoverflow.net/questions/319687
Credit: @journeyseeker29-dotcom

Let `p(n)` be the partition function and `P(N)` the number of `1 ≤ n ≤ N` with `p(n)` prime. The
question asks for heuristics on the growth of `P(N)`. The asker's crude prime-number-theorem guess is
`P(N) ≈ ∑_{n ≤ N} 1 / ln p(n)`, and computations up to `N ≈ 5000` show the true count to be a stable
fraction (about 75%-90%) of that guess.

Reading choice: the question asks for heuristics, not a stated conjecture, so we state the precise
growth conjecture these heuristics and data support. By Hardy-Ramanujan, `ln p(n) ~ π √(2n/3)`, so the
guess is of exact order `√N`, and the observed stable ratio leaves the order unchanged: we conjecture
`P(N) = Θ(√N)`, i.e. there are constants `0 < c ≤ C` with `c √N ≤ P(N) ≤ C √N` for all large `N`.
This in particular contains the standard open conjecture that `p(n)` is prime for infinitely many `n`.

Conventions: `p(n)` is the number of partitions of `n` (`Fintype.card (Nat.Partition n)`).
-/

namespace OMA.S_mo_319687

/-- The partition function. -/
noncomputable def partitionCount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- `P(N)`: the number of `1 ≤ n ≤ N` with `p(n)` prime. -/
noncomputable def primePartitionCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => (partitionCount n).Prime)).card

/-- Conjecture: `P(N) = Θ(√N)`. -/
theorem main : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    c * Real.sqrt N ≤ (primePartitionCount N : ℝ) ∧ (primePartitionCount N : ℝ) ≤ C * Real.sqrt N := by
  sorry

end OMA.S_mo_319687
