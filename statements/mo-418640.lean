import Mathlib

/-!
# What is the rank sequence when you taking the smallest number that is no less than the average repeatedly?

Source: https://mathoverflow.net/questions/418640
Credit: @Aryan-Poonacha

The question asks: But I wonder whether it is the sufficient condition. That is,
given such σ, could we construct the numbers a₁,…,aₙ?
There are no other asks. Positions and ranks start at zero in this formulation.
There was no accepted answer on 2026-11-29 UTC. The answer and construction here
were obtained independently of the source, by this submission.
-/

namespace OMA.S_mo_418640

open scoped BigOperators

theorem main : ∀ (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))),
    (∀ i j k : Fin (m + 1), i < j → j < k → ¬ (σ i < σ k ∧ σ k < σ j))
    → σ (Fin.last m) = 0 →
    ∃ a : Fin (m + 1) → ℝ, StrictMono a ∧
      ∀ i : Fin (m + 1),
        let remaining := Finset.Ici i
        let avg := (∑ j ∈ remaining, a (σ j)) / (remaining.card : ℝ)
        avg ≤ a (σ i) ∧ ∀ j ∈ remaining, avg ≤ a (σ j) → a (σ i) ≤ a (σ j) := by
  sorry

end OMA.S_mo_418640
