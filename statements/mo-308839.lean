import Mathlib

/-!
# Partition of 4-tuples

Source: https://mathoverflow.net/questions/308839
Credit: @jarrettbranch

The question: *Some 4-tuples of positive real numbers (a_1,b_1,c_1,d_1),...,(a_n,b_n,c_n,d_n) are
given, with all a_i,b_i,c_i,d_i ≤ 1. Can we always partition {1,2,...,n} into two subsets X,Y so
that 1 + Σ_X a_i ≥ Σ_Y a_i and 1 + Σ_X b_i ≥ Σ_Y b_i and Σ_X c_i ≤ 1 + Σ_Y c_i and
Σ_X d_i ≤ 1 + Σ_Y d_i?* It adds that the partition is possible with the `1`s replaced by `3`s, and
asks for the best value between 1 and 3.

Conventions:
* The tuples are indexed by `Fin n`. A partition into `X, Y` is given by `X` (a `Finset`), with `Y`
  its complement; either part may be empty.
* `main` states the affirmative answer to the question as asked (with the constant `1`).
-/

namespace OMA.S_mo_308839

/-- The question of mo-308839, in the affirmative: the partition always exists with constant 1. -/
theorem main : ∀ (n : ℕ) (a b c d : Fin n → ℝ),
    (∀ i, 0 < a i ∧ a i ≤ 1) → (∀ i, 0 < b i ∧ b i ≤ 1) →
    (∀ i, 0 < c i ∧ c i ≤ 1) → (∀ i, 0 < d i ∧ d i ≤ 1) →
    ∃ X : Finset (Fin n),
      ∑ i ∈ Xᶜ, a i ≤ 1 + ∑ i ∈ X, a i ∧ ∑ i ∈ Xᶜ, b i ≤ 1 + ∑ i ∈ X, b i ∧
      ∑ i ∈ X, c i ≤ 1 + ∑ i ∈ Xᶜ, c i ∧ ∑ i ∈ X, d i ≤ 1 + ∑ i ∈ Xᶜ, d i := by
  sorry

end OMA.S_mo_308839
