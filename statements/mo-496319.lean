import Mathlib

/-!
# Uniform weights for a singleton union-closed family

Source: https://mathoverflow.net/questions/496319
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

When the family consists of one nonempty set S, put uniform weight
on S and zero weight outside it. The weighted sum of the scores
in the question is at least one.
-/

namespace OMA.S_mo_496319

noncomputable def score {I : Type*} [DecidableEq I] (S : Finset I) (x : I → ℝ) (i : I) : ℝ :=
  if i ∈ S then ∏ j ∈ S.erase i, x j else -(∏ j ∈ S, x j)

theorem main : ∀ {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (hS : S.Nonempty) (x : I → ℝ) (hx : ∀ i, 1 ≤ x i),
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, i ∈ S → w i = 1/(S.card:ℝ)) ∧
      (∀ i, i ∉ S → w i = 0) ∧ 1 ≤ ∑ i, w i*score S x i := by
  sorry

end OMA.S_mo_496319
