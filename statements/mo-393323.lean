import Mathlib

/-!
# Hamel basis with all coordinate functionals discontinuous

Source: https://mathoverflow.net/questions/393323
Credit: @faddat

The question: If X is an infinite dimensional (separable) Banach space, can one find a Hamel
basis (x_alpha)_{alpha in Lambda} such that all coordinate functionals
x_alpha^*(x_beta) = delta_{alpha,beta} are discontinuous?

The statement below is the affirmative answer to this first (main) question, for every infinite
dimensional real Banach space, separable or not. (The question continues with a follow-up,
introduced by the words More generally (or is it equivalent?), about density of the spans of
cofinite subfamilies; that follow-up is not formalised here.)

Formalisation choices.
* A Banach space is a complete real normed space `X`; infinite dimensional is
  `¬ FiniteDimensional ℝ X`.
* A Hamel basis is an algebraic basis of the vector space. It is given as a subset `s` of `X`
  together with a `Module.Basis s ℝ X` whose vectors are the elements of `s` themselves
  (`b i = i`), i.e. `s` is linearly independent and spans `X` algebraically.
* `b.coord i : X →ₗ[ℝ] ℝ` is the coordinate functional of the basis vector `i` (it sends a
  vector to its coefficient at `i`, so it maps `b j` to `1` if `j = i` and to `0` otherwise);
  discontinuous is `¬ Continuous`.
-/

namespace OMA.S_mo_393323

/-- Infinite dimensional Banach spaces have Hamel bases with all coordinates discontinuous. -/
theorem main : ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    ¬ FiniteDimensional ℝ X →
    ∃ (s : Set X) (b : Module.Basis s ℝ X), (∀ i : s, b i = (i : X)) ∧
      ∀ i : s, ¬ Continuous (b.coord i) := by
  sorry

end OMA.S_mo_393323
