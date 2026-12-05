import Mathlib

/-!
# Laplace Transform: Are there theorems similar to the Bernstein Theorem?

Source: https://mathoverflow.net/questions/82391
Credit: @yhay81

The question opens with a version of Bernstein's theorem: "if a function is completely
monotonic, then it is the Laplace transform of an `L¹`-function". A comment on the question
points out that Bernstein's theorem only gives the Laplace transform of a finite measure on
`(0, ∞)`, not necessarily of a function (`e^{-x}` is the Laplace transform of a point mass),
and the asker agrees. The claim as the question states it is formalized here: every completely
monotonic function `f` on `(0, ∞)` (smooth there, with `(-1)^n f^{(n)}(x) ≥ 0` for all `n`
and all `x > 0`) is of the form `f(x) = ∫_0^∞ e^{-xt} g(t) dt` for some `g ∈ L¹(0, ∞)`.

Not stated here: the actual request for theorems characterizing Laplace transforms of locally
bounded or locally `Lᵖ` functions, which is open-ended.
-/

namespace OMA.S_mo_82391

theorem main :
    ∀ f : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioi 0) →
      (∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1) ^ n * iteratedDeriv n f x) →
        ∃ g : ℝ → ℝ, MeasureTheory.IntegrableOn g (Set.Ioi 0) ∧
          ∀ x : ℝ, 0 < x → f x = ∫ t in Set.Ioi 0, Real.exp (-(x * t)) * g t := by
  sorry

end OMA.S_mo_82391
