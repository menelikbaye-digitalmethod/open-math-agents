import Mathlib

/-!
# Do there exist strictly contracting eikonal functions on R^n?

Source: https://mathoverflow.net/questions/483107
Credit: @chalu72

The question (posed by Nate River): a function `f : ℝⁿ → ℝ` is said to be a strict contraction if
`|f(x) - f(y)| < |x - y|` for all `x ≠ y`. A function `f` is said to be eikonal if it is
differentiable everywhere, and `|∇f| = 1` almost everywhere. Let `n ≥ 2`. Do there exist eikonal
strict contractions on `ℝⁿ`?

`main` is the affirmative answer, for every `n ≥ 2`.

Reading of the source: `ℝⁿ` carries the Euclidean norm and Lebesgue measure, and `|∇f|` is the norm
of the Fréchet derivative of `f`, which equals the Euclidean norm of the gradient.

The only answer on the page (Pietro Majer, 2025) shows that the answer is no under the stronger
assumption `|∇f| = 1` everywhere; the question with `|∇f| = 1` almost everywhere is left open
there.
-/

namespace OMA.S_mo_483107

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
        Differentiable ℝ f ∧
        (∀ᵐ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ f x‖ = 1) ∧
        ∀ x y : EuclideanSpace ℝ (Fin n), x ≠ y → |f x - f y| < dist x y := by
  sorry

end OMA.S_mo_483107
