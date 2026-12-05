import Mathlib

/-!
A Chebyshev expansion evaluated at cos θ is exactly a cosine series in θ.
At equally spaced angles this turns sampling a nontrigonometric polynomial
basis into a discrete cosine transform, as suggested by the question.

Source: https://mathoverflow.net/questions/235894
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_235894

open Polynomial Polynomial.Chebyshev

theorem main : ∀ (n : ℕ) (a : ℕ → ℝ) (θ : ℝ),
    (∑ k ∈ Finset.range n, C (a k) * T ℝ (k : ℤ)).eval (Real.cos θ) =
      ∑ k ∈ Finset.range n, a k * Real.cos ((k : ℝ) * θ) := by sorry

end OMA.S_mo_235894