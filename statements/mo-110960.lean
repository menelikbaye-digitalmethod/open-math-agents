import Mathlib

namespace OMA.S_mo_110960

/-- A uniform bound δ on the difference of two bivariate distribution
functions gives a 4δ bound on the difference of their half-open rectangle
probabilities, using the four-corner inclusion-exclusion formula. This is
an intermediate reduction and does not itself estimate δ using
characteristic functions.

Source: https://mathoverflow.net/questions/110960
Formalization: The four-corner algebraic estimate for arbitrary functions. -/
theorem main : ∀ (F G : ℝ → ℝ → ℝ) (δ : ℝ),
    (∀ x y, |F x y-G x y| ≤ δ) →
    ∀ a b c d : ℝ,
      |(F b d-F a d-F b c+F a c)-(G b d-G a d-G b c+G a c)| ≤ 4*δ := by
  sorry

end OMA.S_mo_110960