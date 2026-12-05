import Mathlib

/-!
# Stability of a quotient of complex products

Source: https://mathoverflow.net/questions/386288
Credit: @marcusbuffett

The two products have factors with moduli at least c, and each vector of
perturbations has Euclidean norm at most d < c. The question asks for a bound
on the change in the quotient as a function of the perturbation norms and the
number of factors. The theorem gives a finite perturbation bound, proportional
to the modulus of the original quotient.

We read the perturbed denominator factor as bⱼ + γⱼ, following the intended
perturbation of b and the formula in the discussion.
-/

open scoped BigOperators

namespace OMA.S_mo_386288

theorem main : ∀ (n : ℕ) (c d : ℝ) (a b : Fin n → ℂ) (δ γ : EuclideanSpace ℂ (Fin n)),
    0 < d → d < c → (∀ j, c ≤ ‖a j‖) → (∀ j, c ≤ ‖b j‖) →
    ‖δ‖ ≤ d → ‖γ‖ ≤ d →
    (∏ j, (b j + γ j)) ≠ 0 ∧
    ‖(∏ j, (a j + δ j)) / (∏ j, (b j + γ j)) -
      (∏ j, a j) / (∏ j, b j)‖ ≤
    ‖(∏ j, a j) / (∏ j, b j)‖ * ((1 + (‖δ‖ + ‖γ‖) / (c - d)) ^ n - 1) := by
  sorry

end OMA.S_mo_386288
