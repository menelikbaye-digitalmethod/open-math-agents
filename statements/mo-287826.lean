import Mathlib

/-!
# Multivariate solution to Lambert W / product-log function

Source: https://mathoverflow.net/questions/287826
Credit: @pankajarm

What is stated: for real vectors a, b, theta in R^n and an invertible real n x n matrix C, a vector
x solves the system a - b * exp(theta^T x) - C x = 0 if and only if
x = C^(-1) (a - exp(alpha - w) b) for some real w with w * exp(w) = beta * exp(alpha), where
alpha = theta^T C^(-1) a and beta = theta^T C^(-1) b. In other words w is a real value of the
Lambert W (product-log) function at beta * exp(alpha), and the solutions are exactly
x = C^(-1) (a - exp(alpha - W(beta exp(alpha))) b). For n = 1 this is the formula of the question,
x = a/c - W(b theta exp(a theta / c) / c) / theta, since theta x = alpha - W(beta exp(alpha)).
Reading choices: Mathlib has no Lambert W function, so the relation w = W(z) is expressed by its defining
equation w * exp(w) = z, with w ranging over all real solutions (all real branches); the statement
is an if and only if, so it gives every real solution x. C is assumed invertible (the question
offers C diagonal; the scalar formula already needs c nonzero), written as IsUnit C.det.
theta^T x is the dot product, C x is Matrix.mulVec.
Asks left out: singular C is not treated.
How it is settled: proved in the proof file; taking the dot product with theta reduces the system
to the scalar equation s = alpha - beta * exp(s) for s = theta^T x, which is of Lambert type.
-/

namespace OMA.S_mo_287826

theorem main : ∀ (n : ℕ) (a b θ : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ), IsUnit C.det →
    ∀ x : Fin n → ℝ,
      (a - Real.exp (θ ⬝ᵥ x) • b - C.mulVec x = 0 ↔
        ∃ w : ℝ, w * Real.exp w = (θ ⬝ᵥ C⁻¹.mulVec b) * Real.exp (θ ⬝ᵥ C⁻¹.mulVec a) ∧
          x = C⁻¹.mulVec (a - Real.exp (θ ⬝ᵥ C⁻¹.mulVec a - w) • b)) := by sorry

end OMA.S_mo_287826
