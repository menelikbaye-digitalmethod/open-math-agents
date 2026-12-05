import Mathlib
/-! # Accuracy of solutions of system of multivariable polynomials
Source: https://mathoverflow.net/questions/353294

The unconditional elimination premise is false. For the accuracy question, a
rigorous sufficient certificate is given: on a closed ball, if the residual
correction map preserves the ball and has Lipschitz constant q < 1, it has an
exact polynomial zero there, and residual/(1-q) bounds the forward error.
This is a conditional certification method, not a claim that all polynomial
systems satisfy these hypotheses.
-/
namespace OMA.S_mo_353294
abbrev P := MvPolynomial (Fin 2) ℝ
theorem main :
  (¬ (∀ (S : Finset P), (∃ a : Fin 2 → ℝ, ∀ f ∈ S, MvPolynomial.aeval a f = 0) →
    ∃ p : Polynomial ℝ, p ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : P) p ∈ Ideal.span (↑S : Set P))) ∧
  (∀ (n : ℕ) (F : Fin n → MvPolynomial (Fin n) ℝ)
    (c : Fin n → ℝ) (r : ℝ) (q : NNReal), 0 ≤ r → q < 1 →
    (∀ x ∈ Metric.closedBall c r,
      x - (fun i => MvPolynomial.eval x (F i)) ∈ Metric.closedBall c r) →
    (∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
      dist (x - (fun i => MvPolynomial.eval x (F i)))
        (y - (fun i => MvPolynomial.eval y (F i))) ≤ (q : ℝ) * dist x y) →
    ∃ z ∈ Metric.closedBall c r, (∀ i, MvPolynomial.eval z (F i) = 0) ∧
      ∀ x ∈ Metric.closedBall c r,
        dist x z ≤ ‖(fun i => MvPolynomial.eval x (F i))‖ / (1 - (q : ℝ))) := by sorry
end OMA.S_mo_353294
