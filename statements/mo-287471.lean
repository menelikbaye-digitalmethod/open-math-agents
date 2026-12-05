import Mathlib

/-!
# Diagonalization of Hermitian Matrix Polynomials

Source: https://mathoverflow.net/questions/287471
Credit: @pankajarm

What is stated: the question asks, for an n x n matrix polynomial A (Hermitian on the real axis)
and a diagonal matrix polynomial D, whether the easy necessary condition (at every real point the
numbers of positive and of negative eigenvalues of D are at least those of A) is also sufficient
for a factorisation A = U D U^*, with U an n x n matrix of polynomials. The answer is no, in
every size n >= 1: there are A and D = diagonal d such that A(t) and D(t) are both positive
definite at every real t (so both have exactly n positive and 0 negative eigenvalues there, and
the necessary condition holds with equality), and yet no polynomial matrix U gives
A = U D U^*.
Reading choices: polynomials have complex coefficients (Polynomial ℂ). U^* is the transpose of U
with all coefficients conjugated, so that on the real axis U^*(t) is the conjugate transpose of
U(t) (the usual para-Hermitian star for matrix polynomials). Evaluation at a real t is entrywise
Polynomial.eval at (t : ℂ). The eigenvalue-count condition is recorded in the stronger form
that A(t) and D(t) are positive definite for every real t, which also contains the hypothesis
that A is Hermitian on the real axis. Positive definiteness of complex matrices is Mathlib's
Matrix.PosDef for the usual partial order on ℂ (scope ComplexOrder).
Asks left out: the request for a necessary and sufficient condition for the factorisation.
How it is settled: refuted by A = 1 and D = (X^2 + 1) 1; taking determinants in A = U D U^*
would make (X^2 + 1)^n a unit of the polynomial ring. In the proof file.
-/

namespace OMA.S_mo_287471

open Polynomial ComplexOrder

theorem main : ∀ n : ℕ, 0 < n →
    ∃ (A : Matrix (Fin n) (Fin n) ℂ[X]) (d : Fin n → ℂ[X]),
      (∀ t : ℝ, (A.map (Polynomial.eval (t : ℂ))).PosDef) ∧
      (∀ t : ℝ, ((Matrix.diagonal d).map (Polynomial.eval (t : ℂ))).PosDef) ∧
      ¬ ∃ U : Matrix (Fin n) (Fin n) ℂ[X],
        A = U * Matrix.diagonal d *
          (U.map (Polynomial.map (starRingEnd ℂ))).transpose := by sorry

end OMA.S_mo_287471
