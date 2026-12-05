import Mathlib

/-!
# Monge–Ampère equation with polynomials

Source: https://mathoverflow.net/questions/433201 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: let `P` be a real polynomial of `n` variables. Does the Monge–Ampère equation
`det D^2 Q = P` always have a (global) real polynomial solution `Q`? (The asker cites a paper of
Aminov for `n = 2` and is uncertain about higher dimensions. The question has no answer on the
source page.)

`main` states the affirmative answer for every `n >= 1`; a disproof would answer no.

Formalization notes.
* Polynomials in `n` variables are `MvPolynomial (Fin n) ℝ`. `D^2 Q` is the Hessian matrix of
  second partial derivatives, with entries `pderiv i (pderiv j Q)`, and its determinant is taken
  in the polynomial ring.
* `n >= 1`: for `n = 0` the Hessian is the empty matrix, whose determinant is 1.
-/

namespace OMA.S_mo_433201

/-- The Hessian matrix of a polynomial `Q` in `n` variables. -/
noncomputable def hessian {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
  Matrix.of fun i j => MvPolynomial.pderiv i (MvPolynomial.pderiv j Q)

/-- Every real polynomial `P` in `n ≥ 1` variables is `det D²Q` for some real polynomial `Q`. -/
theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ P : MvPolynomial (Fin n) ℝ,
    ∃ Q : MvPolynomial (Fin n) ℝ, (hessian Q).det = P := by
  sorry

end OMA.S_mo_433201
