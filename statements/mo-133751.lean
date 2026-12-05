import Mathlib

/-!
# minimize a cost function with matrix traces

Source: https://mathoverflow.net/questions/133751
Credit: @faddat

The question: I have a cost function of the form `F(X) = tr(X'AX) + tr(X'B)`, subject to `X'X = I`.
`X` is an `m × n` matrix (`m > n`) with orthonormal columns, `A` is symmetric `m × m`, not
necessarily positive definite, `B` is of size `m × n`. First question asked: Is global minimum for
this problem guaranteed?

This file formalises that first question, in the affirmative: for all `m > n`, every real symmetric
`m × m` matrix `A` and every real `m × n` matrix `B`, the function `F` attains a global minimum on
the constraint set `{X : X'X = I}`, i.e. there is a feasible `X` with `F(X) ≤ F(Y)` for every
feasible `Y`.

Formalisation choices. Matrices are real (the prime in the question is the transpose `ᵀ`), indexed
by `Fin m` and `Fin n`; `I` is the `n × n` identity matrix `1`; `tr` is `Matrix.trace`. The
hypotheses `m > n` and `A` symmetric are kept exactly as in the question.
-/

namespace OMA.S_mo_133751

/-- `tr(XᵀAX) + tr(XᵀB)` attains a global minimum over the matrices with `XᵀX = 1`. -/
theorem main : ∀ (m n : ℕ), n < m →
    ∀ (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ), A.IsSymm →
    ∃ X : Matrix (Fin m) (Fin n) ℝ, X.transpose * X = 1 ∧
      ∀ Y : Matrix (Fin m) (Fin n) ℝ, Y.transpose * Y = 1 →
        (X.transpose * A * X).trace + (X.transpose * B).trace ≤
          (Y.transpose * A * Y).trace + (Y.transpose * B).trace := by
  sorry

end OMA.S_mo_133751
