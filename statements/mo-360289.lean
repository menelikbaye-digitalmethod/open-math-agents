import Mathlib

/-!
# Determinant of a product of 2x2 companion-type matrices

Source: https://mathoverflow.net/questions/360289
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question considers products `A_1 A_2 ... A_n` of matrices
`A_i = [[lam + alpha_i, -beta_i], [1, 0]]` with `Re lam <= 0`, `Im lam >= 0`,
`alpha_i >= 0` and `beta_i >= 0` (real), and states that "it is easy to check that the
determinant of the product obeys `det (prod A_i) = prod beta_i`".

What is formalized: exactly this stated determinant identity, for an arbitrary finite list
of parameter pairs `(alpha_i, beta_i)` of nonnegative reals and a complex `lam` in the stated
quadrant, with the product taken in list order over `Matrix (Fin 2) (Fin 2) ℂ`.
What is NOT formalized: the actual question (bounds on the trace or eigenvalues of the product).
-/

namespace OMA.S_mo_360289

/-- The matrix `A_i = [[lam + alpha, -beta], [1, 0]]` from the question. -/
def Amat (lam : ℂ) (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![lam + (α : ℂ), -(β : ℂ); 1, 0]

theorem main : ∀ (lam : ℂ), lam.re ≤ 0 → 0 ≤ lam.im →
    ∀ l : List (ℝ × ℝ), (∀ p ∈ l, 0 ≤ p.1 ∧ 0 ≤ p.2) →
      ((l.map fun p => Amat lam p.1 p.2).prod).det = (l.map fun p => (p.2 : ℂ)).prod := by
  sorry

end OMA.S_mo_360289
