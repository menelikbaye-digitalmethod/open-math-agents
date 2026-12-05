import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Matrix.Basic

/-!
# efficient numerical algorithm for matrix determinant

Source: https://mathoverflow.net/questions/443809
Credit: @yhay81

The question proposes computing `det A` from
`det A = exp(-∑_{n ≥ 1} Tr((I - A)^n)/n)`. Asked whether the series converges, the asker
replies in a comment: "for the purposes of computing `det A` one can assume `|λ| < 1` for all
eigenvalues `λ` of `A` (rescaling the result is easy, ...)". The next comment (fedja) points out
that it is `I - λA` whose eigenvalues matter, and asks which scalar would work when the
eigenvalues of `A` are `±1` and `±i`; the asker then withdraws the remark ("oops, sorry, OK,
I worked with psd matrices too much...").

Stated here: the remark in the sense the formula needs it, as the asker's claim that is then
withdrawn: every invertible complex square matrix `A` can be rescaled, `A ↦ cA` with a scalar
`c` (rescaling the determinant by `cⁿ`), so that every eigenvalue of `I - cA` has absolute
value `< 1`. The eigenvalues of a complex matrix `M` form its spectrum `spectrum ℂ M`.

Not stated here: the question about efficient algorithms, and the remark that the trick works
for positive semidefinite matrices.
-/

namespace OMA.S_mo_443809

/-- Every invertible complex matrix has a scalar multiple `cA` with all eigenvalues of `I - cA`
in the open unit disk. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), IsUnit A →
      ∃ c : ℂ, ∀ μ ∈ spectrum ℂ (1 - c • A), ‖μ‖ < 1 := by
  sorry

end OMA.S_mo_443809
