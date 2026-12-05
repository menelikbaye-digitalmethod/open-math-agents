import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.Basic

/-!
# Centralizer of a dense subgroup in a maximal subgroup of a reductive group

Source: https://mathoverflow.net/questions/231938 (asked in February 2016).
Credit: @yhay81

The question asks for a reference for: if `G` is a (complex) reductive group and `K` a maximal
compact subgroup of `G`, then the centralizer of `K` in `G` (and that of any dense subgroup of
`K`) is the center of `G`. The comments sketch a proof (`K` is Zariski-dense in `G`).

Stated here: the case `G = GL_n(ℂ)`, `K = U(n)`, in matrix form: an `n × n` complex matrix
commutes with every unitary matrix if and only if it is a scalar matrix. (For an invertible
matrix, the scalar matrices with nonzero scalar are exactly the center of `GL_n(ℂ)`.)

Not stated here: the general reductive case, the dense subgroup `H`, and the reference request.
-/

namespace OMA.S_mo_231938

/-- A complex matrix commutes with all of `U(n)` iff it is a scalar matrix. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      (∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, A * U = U * A) ↔ ∃ c : ℂ, A = Matrix.scalar (Fin n) c := by
  sorry

end OMA.S_mo_231938
