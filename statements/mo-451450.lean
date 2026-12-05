import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# When is a unitary group over a ring of integers dense?

Source: https://mathoverflow.net/questions/451450 (2023).
Credit: @yhay81

The question considers the integral unitary groups `SU_n(O_d)` of `n × n` matrices over the ring
of integers `O_d` of `ℚ(cos(2π/d))`, and asks for which `d` they are dense in `SU_n`. As context
it states: for `d = 1, 2` one has `O_d = ℤ` and `SU_n(O_d)` is finite.

Stated here: that context claim. A matrix with entries in `ℤ` is unitary exactly when
`A Aᵀ = 1` (the conjugate transpose of an integer matrix is its transpose), so `SU_n(ℤ)` is the
set of integer matrices with `A Aᵀ = 1` and `det A = 1`; the statement is that this set is
finite for every `n`.

Not stated here: the identification `O_1 = O_2 = ℤ`, the density question for other `d`, the
finite-or-dense dichotomy, the `d = 16` example, and the comment that every integral unitary
group is finite.
-/

namespace OMA.S_mo_451450

/-- `SU_n(ℤ)` is finite for every `n`. -/
theorem main :
    ∀ n : ℕ, {A : Matrix (Fin n) (Fin n) ℤ | A * A.transpose = 1 ∧ A.det = 1}.Finite := by
  sorry

end OMA.S_mo_451450
