import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# The diagonal quotient in split type A

Source: https://mathoverflow.net/questions/404537

The question asks how Steinberg's greatest common divisor formula determines the
order of the diagonal quotient. In split type A, the quotient is the projective
general linear group modulo the image of the projective special linear group.
Its order in matrix size n over a field of q elements is gcd(n, q - 1).
-/

namespace OMA.S_mo_404537

open Matrix

theorem main : ∀ (n : ℕ) (F : Type) [Field F] [Fintype F], 0 < n →
    (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range.index =
      n.gcd (Fintype.card F - 1) := by
  sorry

end OMA.S_mo_404537
