import Mathlib

/-!
# The underlying linear determinant of an involution of the first kind

Source: https://mathoverflow.net/questions/447180

Using the two fixed-space dimensions from the question, an involution of
either type in degree 2r has ordinary linear determinant (−1)^r. Degree
divisible by four forces determinant 1, so the determinant gives no
additional obstruction to a tensor decomposition into even-degree
factors. Transpose on the degree-six split algebra has determinant −1.
-/

namespace OMA.S_mo_447180

open scoped Matrix

theorem main :
    (∀ {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (f : V →ₗ[K] V) (r : ℕ),
      Function.Involutive f →
      Module.finrank K V = (2 * r) ^ 2 →
      (Module.finrank K (Module.End.eigenspace f 1) = r * (2 * r - 1) ∨
        Module.finrank K (Module.End.eigenspace f 1) = r * (2 * r + 1)) →
      f.det = (-1 : K) ^ r ∧ (Even r → f.det = 1)) ∧
    (let t := (Matrix.transposeLinearEquiv (Fin 6) (Fin 6) ℚ ℚ).toLinearMap
     Function.Involutive t ∧ (∀ X Y, t (X * Y) = t Y * t X) ∧ t.det = -1) := by
  sorry

end OMA.S_mo_447180
