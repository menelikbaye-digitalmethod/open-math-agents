import Mathlib

/-! # Duality argument for elliptic regularity
https://mathoverflow.net/questions/381048

Here `X` and `Y` model the Sobolev trial spaces at conjugate exponents,
with the boundary conditions imposed (and constants factored out in the
pure Neumann case). `T` and `S` are the two variational Laplacians.
Their pairing identity is the symmetry of the Dirichlet integral.
Surjectivity of the canonical map into the double dual is reflexivity.
-/
namespace OMA.S_mo_381048

open NormedSpace

theorem main :
    ∀ (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (T : X ≃L[ℝ] StrongDual ℝ Y) (S : Y →L[ℝ] StrongDual ℝ X),
      Function.Surjective (inclusionInDoubleDual ℝ Y) →
      (∀ x y, T x y = S y x) →
      ∃ U : Y ≃L[ℝ] StrongDual ℝ X, U.toContinuousLinearMap = S := by
  sorry

end OMA.S_mo_381048
