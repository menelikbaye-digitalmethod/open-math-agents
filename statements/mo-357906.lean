import Mathlib

/-!
# Right adjoint to evaluation at degree zero for cochain algebras

Source: https://mathoverflow.net/questions/357906
Credit: @marcusbuffett

Use the nonnegative cochain grading of the de Rham complex in the question.
The right adjoint places an algebra in degree zero with zero differential.
The hom-set universal property says that an algebra map on the degree-zero
part extends uniquely to a graded cochain map into this concentrated algebra.
Only the degree-raising property of the source differential is needed.
-/

namespace OMA.S_mo_357906

theorem main : ∀ (A B C : Type) [CommRing A] [Ring B] [Ring C]
    [Algebra A B] [Algebra A C] (pieces : ℕ → Submodule A B) [GradedAlgebra pieces]
    (d : B →ₗ[A] B),
    (∀ i x, x ∈ pieces i → d x ∈ pieces (i + 1)) →
    ∀ f : pieces 0 →ₐ[A] C,
    ∃! F : B →ₐ[A] C,
      (∀ x : pieces 0, F x = f x) ∧
      (∀ i > 0, ∀ x ∈ pieces i, F x = 0) ∧
      (∀ x : B, F (d x) = 0) := by sorry

end OMA.S_mo_357906
