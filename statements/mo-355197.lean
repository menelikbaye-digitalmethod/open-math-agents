import Mathlib

/-!
# Antisymmetric linear transformations of a Lie algebra

Source: https://mathoverflow.net/questions/355197
Credit: @zarnab222-dev

For a complex Lie algebra g the source defines the antisymmetric linear transformations
A(g) = {α ∈ gl(g) | [α(X),Y] + [X,α(Y)] = 0 for all X, Y ∈ g} and states:
it can be shown by direct calculation that A(g) = 0 for semisimple Lie algebras g.
This states the special case g = sl(2, ℂ) (Mathlib's sl of 2 × 2 complex matrices of trace zero, with the
commutator bracket): every ℂ-linear α : g → g with [α X, Y] + [X, α Y] = 0 for all X, Y is zero.
-/

namespace OMA.S_mo_355197

/-- α is an antisymmetric linear transformation of the Lie algebra L. -/
def IsAntisymmetric {L : Type*} [LieRing L] [LieAlgebra ℂ L] (α : L →ₗ[ℂ] L) : Prop :=
  ∀ X Y : L, ⁅α X, Y⁆ + ⁅X, α Y⁆ = 0

theorem main : ∀ α : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] LieAlgebra.SpecialLinear.sl (Fin 2) ℂ,
    IsAntisymmetric α → α = 0 := by
  sorry

end OMA.S_mo_355197
