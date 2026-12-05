import Mathlib

/-!
# Moving two generators of a simplicial cone to `e₁, e₂` by `GL(3, ℤ)`

Source: https://mathoverflow.net/questions/453712

Question (MathOverflow 453712). For the affine toric 3-fold of a simplicial cone `σ ⊆ ℝ³`, the asker
computed `G₀(X)` when the minimal generators of `σ` are `e₁, e₂, (0, b, c)` and asks whether the general
case reduces to this one: *is it always possible to construct a matrix `B ∈ GL(3, ℤ)` such that `B`
maps the first two minimal generators of a 3-dimensional simplicial cone `σ` to `e₁` and `e₂`?*
(Equivalently, the first two columns of `B⁻¹` are those generators.)

`main` states that the answer is yes.

Translation choices:
* A 3-dimensional simplicial cone in `ℝ³` with integral rays is given by its minimal generators
  `v 0, v 1, v 2 ∈ ℤ³`: three linearly independent (nonzero determinant) primitive integer vectors,
  primitive meaning that `v i = k • w` with `k ∈ ℤ`, `w ∈ ℤ³` forces `k = ±1`. Conversely any such
  triple is the set of minimal generators of the cone it spans.
* `GL(3, ℤ)` is the set of integer `3 × 3` matrices with unit determinant.
* The generators of a cone are not ordered, so "the first two" is read as "some two distinct
  generators"; this only weakens the requirement, hence strengthens the claim.
-/

namespace OMA.S_mo_453712

/-- `w ∈ ℤ³` is primitive: it is not a proper integer multiple of another integer vector. -/
def Primitive (w : Fin 3 → ℤ) : Prop :=
  ∀ (k : ℤ) (u : Fin 3 → ℤ), w = k • u → k = 1 ∨ k = -1

/-- For every simplicial cone with minimal generators `v 0, v 1, v 2`, some `B ∈ GL(3, ℤ)` maps two of
the generators to `e₁` and `e₂`. -/
theorem main : ∀ v : Fin 3 → Fin 3 → ℤ, (Matrix.of fun r c => v c r).det ≠ 0 → (∀ i, Primitive (v i)) →
    ∃ B : Matrix (Fin 3) (Fin 3) ℤ, IsUnit B.det ∧
      ∃ i j : Fin 3, i ≠ j ∧ Matrix.mulVec B (v i) = Pi.single 0 1 ∧ Matrix.mulVec B (v j) = Pi.single 1 1 := by
  sorry

end OMA.S_mo_453712
