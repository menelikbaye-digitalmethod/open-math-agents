import Mathlib
/-! # Lie algebra cohomology (opposite parity hypothesis, Q3)
https://mathoverflow.net/questions/150462
-/
namespace OMA.S_mo_150462
/-- An alternating bilinear map gives a map from the exterior square. The target is the first symmetric power, namely the adjoint module itself. -/
def Equivariant (L : Type*) [LieRing L] [LieAlgebra ℂ L] (F : L →ₗ[ℂ] L →ₗ[ℂ] L) : Prop :=
  ∀ z x y : L, ⁅z, F x y⁆ = F ⁅z,x⁆ y + F x ⁅z,y⁆
theorem main : ∀ (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.IsSimple ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra],
    2 ≤ Module.finrank ℂ H → ∃ F : L →ₗ[ℂ] L →ₗ[ℂ] L,
    (∀ x, F x x = 0) ∧ Equivariant L F ∧ F ≠ 0 := by sorry
end OMA.S_mo_150462
