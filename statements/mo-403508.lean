import Mathlib
/-! # Koszul differential of the complex of exterior forms
https://mathoverflow.net/questions/403508
-/
namespace OMA.S_mo_403508
/-- On one subalgebra input and a tuple from the complementary subalgebra,
only mixed brackets contribute to the scalar Koszul differential. The
wedge with the trace character evaluates to trace times the top form. -/
theorem main : ∀ (G K R : Type) [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]
    [LieRing K] [LieAlgebra ℝ K] [FiniteDimensional ℝ K]
    [LieRing R] [LieAlgebra ℝ R] [FiniteDimensional ℝ R]
    (a : K →ₗ⁅ℝ⁆ G) (b : R →ₗ⁅ℝ⁆ G) (e : G ≃ₗ[ℝ] K × R),
    (∀ k, e (a k) = (k,0)) → (∀ r, e (b r) = (0,r)) →
    ∀ (n : ℕ), Module.finrank ℝ R = n → ∀ (v : R [⋀^Fin n]→ₗ[ℝ] ℝ) (k : K) (x : Fin n → R),
    -(∑ j, v (Function.update x j (e ⁅a k,b (x j)⁆).2)) =
      -(LinearMap.trace ℝ K (LieAlgebra.ad ℝ K k)) * v x := by sorry
end OMA.S_mo_403508
