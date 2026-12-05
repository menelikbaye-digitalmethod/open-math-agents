import Mathlib
/-! # Analogue of a ring extension splitting in the Kummer case
https://mathoverflow.net/questions/29156

Write R,K,E for R',K',L'. A sufficient Galois condition is that the fixed field of the chosen automorphism is K (e.g. a cyclic extension with generator σ). For every occurring eigenvalue the integral contraction has generic rank one. -/
namespace OMA.S_mo_29156
theorem main : ∀ (R K E : Type*) [CommRing R] [IsDomain R] [Field K] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
    [FiniteDimensional K E] (σ : E ≃ₐ[K] E) (lam : K),
    (∀ z : E, σ z = z → ∃ c : K, algebraMap K E c = z) →
    (∃ v : E, v ≠ 0 ∧ σ v = lam • v) →
    Module.finrank K (Submodule.span K {x : E | IsIntegral R x ∧ σ x = lam • x}) = 1 := by sorry
end OMA.S_mo_29156
