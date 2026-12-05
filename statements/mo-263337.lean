import Mathlib

/-!
# First isomorphism theorem for maps between Hilbert modules?

Source: https://mathoverflow.net/questions/263337

Equip the quotient by the kernel with the inner product pulled back from the
Hilbert-module range. The induced module equivalence is then a surjective
isometry, and its domain is complete for that inner product.
-/

namespace OMA.S_mo_263337

open scoped ComplexOrder InnerProductSpace

theorem main : ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
    [Module C(X, ℂ) H] [Module C(X, ℂ) K] [Module ℂ H] [Module ℂ K]
    [CStarModule C(X, ℂ) H] [CStarModule C(X, ℂ) K] [CompleteSpace H] [CompleteSpace K]
    (T : H →ₗ[C(X, ℂ)] K) (_hT : ∃ C : ℝ, ∀ x, ‖T x‖ ≤ C * ‖x‖)
    [Module ℂ (LinearMap.range T)] [IsScalarTower ℂ C(X, ℂ) (LinearMap.range T)]
    [CStarModule C(X, ℂ) (LinearMap.range T)] [CompleteSpace (LinearMap.range T)],
    ∃ (e : (H ⧸ LinearMap.ker T) ≃ₗ[C(X, ℂ)] LinearMap.range T)
      (n : NormedAddCommGroup (H ⧸ LinearMap.ker T)),
      letI := n
      letI : Module ℂ (H ⧸ LinearMap.ker T) :=
        Module.compHom _ (algebraMap ℂ C(X, ℂ))
      ∃ innerStructure : CStarModule C(X, ℂ) (H ⧸ LinearMap.ker T),
        letI := innerStructure
        (∀ x : H, (e (Submodule.Quotient.mk x) : K) = T x) ∧
        (∀ x y, ⟪x, y⟫_C(X, ℂ) = ⟪e x, e y⟫_C(X, ℂ)) ∧
        Isometry e ∧ @CompleteSpace _ n.toPseudoMetricSpace.toPseudoEMetricSpace.toUniformSpace := by
  sorry

end OMA.S_mo_263337
