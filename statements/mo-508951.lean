import Mathlib
/-! # A sufficient condition for homeomorphic boundaries
Source: https://mathoverflow.net/questions/508951
For dense interiors in complete Hausdorff uniform spaces, a homeomorphism
uniformly continuous in both directions induces a homeomorphism of their
complements. In particular this applies to the interiors of compact manifolds
with their compatible uniformities.
-/
namespace OMA.S_mo_508951
theorem main : ∀ {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    [CompleteSpace X] [CompleteSpace Y] [T2Space X] [T2Space Y]
    (U : Set X) (V : Set Y), Dense U → Dense V →
    ∀ (e : U ≃ₜ V), UniformContinuous e → UniformContinuous e.symm →
    Nonempty ((Uᶜ : Set X) ≃ₜ (Vᶜ : Set Y)) := by sorry
end OMA.S_mo_508951
