import Mathlib
/-! # When are Hamiltonian symplectomorphisms in the derived subgroup?
https://mathoverflow.net/questions/488863

Cartan calculation in the Lie algebra of fields V acting on functions A. Test on representatives of a basis of the abelianization. -/
namespace OMA.S_mo_488863
variable {G V A : Type*} [LieRing G] [LieAlgebra ℝ G] [LieRing V] [LieAlgebra ℝ V] [AddCommGroup A] [Module ℝ A]
abbrev derived (G : Type*) [LieRing G] [LieAlgebra ℝ G] := (LieAlgebra.derivedSeries ℝ G 1).toSubmodule
noncomputable def differential (D : V →ₗ[ℝ] A →ₗ[ℝ] A) : A →ₗ[ℝ] V →ₗ[ℝ] A := D.flip
noncomputable def classes (D : V →ₗ[ℝ] A →ₗ[ℝ] A) (w : V →ₗ[ℝ] V →ₗ[ℝ] A) (r : G →ₗ⁅ℝ⁆ V) := (LinearMap.range (differential D)).mkQ.comp (w.comp r.toLinearMap)
theorem main : ∀ (D : V →ₗ[ℝ] A →ₗ[ℝ] A) (w : V →ₗ[ℝ] V →ₗ[ℝ] A) (r : G →ₗ⁅ℝ⁆ V),
    (∀ x y, w x y = - w y x) → (∀ x, (∀ y, w x y = 0) → x = 0) →
    (∀ x y z, D x (w y z) - D y (w x z) + D z (w x y) - w ⁅x,y⁆ z + w ⁅x,z⁆ y - w ⁅y,z⁆ x = 0) →
    (∀ a y z, D (r a) (w y z) = w ⁅r a,y⁆ z + w y ⁅r a,z⁆) →
    ∀ {ι : Type*} (b : ι → G) (B : Module.Basis ι ℝ (G ⧸ derived G)), (∀ i, B i = (derived G).mkQ (b i)) →
    ((∀ x, x ∈ derived G ↔ ∃ f : A, ∀ z, w (r x) z = -D z f) ↔ LinearIndependent ℝ (fun i => classes D w r (b i))) := by sorry
end OMA.S_mo_488863
