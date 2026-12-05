import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Detecting invertible elements in group rings by their images for finite quotients of the group

Source: https://mathoverflow.net/questions/182231

The scalar question asks whether, for every infinite finitely presented residually finite
group `G`, an element of the integral group ring `ℤ[G]` is a unit if its image is a unit in
`ℤ[G/H]` for each finite-index normal subgroup `H` of `G`. The source gives finite
presentation and residual finiteness as the minimum hypotheses and mentions stronger
group hypotheses and matrix and Novikov variants as motivation and further directions.
-/

namespace OMA.S_mo_182231

open scoped MonoidAlgebra

universe u

def ResidualUnitDetection : Prop :=
    ∀ (G : Type u) [Group G] [Infinite G] [Group.IsFinitelyPresented G] [Group.ResiduallyFinite G],
      ∀ a : ℤ[G],
        (∀ H : FiniteIndexNormalSubgroup G,
          IsUnit (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (QuotientGroup.mk' H.toSubgroup) a)) →
        IsUnit a

theorem main : ResidualUnitDetection.{u} := by sorry

end OMA.S_mo_182231
