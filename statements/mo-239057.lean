import Mathlib

/-!
# Torsion groups with classifying spaces of finite type

Source: https://mathoverflow.net/questions/239057

This is the question about classifying spaces with finitely many cells in
each dimension. As explained in the source discussion, this finiteness
property is equivalent to finite presentation together with type FP∞
over the integers. For the equivalence see Brown, Cohomology of Groups,
Chapter VIII, Section 7.
-/

namespace OMA.S_mo_239057

open CategoryTheory

/-- Type FP∞ over the integers: a degreewise finitely generated projective
resolution of the trivial module over the integral group ring. -/
def TypeFPInfinity (G : Type) [Group G] : Prop :=
  ∃ P : ProjectiveResolution (Rep.toModuleMonoidAlgebra.obj (Rep.trivial ℤ G ℤ)),
    ∀ n : ℕ, Module.Finite (MonoidAlgebra ℤ G) (P.complex.X n)

theorem main :
    ∀ (G : Type) [Group G], Monoid.IsTorsion G →
      Group.IsFinitelyPresented G → TypeFPInfinity G → Finite G := by
  sorry

end OMA.S_mo_239057
