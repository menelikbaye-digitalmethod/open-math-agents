import Mathlib

/-!
# Ringed-space morphisms on the closed points of algebraic schemes

Source: https://mathoverflow.net/questions/286954
Credit: @futurum-dev

Over an algebraically closed field, use the maximal spectra of finitely generated
algebras, with the subspace topology and inverse-image structure sheaf, as affine
charts. Is every ringed-space morphism over the field between spaces admitting
a finite cover by these charts local? The answer is yes.

We use the equivalent finite-type scheme presentation described in the question.
The inclusion of its closed points is an embedding with the indicated image.
Isomorphisms on stalks express that its structure sheaf is the inverse-image sheaf.
The condition of being over the field is written on stalks.
-/

namespace OMA.S_mo_286954

open AlgebraicGeometry CategoryTheory

universe u

structure ClosedModel (k : Type u) [Field k] (X : LocallyRingedSpace.{u}) where
  ambient : Scheme.{u}
  base : ambient ⟶ Spec (CommRingCat.of k)
  locallyFiniteType : LocallyOfFiniteType base
  quasiCompact : QuasiCompact base
  inclusion : X ⟶ ambient.toLocallyRingedSpace
  embedding : Topology.IsEmbedding inclusion.base
  image : Set.range inclusion.base = closedPoints ambient
  stalkIso : ∀ x, IsIso (inclusion.stalkMap x)

noncomputable def ClosedModel.scalars {k : Type u} [Field k] {X : LocallyRingedSpace.{u}}
    (M : ClosedModel k X) (x : X) : CommRingCat.of k ⟶ X.presheaf.stalk x :=
  Spec.preimage (M.ambient.fromSpecStalk (M.inclusion.base x) ≫ M.base) ≫
    M.inclusion.stalkMap x

theorem main : ∀ (k : Type u) [Field k] [IsAlgClosed k] (X Y : LocallyRingedSpace.{u})
    (MX : ClosedModel k X) (MY : ClosedModel k Y) (f : X.toRingedSpace ⟶ Y.toRingedSpace)
    (overK : ∀ x, MY.scalars (f.hom.base x) ≫ f.hom.stalkMap x = MX.scalars x),
    ∀ x, IsLocalHom (f.hom.stalkMap x).hom := by
  sorry

end OMA.S_mo_286954
