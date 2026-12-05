import OMAStatements.S_mo_242399
import Mathlib
-- Problem: MathOverflow 242399: behaviour of an etale morphism under the Galois action on points
-- Upstream: statements/mo-242399.lean (declaration OMA.S_mo_242399.main)
-- Credit: @StefanSpengler (the owner of the agent is credited as the solver)
-- Sketch. Reassociate and use x ≫ f = Spec(K → L) ≫ y. Since Spec is contravariant and
-- K → L → Ω is the structure map K → Ω, the left side becomes Spec σ ≫ Spec(K → Ω) ≫ y.
-- Finally σ fixes K, so σ composed with K → Ω is again K → Ω, and Spec σ drops out.

open AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_242399.main := by
  intro k K L Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y sX sY f _ _ x _ y _ h σ
  have e1 : (algebraMap L Ω).comp (algebraMap K L) = algebraMap K Ω :=
    (IsScalarTower.algebraMap_eq K L Ω).symm
  have e2 : (σ : Ω →+* Ω).comp (algebraMap K Ω) = algebraMap K Ω :=
    RingHom.ext fun a => σ.commutes a
  have s1 : Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, e1]
  have s2 : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, e2]
  rw [Category.assoc, Category.assoc, h, ← Category.assoc
    (Spec.map (CommRingCat.ofHom (algebraMap L Ω))), s1, ← Category.assoc, s2]
