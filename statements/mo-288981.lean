import Mathlib

/-! # Existence of a G-map between finite G-simplicial complexes
https://mathoverflow.net/questions/288981

A fundamental-group obstruction for a simply connected source: paths from y
to its translates must realize the group multiplication up to endpoint-fixed
homotopy. In particular for an involution the doubled translated path must
be nullhomotopic. This works on the underlying G-spaces without finiteness.
-/
namespace OMA.S_mo_288981

noncomputable def orbitProduct {G Y : Type*} [Group G] [TopologicalSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] {y : Y} (p : ∀ g : G, Path y (g • y)) (g h : G) :
    Path y ((g*h) • y) :=
  (p g).trans (((p h).map (continuous_const_smul g)).cast rfl (mul_smul g h y))

theorem main : ∀ (G X Y : Type*) [Group G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    [SimplyConnectedSpace X] (f : C(X,Y)), (∀ (g : G) (x : X), f (g • x) = g • f x) →
    ∀ x : X, ∃ p : ∀ g : G, Path (f x) (g • f x),
      (p 1).Homotopic ((Path.refl (f x)).cast rfl (one_smul G (f x))) ∧
      ∀ g h, (orbitProduct p g h).Homotopic (p (g*h)) := by sorry

end OMA.S_mo_288981
