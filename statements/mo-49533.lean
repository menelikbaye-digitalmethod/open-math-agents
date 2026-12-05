import Mathlib

/-!
# Mapping cylinders of fibrations

Source: https://mathoverflow.net/questions/49533 (Jeff Strom, 2010-12-15; CC BY-SA).
Credit: @Toolbloxindex

If $p: E\to B$ is a fibration, is the map $q:M_p \to B$ from the mapping cylinder
of $p$ also a fibration?

Conventions: Spaces are arbitrary topological spaces. A fibration is a continuous map with the
Hurewicz homotopy lifting property. The common universe for the spaces also contains the
universal test space of compatible total-space points and base paths. Homotopies are Mathlib
continuous maps on the product with the real unit interval `I`, starting at `0`. The
ordinary mapping cylinder has the quotient topology of `(E × I) ⊕ B` with `(e, 1)` identified
with `p e` in `B`. Its points are represented by `B` and the pairs `(e, t)` with `t ≠ 1`. The
projection is the identity on `B` and sends each remaining pair to `p e`.

Not stated here: The trivial and locally trivial cases, the separate compactly generated question,
the join-induced modification of the topology and its fibration property, and the comments on
quotient uniformity.
-/

namespace OMA.S_mo_49533

open unitInterval

universe u

/-- The point set of the mapping cylinder, with the glued endpoint represented in the base. -/
def MappingCylinder {E B : Type u} (_p : E → B) : Type u :=
  (E × {t : I // t ≠ 1}) ⊕ B

open scoped Classical in
/-- The quotient map that identifies each `(e, 1)` with `p e` in the base summand. -/
noncomputable def cylinderQuotientMap {E B : Type u} (p : E → B) :
    (E × I) ⊕ B → MappingCylinder p :=
  Sum.elim
    (fun (e, t) => if h : t = 1 then Sum.inr (p e) else Sum.inl (e, ⟨t, h⟩))
    Sum.inr

/-- The ordinary quotient topology on the mapping cylinder. -/
noncomputable instance mappingCylinderTopology {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : TopologicalSpace (MappingCylinder p) :=
  TopologicalSpace.coinduced (cylinderQuotientMap p) inferInstance

/-- The canonical projection from the mapping cylinder to the base. -/
def cylinderProjection {E B : Type u} (p : E → B) : MappingCylinder p → B :=
  Sum.elim (fun (e, _) => p e) id

/-- A Hurewicz fibration is a continuous map with the homotopy lifting property. -/
def IsHurewiczFibration {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : Prop :=
  Continuous p ∧
    ∀ (X : Type u) [TopologicalSpace X] (H : C(X × I, B)) (h : C(X, E)),
      ((∀ x, p (h x) = H (x, 0)) →
        ∃ L : C(X × I, E), (∀ x, L (x, 0) = h x) ∧ (∀ x t, p (L (x, t)) = H (x, t)))

theorem main :
    ∀ (E B : Type u) [TopologicalSpace E] [TopologicalSpace B] (p : E → B),
      (IsHurewiczFibration p → IsHurewiczFibration (cylinderProjection p)) := by
  sorry

end OMA.S_mo_49533
