import Mathlib

namespace OMA.S_mo_219453

open CategoryTheory MulAction

universe u v w t

/-- A product action is a pair of commuting actions. An orbit for the first factor
is fixed by the second factor precisely when every translate of its representative
is in the same orbit. Commutation says that such an orbit consists of fixed points:
one fixed representative suffices because the two actions commute. -/
def FixedOrbitsCommute (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  ∀ (X : Type (max u v)) [MulAction (G × H) X] (x : X),
    (∀ h : H, ∃ g : G, ((1, h) : G × H) • x = ((g, 1) : G × H) • x) →
      ∀ h : H, ((1, h) : G × H) • x = x

/-- A quotient of H which is a homomorphic image of a subgroup of G is trivial. -/
def NoCommonQuotient (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  ∀ (K : Subgroup G) (N : Subgroup H) [N.Normal] (f : K →* H ⧸ N),
    Function.Surjective f → N = ⊤

/-- The cofiltered-limit comparison in terms of compatible families.
Each compatible family of orbits lifts to a section, unique up to a single
group element acting on all coordinates. The transition maps are equivariant. -/
def OrbitsCommuteWithCofilteredLimits (G : Type u) [Group G] : Prop :=
  ∀ (J : Type v) [Category.{t} J] [IsCofiltered J] (F : J ⥤ Type w)
    [∀ j, MulAction G (F.obj j)],
    (∀ {i j} (f : i ⟶ j) (g : G) (x : F.obj i), F.map f (g • x) = g • F.map f x) →
    ∀ q : (j : J) → orbitRel.Quotient G (F.obj j),
      (∀ {i j} (f : i ⟶ j) (x : F.obj i), Quotient.mk _ x = q i →
        Quotient.mk _ (F.map f x) = q j) →
      ∃ s : F.sections, (∀ j, Quotient.mk _ (s.val j) = q j) ∧
        ∀ r : F.sections, (∀ j, Quotient.mk _ (r.val j) = q j) →
          ∃ g : G, ∀ j, g • s.val j = r.val j

/-- The two commutation results and their applications: subgroups of a product
of groups of coprime finite orders split, and finite-group orbit spaces of
profinite spaces are profinite in the quotient topology. -/
theorem main :
    (∀ (G : Type u) (H : Type v) [Group G] [Group H],
      FixedOrbitsCommute G H ↔ NoCommonQuotient G H) ∧
    (∀ (G : Type u) (H : Type v) [Group G] [Group H] [Finite G] [Finite H],
      (Nat.card G).Coprime (Nat.card H) →
      ∀ L : Subgroup (G × H),
        L = (L.map (MonoidHom.fst G H)).prod (L.map (MonoidHom.snd G H))) ∧
    (∀ (G : Type u) [Group G] [Finite G],
      OrbitsCommuteWithCofilteredLimits.{u,v,w,t} G) ∧
    (∀ (G : Type u) [Group G] [Finite G] (X : Type w) [TopologicalSpace X]
      [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
      [MulAction G X] [ContinuousConstSMul G X],
      CompactSpace (orbitRel.Quotient G X) ∧ T2Space (orbitRel.Quotient G X) ∧
        TotallyDisconnectedSpace (orbitRel.Quotient G X)) := by sorry

end OMA.S_mo_219453
