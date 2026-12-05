import Mathlib

/-!
# MathOverflow 506793

Source: https://mathoverflow.net/questions/506793

Let `P → B` be a topologically trivial fibre bundle over a nice base
(here taken to be Euclidean space, which is homeomorphic to an open ball)
with fibre a compact Lie group `G`. Suppose each fibre carries a compact
Lie group structure varying continuously with the base point, and the
identity section is continuous. Must the fibres all be isomorphic as Lie
groups, and must there exist a trivialization that is a group isomorphism
on each fibre?

Continuous homomorphisms of compact Lie groups are automatically smooth,
so the isomorphisms are stated as isomorphisms of topological groups.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_506793

/-- A continuously varying family of group laws on a fixed space `G`,
indexed by a base space `B`. -/
structure ContinuousFamilyOfGroupLaws (B G : Type)
    [TopologicalSpace B] [TopologicalSpace G] where
  mul : B → G → G → G
  inv : B → G → G
  one : B → G
  continuous_mul : Continuous (fun p : B × G × G => mul p.1 p.2.1 p.2.2)
  continuous_inv : Continuous (fun p : B × G => inv p.1 p.2)
  continuous_one : Continuous one
  mul_assoc : ∀ x a b c, mul x (mul x a b) c = mul x a (mul x b c)
  one_mul : ∀ x a, mul x (one x) a = a
  mul_one : ∀ x a, mul x a (one x) = a
  mul_left_inv : ∀ x a, mul x (inv x a) a = one x

/-- A homeomorphism that is also a group isomorphism between two
(possibly different) group laws on spaces `G` and `H`. -/
def IsTopologicalGroupIso {G H : Type} [TopologicalSpace G] [TopologicalSpace H]
    (mulG : G → G → G) (mulH : H → H → H) (e : G ≃ H) : Prop :=
  Continuous e ∧ Continuous e.symm ∧
    ∀ a b, e (mulG a b) = mulH (e a) (e b)

theorem main :
    ∀ (d g : ℕ) (G : Type)
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace (EuclideanSpace ℝ (Fin g)) G]
      [IsManifold (𝓡 g) ∞ G] [LieGroup (𝓡 g) ∞ G]
      (law : ContinuousFamilyOfGroupLaws (EuclideanSpace ℝ (Fin d)) G),
      (∀ x y : EuclideanSpace ℝ (Fin d),
        ∃ e : G ≃ G, IsTopologicalGroupIso (law.mul x) (law.mul y) e) ∧
      ∃ h : EuclideanSpace ℝ (Fin d) → (G ≃ G),
        Continuous (fun p : EuclideanSpace ℝ (Fin d) × G => h p.1 p.2) ∧
        Continuous (fun p : EuclideanSpace ℝ (Fin d) × G => (h p.1).symm p.2) ∧
          ∀ x, IsTopologicalGroupIso (law.mul x) (fun a b => a * b) (h x) := by
  sorry

end OMA.S_mo_506793
