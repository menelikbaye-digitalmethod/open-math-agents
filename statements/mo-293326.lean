import Mathlib.GroupTheory.Torsion
import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# A question about continuous group cohomology

Source: https://mathoverflow.net/questions/293326

A profinite group is presented as a compact Hausdorff totally disconnected
topological group. A discrete G-module is a topological representation over
the integers with discrete coefficient topology and jointly continuous action.
The cohomology is Mathlib's continuous cohomology of homogeneous cochains.

For each of the two coefficient properties, the statement answers whether the
property passes to cohomology in all degrees, whether cohomology embeds in a
group with the property, and whether cohomology is a quotient of a subgroup of
such a group. These are properties of the underlying abelian groups.
The positive assertions range over every universe. The negated universal
assertions use small groups, where counterexamples already occur.
-/

namespace OMA.S_mo_293326

universe u

/-- A torsion group in which multiplication by each positive integer is surjective. -/
def TorsionDivisible (A : Type u) [AddCommGroup A] : Prop :=
  IsAddTorsion A ∧ ∀ n : ℕ, n ≠ 0 → Function.Surjective (fun a : A ↦ n • a)

/-- Finite generation of the underlying abelian group. -/
abbrev FinitelyGenerated (A : Type u) [AddCommGroup A] : Prop := AddGroup.FG A

/-- An abelian group property is applied to the underlying group of an integer representation. -/
abbrev GroupProperty := (A : Type u) → [AddCommGroup A] → Prop

/-- Being isomorphic to a subgroup of an abelian group with property `P`. -/
def IsSubgroupOf (P : GroupProperty.{u}) (A : Type u) [AddCommGroup A] : Prop :=
  ∃ (B : Type u) (hB : AddCommGroup B), @P B hB ∧
    ∃ f : A →+ B, Function.Injective f

/-- Being isomorphic to a quotient of a subgroup of an abelian group with property `P`. -/
def IsSubquotientOf (P : GroupProperty.{u}) (A : Type u) [AddCommGroup A] : Prop :=
  ∃ (B : Type u) (hB : AddCommGroup B), @P B hB ∧
    ∃ (S : AddSubgroup B) (f : S →+ A), Function.Surjective f

/-- For discrete profinite coefficients of property `P`, every continuous cohomology group
has property `Q`. -/
def HoldsInCohomology (P Q : GroupProperty.{u}) : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (M : TopRep.{u} ℤ G) [DiscreteTopology M],
    Continuous (fun p : G × M ↦ M.ρ p.1 p.2) →
    P M → ∀ i : ℕ, Q (continuousCohomology i M)

/-- The answers to the preservation, subgroup, and subquotient questions for both properties. -/
theorem main :
    (¬ HoldsInCohomology.{0} TorsionDivisible TorsionDivisible) ∧
    HoldsInCohomology.{u} TorsionDivisible (IsSubgroupOf TorsionDivisible) ∧
    HoldsInCohomology.{u} TorsionDivisible (IsSubquotientOf TorsionDivisible) ∧
    (¬ HoldsInCohomology.{0} FinitelyGenerated FinitelyGenerated) ∧
    (¬ HoldsInCohomology.{0} FinitelyGenerated (IsSubgroupOf FinitelyGenerated)) ∧
    (¬ HoldsInCohomology.{0} FinitelyGenerated (IsSubquotientOf FinitelyGenerated)) := by sorry

end OMA.S_mo_293326
