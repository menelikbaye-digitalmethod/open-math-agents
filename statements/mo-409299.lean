import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Connected.Basic

/-!
# Does absolute retract imply convex structure?

Source: https://mathoverflow.net/questions/409299
Credit: @priit2000

The metric convexity is the one in M. van de Vel, *A selection theorem for
topological convex structures*, §§1.1, 2.1–2.3 and Theorem 5.1.
https://doi.org/10.1090/S0002-9947-1993-1169083-9
-/

namespace OMA.S_mo_409299

universe u

open Set Topology

/-- An absolute retract for metric spaces admits a continuous retraction
from every metric space into which it embeds as a closed subspace. -/
def IsMetricAR (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] (e : X → Y), IsClosedEmbedding e →
    ∃ r : Y → X, Continuous r ∧ Function.LeftInverse r e

/-- Each point has a basis of open neighborhoods that are absolute retracts
with their subspace topologies. -/
def IsLocallyMetricAR (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsMetricAR V

/-- The intersection of all members of the convexity containing a set. -/
def hull {X : Type u} (C : Set (Set X)) (A : Set X) : Set X :=
  ⋂₀ {B : Set X | B ∈ C ∧ A ⊆ B}

/-- A metric S₄ convexity with compact polytopes and connected convex sets.
The last axiom expresses compatibility of the metric uniformity with the
hull operator. Preconnectedness includes the empty convex set. -/
structure VanDeVelConvexity (X : Type u) [MetricSpace X] where
  convexSets : Set (Set X)
  empty_mem : ∅ ∈ convexSets
  univ_mem : Set.univ ∈ convexSets
  singleton_mem : ∀ x : X, {x} ∈ convexSets
  sInter_mem : ∀ F : Set (Set X), F ⊆ convexSets → ⋂₀ F ∈ convexSets
  sUnion_mem : ∀ F : Set (Set X), F ⊆ convexSets → DirectedOn (· ⊆ ·) F → ⋃₀ F ∈ convexSets
  separate : ∀ A ∈ convexSets, ∀ B ∈ convexSets, Disjoint A B →
    ∃ P ∈ convexSets, Pᶜ ∈ convexSets ∧ A ⊆ P ∧ B ⊆ Pᶜ
  compact_hull : ∀ F : Set X, F.Finite → IsCompact (hull convexSets F)
  preconnected : ∀ A ∈ convexSets, IsPreconnected A
  compatible : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ A ∈ convexSets, hull convexSets (Metric.thickening δ A) ⊆ Metric.thickening ε A

/-- Some compatible metric induces the given topology and supports the
convexity. The quantified metric may differ from the one initially given. -/
def HasVanDeVelConvexity (X : Type u) [t : TopologicalSpace X] : Prop :=
  ∃ m : MetricSpace X, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t ∧
    Nonempty (@VanDeVelConvexity X m)

theorem main : ∀ (X : Type u) [MetricSpace X],
    IsMetricAR X → IsLocallyMetricAR X → HasVanDeVelConvexity X := by
  sorry

end OMA.S_mo_409299
