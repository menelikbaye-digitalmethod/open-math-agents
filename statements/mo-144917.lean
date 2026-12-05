import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.DiscreteSubset
import Mathlib.GroupTheory.Finiteness

/-!
# Translation length functions of non-simplicial trees

Source: https://mathoverflow.net/questions/144917

The question asks whether a positive lower bound on the nonzero translation lengths
forces a minimal non-abelian action of a finitely generated group on a real tree to
be simplicial. An `ℝ`-tree is expressed as a nonempty geodesic metric space satisfying
the four-point condition. The geodesic condition gives a point at each prescribed
distance on a segment. A branch point is the center of a tripod with three positive
legs, equivalently a point whose deletion leaves at least three connected components.
Simpliciality means that the set of branch points is closed and discrete.
-/

namespace OMA.S_mo_144917

/-- Metric betweenness in a real tree. -/
def Between {T : Type*} [MetricSpace T] (x p y : T) : Prop :=
  dist x p + dist p y = dist x y

/-- Geodesicity and the zero-hyperbolic four-point condition. -/
def RealTree (T : Type*) [MetricSpace T] : Prop :=
  Nonempty T ∧
    (∀ (x y : T) (r : ℝ), 0 ≤ r → r ≤ dist x y →
      ∃ p : T, Between x p y ∧ dist x p = r) ∧
    (∀ w x y z : T, dist w x + dist y z ≤ max (dist w y + dist x z) (dist w z + dist x y))

/-- A point with three distinct directions, described by metric betweenness. -/
def BranchPoints (T : Type*) [MetricSpace T] : Set T :=
  {p | ∃ x y z : T, x ≠ p ∧ y ≠ p ∧ z ≠ p ∧
    Between x p y ∧ Between y p z ∧ Between z p x}

/-- The infimum of displacements of an element of the acting group. -/
noncomputable def translationLength {G T : Type*} [Group G] [MetricSpace T]
    (ρ : G →* (T ≃ᵢ T)) (g : G) : ℝ :=
  ⨅ x : T, dist x (ρ g x)

/-- Every nonempty invariant subtree is the whole tree. -/
def Minimal {G T : Type*} [Group G] [MetricSpace T] (ρ : G →* (T ≃ᵢ T)) : Prop :=
  ∀ S : Set T, S.Nonempty →
    (∀ ⦃x y p : T⦄, x ∈ S → y ∈ S → Between x p y → p ∈ S) →
    (∀ (g : G) ⦃x : T⦄, x ∈ S → ρ g x ∈ S) → S = Set.univ

/-- An abelian length function is the absolute value of a homomorphism into the real numbers. -/
def Nonabelian {G T : Type*} [Group G] [MetricSpace T] (ρ : G →* (T ≃ᵢ T)) : Prop :=
  ¬ ∃ χ : G →* Multiplicative ℝ,
    ∀ g : G, translationLength ρ g = |(χ g).toAdd|

theorem main :
    ∀ (G : Type) [Group G] [Group.FG G] (T : Type) [MetricSpace T],
      RealTree T → ∀ ρ : G →* (T ≃ᵢ T), Minimal ρ → Nonabelian ρ →
        (∃ c > 0, ∀ g : G, translationLength ρ g = 0 ∨ c ≤ translationLength ρ g) →
        IsClosed (BranchPoints T) ∧ IsDiscrete (BranchPoints T) := by
  sorry

end OMA.S_mo_144917
