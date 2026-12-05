import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.GroupTheory.Finiteness

/-!
# An analogue of the Milnor–Švarc lemma for Busemann boundaries

Source: https://mathoverflow.net/questions/380310

We use the squared-distance characterization of CAT(0) geodesic spaces. A geometric
action is an isometric action with finite transporters of compact sets and a compact
set whose translates cover the space. The orbit metric is induced by the orbit map
at the point with trivial stabilizer.

The Busemann boundary is the boundary of the normalized distance embedding in the
space of real-valued functions with the topology of pointwise convergence. On these
1-Lipschitz functions and their limits, this agrees with convergence uniformly on
compact sets. The homeomorphism acts by restriction along the orbit map.

The group cocycle is evaluation of a boundary function at the inverse group element.
The identity with the CAT(0) Busemann function is expressed by the defining limit
along every unit-speed ray from the basepoint. Every boundary function on the
CAT(0) space is represented by such a ray.
-/

namespace OMA.S_mo_380310

open Set Filter Topology
open scoped NNReal

def IsInterpolation {X : Type*} [MetricSpace X] (a b z : X) (s : ℝ) : Prop :=
  dist a z = s * dist a b ∧ dist z b = (1 - s) * dist a b

def IsCATZero (X : Type*) [MetricSpace X] : Prop :=
  (∀ (a b : X) (s : ℝ), 0 ≤ s → s ≤ 1 → ∃ z, IsInterpolation a b z s) ∧
  (∀ (a b z : X) (s : ℝ), 0 ≤ s → s ≤ 1 → IsInterpolation a b z s →
    ∀ x : X, dist x z ^ 2 ≤
      (1 - s) * dist x a ^ 2 + s * dist x b ^ 2 - s * (1 - s) * dist a b ^ 2)

def IsGeometric (G X : Type*) [Group G] [MetricSpace X] [MulAction G X] : Prop :=
  (∀ g : G, Isometry (fun x : X => g • x)) ∧
  (∀ K : Set X, IsCompact K → {g : G | ∃ x ∈ K, g • x ∈ K}.Finite) ∧
  (∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, ∃ k ∈ K, g • k = x)

def normalizedDistance {X : Type*} [MetricSpace X] (p y : X) : X → ℝ :=
  fun x => dist x y - dist p y

def Boundary {X : Type*} [MetricSpace X] (p : X) : Set (X → ℝ) :=
  closure (range (normalizedDistance p)) \ range (normalizedDistance p)

def RayRepresents {X : Type*} [MetricSpace X] {p : X}
    (γ : ℝ≥0 → X) (h : Boundary p) : Prop :=
  Isometry γ ∧ γ 0 = p ∧
  ∀ x : X, Tendsto (fun t : ℝ≥0 => dist x (γ t) - (t : ℝ)) atTop (𝓝 (h.1 x))

/-- Restriction to the free orbit identifies the Busemann boundaries and their cocycles. -/
theorem main : ∀ (X : Type*) [MetricSpace X] [CompleteSpace X] (G : Type*) [Group G]
    [Group.FG G] [MulAction G X] (p : X), IsCATZero X → IsGeometric G X →
    ∀ (hinj : Function.Injective (fun g : G => g • p)),
    letI : MetricSpace G := MetricSpace.induced (fun g : G => g • p) hinj inferInstance
    ∃ e : Boundary p ≃ₜ Boundary (1 : G),
      (∀ (h : Boundary p) (g : G), (e h).1 g = h.1 (g • p)) ∧
      (∀ h : Boundary p, ∃ γ : ℝ≥0 → X, RayRepresents γ h) ∧
      (∀ (γ : ℝ≥0 → X), Isometry γ → γ 0 = p →
        ∃ h : Boundary p, RayRepresents γ h ∧
          ∀ g : G, Tendsto (fun t : ℝ≥0 => dist (g⁻¹ • p) (γ t) - (t : ℝ))
            atTop (𝓝 ((e h).1 g⁻¹))) := by sorry

end OMA.S_mo_380310
