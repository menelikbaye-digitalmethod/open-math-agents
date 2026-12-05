import Mathlib

/-!
# Diameter criterion for the nullity condition

Craig R. Guilbault, Molly A. Moran, and Carrie J. Tirel,
*Boundaries of Baumslag-Solitar Groups*, Lemma 2.6.
https://arxiv.org/abs/1808.07923

For a weak Z-structure, the open-cover nullity condition is equivalent to
eventual small diameter of translates of each compact subset of the group space.
The diameter is measured in the compactification.
-/

open Filter Set Topology
open scoped unitInterval
universe u

namespace OMA.S_arxiv_1808_07923

def IsAbsoluteRetract (Y : Type u) [MetricSpace Y] : Prop :=
  ∀ (W : Type u) [MetricSpace W] (i : Y → W), IsClosedEmbedding i →
    ∃ r : W → Y, Continuous r ∧ Function.LeftInverse r i

def IsZSet {Y : Type u} [MetricSpace Y] (Z : Set Y) : Prop :=
  IsClosed Z ∧ ∃ H : Y × I → Y, Continuous H ∧
    (∀ y, H (y, 0) = y) ∧ (∀ y (t : I), (0 : ℝ) < (t : ℝ) → H (y, t) ∉ Z)

def IsGeometricAction (G X : Type u) [Group G] [MetricSpace X] [MulAction G X] : Prop :=
  (∀ g : G, Isometry (fun x : X => g • x)) ∧
    (∀ K : Set X, IsCompact K →
      {g : G | ((fun x : X => g • x) '' K ∩ K).Nonempty}.Finite) ∧
    (∃ K : Set X, IsCompact K ∧ ⋃ g : G, (fun x : X => g • x) '' K = univ)

def translated {G X Y : Type u} [Group G] [MulAction G X]
    (e : X → Y) (C : Set X) (g : G) : Set Y :=
  (fun x => e (g • x)) '' C

theorem main : ∀ {G X Y : Type u} [Group G] [MetricSpace X] [ProperSpace X]
    [MulAction G X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (Z : Set Y) (e : X → Y), IsEmbedding e → range e = Zᶜ →
    IsAbsoluteRetract Y → IsZSet Z → IsGeometricAction G X →
    ((∀ C : Set X, IsCompact C → ∀ U : Set (Set Y), (∀ V ∈ U, IsOpen V) →
      ⋃₀ U = univ → ∀ᶠ g : G in cofinite, ∃ V ∈ U, translated e C g ⊆ V) ↔
    (∀ C : Set X, IsCompact C → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ g : G in cofinite, Metric.diam (translated e C g) < ε)) := by
  sorry

end OMA.S_arxiv_1808_07923
