import Mathlib

/-!
# Barr-coexactness for metric compact Hausdorff spaces

Source: https://arxiv.org/abs/2408.07039 (Question 5.18).
Credit: @marcusbuffett

The question asks whether the opposite of the category of separated metric compact
Hausdorff spaces is a possibly many-sorted infinitary variety. We state the equivalent
regular injective regular cogenerating set criterion given immediately after Question
5.18. That equivalence uses the completeness and Barr-coexactness established in
the paper. The distance detection condition is the pointwise description of the
regular cogenerating condition: products carry the supremum of the component distances.
-/

open Set
open scoped ENNReal

namespace OMA.S_arxiv_2408_07039

/-- A compact Hausdorff topology with a lower semicontinuous separated Lawvere metric. -/
structure MetricCompact where
  carrier : Type
  topology : TopologicalSpace carrier
  compact : @CompactSpace carrier topology
  hausdorff : @T2Space carrier topology
  distance : carrier → carrier → ℝ≥0∞
  self : ∀ x, distance x x = 0
  triangle : ∀ x y z, distance x z ≤ distance x y + distance y z
  separated : ∀ x y, distance x y = 0 → distance y x = 0 → x = y
  semicon : @LowerSemicontinuous (carrier × carrier) _ (@instTopologicalSpaceProd _ _ topology topology)
    _ (fun p => distance p.1 p.2)

instance : CoeSort MetricCompact Type := ⟨MetricCompact.carrier⟩
instance (X : MetricCompact) : TopologicalSpace X := X.topology
instance (X : MetricCompact) : CompactSpace X := X.compact
instance (X : MetricCompact) : T2Space X := X.hausdorff

/-- The morphisms are continuous nonexpansive maps. -/
def IsMorphism {X Y : MetricCompact} (f : X → Y) : Prop :=
  Continuous f ∧ ∀ x y, Y.distance (f x) (f y) ≤ X.distance x y

/-- Regular injectivity, expressed on closed subspaces. Regular monomorphisms
are exactly the embeddings by Proposition 4.6 of the source. -/
def ExtensionProperty (G : MetricCompact) : Prop :=
  ∀ (X : MetricCompact) (S : Set X), IsClosed S → ∀ f : S → G, Continuous f →
    (∀ x y : S, G.distance (f x) (f y) ≤ X.distance x y) →
    ∃ F : X → G, IsMorphism F ∧ ∀ x : S, F x = f x

/-- The morphisms into the family detect each directed distance as a supremum. -/
def DetectsDistances {I : Type} (G : I → MetricCompact) : Prop :=
  ∀ (X : MetricCompact) (x y : X) (r : ℝ≥0∞), r < X.distance x y →
    ∃ (i : I) (f : X → G i), IsMorphism f ∧ r < (G i).distance (f x) (f y)

/-- Question 5.18 in its equivalent regular cogenerator formulation. -/
theorem main :
    ∃ (I : Type) (G : I → MetricCompact),
      (∀ i, ExtensionProperty (G i)) ∧ DetectsDistances G := by
  sorry

end OMA.S_arxiv_2408_07039
