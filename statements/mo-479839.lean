import Mathlib

/-!
# Connectedness of the complement of a square embedded in a cylinder

Source: https://mathoverflow.net/questions/479839 (asv, 2024-09-30; CC BY-SA).
Credit: @Toolbloxindex

For a smooth embedding of a square into a compact cylinder that sends two opposite
edges into the respective boundary components and sends the rest of the square's
boundary into the interior of the cylinder, the question concerns the complement
of its image. Is it true that $C\setminus f(Q)$ is connected?

Conventions: The square is the real unit square with its subspace topology. Its
ordered opposite edges are the left and right edges, which can be chosen by a
Euclidean symmetry and rescaling of the original square. The cylinder is the
product of the closed real unit interval with the unit circle in ℂ, with the
subspace topology. The heights 0 and 1 label the two boundary components, and
heights strictly between them give the manifold interior. A smooth embedding is
a `Topology.IsEmbedding` whose map has local `ContDiffOn` extensions of order ∞
into ℝ × ℂ, with injective real `fderiv` at every point, including at the edges
and corners. The square's boundary is its ambient `frontier`. The complement of
`Set.range f` and its `IsConnected` predicate are taken in the cylinder.

Not stated here: The request for a reference.
-/

namespace OMA.S_mo_479839

/-- The closed unit square in the real plane. -/
def square : Set (ℝ × ℝ) :=
  Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- The compact cylinder in the product of the real line with the complex plane. -/
def cylinder : Set (ℝ × ℂ) :=
  Set.Icc 0 1 ×ˢ Metric.sphere 0 1

/-- The left edge of the square, with both corners. -/
def leftEdge : Set square :=
  {p | p.val.1 = 0}

/-- The right edge of the square, with both corners. -/
def rightEdge : Set square :=
  {p | p.val.1 = 1}

/-- The square's ambient boundary, regarded as a subset of the square. -/
def squareBoundary : Set square :=
  {p | p.val ∈ frontier square}

/-- The boundary component of the cylinder at height zero. -/
def lowerRim : Set cylinder :=
  {p | p.val.1 = 0}

/-- The boundary component of the cylinder at height one. -/
def upperRim : Set cylinder :=
  {p | p.val.1 = 1}

/-- The manifold interior of the cylinder. -/
def cylinderInterior : Set cylinder :=
  {p | p.val.1 ∈ Set.Ioo 0 1}

/-- The ambient representative of the map is locally smooth with injective derivative
at every point of the square. The local extensions are defined on open neighborhoods
in the real plane, so this condition also applies at edges and corners. -/
def smoothImmersion (f : square → cylinder) : Prop :=
  ∀ p : square, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p.val ∈ U ∧
    ∃ g : ℝ × ℝ → ℝ × ℂ,
      ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) g U ∧
      (∀ q : square, (q.val ∈ U → g q.val = (f q).val)) ∧
      Function.Injective (fderiv ℝ g p.val)

theorem main :
    ∀ f : square → cylinder,
      (Topology.IsEmbedding f →
        smoothImmersion f →
        Set.MapsTo f leftEdge lowerRim →
        Set.MapsTo f rightEdge upperRim →
        Set.MapsTo f (squareBoundary \ (leftEdge ∪ rightEdge)) cylinderInterior →
        IsConnected (Set.range f)ᶜ) := by
  sorry

end OMA.S_mo_479839
