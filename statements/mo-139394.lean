import Mathlib

/-!
# Hilbert's projective metric on a Minkowski sum of cones

Felix Goldberg asks how to compute the Hilbert metric of a sum of two closed
pointed cones from their individual Hilbert metrics. In a comment he confirms
that he means the projective metric.

The formula takes distances on vectors in the same ambient space, so the
decompositions and the sums in its arguments are ordinary vector operations.

Source: https://mathoverflow.net/questions/139394
-/

namespace OMA.S_mo_139394

open Set
open scoped ENNReal

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The two order comparisons defining a projective interval. -/
def box (K : Set V) (x y : V) (a b : ℝ) : Prop :=
  x - a • y ∈ K ∧ b • y - x ∈ K

/-- Minkowski sum of the two cones. -/
def mink (K L : Set V) : Set V := {z | ∃ u ∈ K, ∃ v ∈ L, u + v = z}

/-- Hilbert's projective distance is the infimum of log(b/a) over
positive projective intervals. An empty family has value infinity. Strict
upper separation gives the same infimum on a ray by taking a limit. -/
noncomputable def hilbertDist (K : Set V) (x y : V) : ℝ≥0∞ :=
  sInf {r | ∃ a b : ℝ, 0 < a ∧ a < b ∧ box K x y a b ∧ r = ENNReal.ofReal (Real.log (b/a))}

/-- Test for a projective interval using the supplied metric at two pairs.
On a common ray the vector equation gives the scale directly. -/
def measuredBox (d : V → V → ℝ≥0∞) (x y : V) (a b : ℝ) : Prop :=
  (∃ c : ℝ, x = c • y ∧ a ≤ c ∧ c ≤ b) ∨
    (d x y ≠ ⊤ ∧
      let R := Real.exp (d x y).toReal
      let S := Real.exp (d (x+y) y).toReal
      S < R ∧ a ≤ (S-1)/(R-S) ∧ R*((S-1)/(R-S)) ≤ b)

/-- A common interval must work for the two components of a decomposition. -/
def splitTest (A B : Set V) (d₁ d₂ : V → V → ℝ≥0∞) (x y : V) (a b : ℝ) : Prop :=
  ∃ x₁ x₂ y₁ y₂ : V, x₁ + x₂ = x ∧ y₁ + y₂ = y ∧
    x₁ ∈ A ∧ x₂ ∈ B ∧ y₁ ∈ A ∧ y₂ ∈ B ∧
    measuredBox d₁ x₁ y₁ a b ∧ measuredBox d₂ x₂ y₂ a b

/-- The right-hand side uses the permitted component vectors and the two
distance functions. It makes no order comparison in the sum cone. -/
noncomputable def reconstruction (A B : Set V) (d₁ d₂ : V → V → ℝ≥0∞) (x y : V) : ℝ≥0∞ :=
  sInf {r | ∃ a b : ℝ, 0 < a ∧ a < b ∧ splitTest A B d₁ d₂ x y a b ∧
    r = ENNReal.ofReal (Real.log (b/a))}

/-- The first formula uses component distances on the cones. If the component
interiors are nonempty and the base point is interior to the sum, the second
formula uses only the two interior distance functions. -/
theorem main :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K L : PointedCone ℝ E) (hK : K.toConvexCone.Salient) (hL : L.toConvexCone.Salient)
    (hKc : IsClosed (K : Set E)) (hLc : IsClosed (L : Set E))
    (x y : E) (hx : x ∈ mink (K : Set E) (L : Set E)) (hy : y ∈ mink (K : Set E) (L : Set E)),
    hilbertDist (mink (K : Set E) (L : Set E)) x y =
      reconstruction (K : Set E) (L : Set E) (hilbertDist (K : Set E)) (hilbertDist (L : Set E)) x y ∧
    ((interior (K : Set E)).Nonempty → (interior (L : Set E)).Nonempty →
      y ∈ interior (mink (K : Set E) (L : Set E)) →
      ∀ d₁ d₂ : E → E → ℝ≥0∞,
        (∀ u ∈ interior (K : Set E), ∀ v ∈ interior (K : Set E), d₁ u v = hilbertDist (K : Set E) u v) →
        (∀ u ∈ interior (L : Set E), ∀ v ∈ interior (L : Set E), d₂ u v = hilbertDist (L : Set E) u v) →
        hilbertDist (mink (K : Set E) (L : Set E)) x y =
          reconstruction (interior (K : Set E)) (interior (L : Set E)) d₁ d₂ x y) := by
  sorry

end OMA.S_mo_139394
