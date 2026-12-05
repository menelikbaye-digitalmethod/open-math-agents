import Mathlib

/-! # Reflected boundary-area ratios in the plane and higher dimensions

Roland Bacher, “Maximum of a function on d-dimensional convex compact sets”.
https://mathoverflow.net/questions/60191/

For each fixed dimension d = k+3, the supremum of Bacher's ratio over centered
convex bodies is infinite. In the plane there are examples with ratios arbitrarily close to three from below.
Every nonsymmetric centered convex polygon has positive interior-reflected length
and reflection ratio strictly below three, including polygons with shared edges.
Hausdorff (d−1)-measure counts precisely the boundary points whose reflection
is outside the body or in its interior. The first-moment condition states that
these full-dimensional compact bodies have volume centroid zero.
-/

namespace OMA.S_mo_60191
open MeasureTheory Set
open scoped Pointwise

abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin (k+3))

theorem main : (∀ (k : ℕ) (r : ℝ), ∃ C : Set (E k),
    IsCompact C ∧ Convex ℝ C ∧ (0 : E k) ∈ interior C ∧
    (∫ x in C, x) = 0 ∧
    0 < (μH[(k : ℝ)+2] {p ∈ frontier C | -p ∈ interior C}).toReal ∧
    r < (μH[(k : ℝ)+2] {p ∈ frontier C | -p ∉ C}).toReal /
      (μH[(k : ℝ)+2] {p ∈ frontier C | -p ∈ interior C}).toReal) ∧
    (∀ r : ℝ, r < 3 → ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
    IsCompact C ∧ Convex ℝ C ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior C ∧ (∫ x in C, x) = 0 ∧
    0 < (μH[1] {p ∈ frontier C | -p ∈ interior C}).toReal ∧
    r < (μH[1] {p ∈ frontier C | -p ∉ C}).toReal /
      (μH[1] {p ∈ frontier C | -p ∈ interior C}).toReal) ∧
    (∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∫z in K,z)=0 → (∃n : ℕ, ∃a b : Fin n→(EuclideanSpace ℝ (Fin 2)), frontier K=⋃i,segment ℝ (a i) (b i)) →
    K≠ -K → 0<(μH[1] {z∈frontier K | -z∈interior K}).toReal ∧
    (μH[1] {z∈frontier K | -z∉K}).toReal / (μH[1] {z∈frontier K | -z∈interior K}).toReal < 3) := by sorry

end OMA.S_mo_60191
