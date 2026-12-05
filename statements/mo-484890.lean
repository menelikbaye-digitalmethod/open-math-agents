import Mathlib

/-!
# Volume radius of inscribed polytopes with polynomially many facets

The conjecture is stated in the question and clarified in the author's comment
on https://mathoverflow.net/questions/484890.
For each fixed polynomial bound on the number of facets, the volume radius
is bounded away from one in sufficiently large dimensions.
-/

namespace OMA.S_mo_484890

open MeasureTheory

/-- A full-dimensional polytope has at most `m` facets if it can be described
by `m` closed affine half-spaces. Repeated or redundant inequalities are allowed. -/
def HasAtMostFacets {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) : Prop :=
  ∃ (normal : Fin m → EuclideanSpace ℝ (Fin n)) (offset : Fin m → ℝ),
    P = {x | ∀ i, inner ℝ (normal i) x ≤ offset i}

/-- The radius of an origin-centered Euclidean ball with the same volume as `P`. -/
noncomputable def volumeRadius {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ((volume P).toReal /
    (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) ^
      (1 / (n : ℝ))

theorem main :
    ∀ (d : ℕ) (C : ℝ), 0 < C →
      ∃ (r : ℝ) (n₀ : ℕ), 0 < r ∧ r < 1 ∧ 0 < n₀ ∧
        ∀ (n : ℕ), n₀ ≤ n →
          ∀ (P : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ),
            (m : ℝ) ≤ C * (n : ℝ) ^ d →
            HasAtMostFacets P m →
            (interior P).Nonempty →
            P ⊆ Metric.closedBall 0 1 →
            volumeRadius P ≤ r := by
  sorry

end OMA.S_mo_484890
