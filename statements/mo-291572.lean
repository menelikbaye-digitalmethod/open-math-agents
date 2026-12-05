import Mathlib

/-!
# Surface-to-volume ratio of a parallel set

Source: https://mathoverflow.net/questions/291572
Credit: @MattGaiser
Asked by Lucas L. on MathOverflow.

The question asks whether the normalized outer Minkowski content of a nonempty
compact subset of Euclidean space is nonincreasing as the radius of its closed
parallel neighborhood increases. The quotient is compared wherever its volume denominator is positive; in
particular this includes radius zero whenever the source expression is defined.
The content uses extended reals to retain infinite liminf values. Volumes are
finite for bounded parallel sets, and the liminf is from the right.
-/

open MeasureTheory Filter Metric Set
open scoped Topology

namespace OMA.S_mo_291572

noncomputable def parallel {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ x ∈ S, Metric.closedBall x r

noncomputable def vol {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (volume S).toReal

noncomputable def content {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : EReal :=
  Filter.liminf (fun ε : ℝ => (((vol (parallel S ε) - vol S) / ε : ℝ) : EReal)) (𝓝[>] 0)

noncomputable def ratio {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) : EReal :=
  content (parallel S r) / (Real.rpow (vol (parallel S r)) ((n - 1 : ℕ) / (n : ℝ)) : EReal)

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (S : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact S → S.Nonempty → ∀ a b : ℝ, 0 ≤ a → a ≤ b → 0 < vol (parallel S a) →
        0 < vol (parallel S b) → ratio S b ≤ ratio S a := by
  sorry

end OMA.S_mo_291572
