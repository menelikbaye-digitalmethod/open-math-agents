import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Probability of extending a noncrossing random polygonal path

Source: https://mathoverflow.net/questions/156193 (kaleidoscop, the bound on `p_k`)
Credit: @OriRune

The explicit conjecture on the conditional extension probability is the target.
The prefix and extended paths are both open paths.
-/

namespace OMA.S_mo_156193

open MeasureTheory Set

abbrev Plane := Fin 2 → ℝ

noncomputable def uniformSquare : Measure Plane :=
  Measure.pi fun _ : Fin 2 => (volume : Measure ℝ).restrict (Icc 0 1)

/-- A path given by its `n + 1` vertices has pairwise disjoint edge interiors. -/
def Noncrossing {n : ℕ} (x : Fin (n + 1) → Plane) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    Disjoint (openSegment ℝ (x i.castSucc) (x i.succ))
      (openSegment ℝ (x j.castSucc) (x j.succ))

noncomputable def simpleProbability (n : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin (n + 1) => uniformSquare).real {x | Noncrossing x}

/-- Probability that edge `k` can be appended without a crossing, conditional on the
prefix path having no crossings. The prefix event is the one in the denominator. -/
noncomputable def extendProbability (k : ℕ) : ℝ :=
  simpleProbability k / simpleProbability (k - 1)

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ k : ℕ, 0 < k → extendProbability k ≤ C / (k : ℝ) := by
  sorry

end OMA.S_mo_156193
