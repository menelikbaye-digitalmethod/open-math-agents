import Mathlib

/-!
# Law of the length covered by Poisson arcs on a circle

Source: https://mathoverflow.net/questions/154151
Credit: @romechenko

Conditional on a positive point count, anchor the circular spacings
at one sampled point. The spacings have the law of independent
exponentials normalized to sum to the circumference. Each spacing
contributes its minimum with the arc length to the covered length.
The unconditional law is a Poisson mixture, with length zero for an
empty sample.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_mo_154151

noncomputable def uniformPosition (L : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / L) • volume.restrict (Set.Ico 0 L)

noncomputable def exponentialGap : Measure ℝ :=
  volume.withDensity fun x : ℝ => if 0 ≤ x then ENNReal.ofReal (Real.exp (-x)) else 0

noncomputable def coveredLength {n : ℕ} (L ε : ℝ) (p : Fin n → ℝ) : ℝ :=
  volume.real {x ∈ Set.Ico 0 L | ∃ i : Fin n, min |x - p i| (L - |x - p i|) < ε}

noncomputable def lengthFromGaps {n : ℕ} (L ε : ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, min (2 * ε) (L * z i / (∑ j : Fin n, z j))

noncomputable def poissonCoverage (L ε : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ =>
    (poissonMeasure (Real.toNNReal L) {n}) •
      (Measure.pi fun _ : Fin n => uniformPosition L).map (coveredLength L ε)

theorem main :
    ∀ L ε : ℝ, 0 < L → 0 ≤ ε →
      (∀ n : ℕ,
        (Measure.pi fun _ : Fin n => uniformPosition L).map (coveredLength L ε) =
          (Measure.pi fun _ : Fin n => exponentialGap).map (lengthFromGaps L ε)) ∧
      (∫ x, x ∂poissonCoverage L ε) = L * (1 - Real.exp (-min L (2 * ε))) ∧
      ∀ n : ℕ, 2 ≤ n →
        ((Measure.pi fun _ : Fin n => uniformPosition L).map (coveredLength L ε)).real {L} =
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ j * (n.choose j : ℝ) * max 0 (1 - (j : ℝ) * (2 * ε / L)) ^ (n - 1) := by
  sorry

end OMA.S_mo_154151
