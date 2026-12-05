import Mathlib

/-!
# Open-set limits for chord intersections in the unit disk

https://mathoverflow.net/questions/460463

Join each pair of nth roots of unity by a closed segment, including the
degenerate segments. Count each intersection point once. The joint claim
is that the resulting proportions converge on every relatively open set
of the disk to a probability measure with a density for planar area.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_460463

def disk : Set ℂ := Metric.closedBall 0 1

def IsChord (n : ℕ) (s : Set ℂ) : Prop :=
  ∃ a b : ℂ, a ^ n = 1 ∧ b ^ n = 1 ∧ s = segment ℝ a b

def intersections (n : ℕ) : Set ℂ :=
  {z ∈ disk | ∃ s t : Set ℂ, IsChord n s ∧ IsChord n t ∧ s ≠ t ∧ z ∈ s ∧ z ∈ t}

noncomputable def proportion (n : ℕ) (U : Set ℂ) : ℝ :=
  ((intersections n ∩ U).ncard : ℝ) / (intersections n).ncard

theorem main :
    ∃ density : ℂ → ℝ≥0∞, Measurable density ∧
      let μ := volume.withDensity density
      IsProbabilityMeasure μ ∧ μ diskᶜ = 0 ∧
      ∀ U : Set ℂ, IsOpen U →
        Tendsto (fun n : ℕ ↦ proportion n (U ∩ disk)) atTop
          (nhds (μ (U ∩ disk)).toReal) := by
  sorry

end OMA.S_mo_460463
