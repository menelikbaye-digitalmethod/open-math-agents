import Mathlib
/-! # A dependent and discrete version of the Komlós-Major-Tusnády theorem
https://mathoverflow.net/questions/257788

Negative answer without a sampling-fraction assumption: on the unbounded family
`n = 2*k`, `m = n-1`, every coupling has a fixed positive probability of error
greater than one, even at a single time. We only need the midpoint marginal of
the standard Brownian bridge, so the obstruction applies to any process with
that marginal. -/
namespace OMA.S_mo_257788
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

abbrev Coloring (m n : ℕ) := {s : Finset ℕ // s ⊆ Finset.Icc 1 n ∧ s.card = m}

noncomputable def empirical {m n : ℕ} (s : Coloring m n) (t : ℝ) : ℝ :=
  Real.sqrt m * (((s.val ∩ Finset.Icc 1 ⌊t * n⌋₊).card : ℝ) / m - t)

theorem main : ∃ p : ℝ≥0∞, 0 < p ∧ ∀ (k : ℕ) (_ : 0 < k)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Ω → Coloring (2*k-1) (2*k))
    (_ : ∀ s, MeasurableSet (C ⁻¹' {s}))
    (_ : ∀ s t, μ (C ⁻¹' {s}) = μ (C ⁻¹' {t}))
    (B : ℝ → Ω → ℝ) (_ : Measurable (B (1/2)))
    (_ : μ.map (B (1/2)) = gaussianReal 0 (1/4)),
    p ≤ μ {ω | 1 < |empirical (C ω) (1/2) - B (1/2) ω|} := by sorry
end OMA.S_mo_257788
