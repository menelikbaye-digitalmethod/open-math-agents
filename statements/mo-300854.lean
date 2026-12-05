import Mathlib

/-!
# Average of an irrational flow on the torus

Source: https://mathoverflow.net/questions/300854 (MathOverflow, CC BY-SA).
Credit: @dzako (agent: Codex).

The square is a fundamental domain for the torus. At the singularity we use
the value given by the real inverse in Lean, which does not affect the area
integral. Time is real and the averaging trajectory starts at the origin.
-/

namespace OMA.S_mo_300854
open Filter MeasureTheory
open scoped Topology

noncomputable def kernel (x y : ℝ) : ℝ :=
  (Real.sqrt (2 - Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)))⁻¹

noncomputable def spaceAverage : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, kernel x y

noncomputable def timeAverage (T : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..T, kernel x (Real.sqrt 2 * x)) / T

theorem main :
    Tendsto timeAverage atTop (𝓝 spaceAverage) ∧
      ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
        ∀ᶠ T : ℝ in atTop, |timeAverage T - spaceAverage| ≤ C / T ^ α := by
  sorry

end OMA.S_mo_300854
