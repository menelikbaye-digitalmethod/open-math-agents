import Mathlib

/-!
# Radon-Nikodym derivative as a limit of ratios (one-sided balls)

Source: https://mathoverflow.net/questions/231237
Credit: @artnoage

The source recalls that for measures F, G on the real line with F absolutely
continuous with respect to G, dF/dG(x) = lim_{h -> 0+} F(x-h, x+h) / G(x-h, x+h)
for G-almost every x, and asks whether the same holds with one-sided intervals
[x, x+h) in place of symmetric ones.

Modelling choices:
* F and G are measures on the reals (Borel sigma-algebra), both `SigmaFinite`
  (the source first says sigma-finite measures, and only parenthetically (or at
  least probability measures); this statement is the sigma-finite reading and
  does NOT cover the probability-measure case).
* F is absolutely continuous with respect to G (`F ≪ G`).
* The derivative is `F.rnDeriv G x`, which is defined only up to G-a.e. equality,
  so the claim is a G-almost-everywhere statement.
* The ratio is formed in the extended nonnegative reals,
  `F (Ico x (x+h)) / G (Ico x (x+h))`, with the Mathlib convention a / top = 0.
* The limit is taken along `h -> 0+` using `nhdsWithin 0 (Ioi 0)`, with target
  `nhds (F.rnDeriv G x)` in `ℝ≥0∞`.
* The statement asserts the positive claim of the source; it is false (counting
  measure on the rationals), so the proof file proves its negation.
-/

namespace OMA.S_mo_231237

open MeasureTheory Filter Set Topology
open scoped ENNReal

theorem main : ∀ F G : Measure ℝ, SigmaFinite F → SigmaFinite G → F ≪ G →
    ∀ᵐ x ∂G, Tendsto (fun h : ℝ => F (Set.Ico x (x + h)) / G (Set.Ico x (x + h)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (F.rnDeriv G x)) := by
  sorry

end OMA.S_mo_231237
