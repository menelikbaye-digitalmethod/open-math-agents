import Mathlib

/-!
# Boundary layer of an interval

For Ω=(0,L) in ℝ, the distance from x∈Ω to the boundary {0,L} is
min(|x|,|x-L|). If 0≤r≤L/2, the Lebesgue measure of the boundary
layer at distance less than r is exactly 2r. This is the one-dimensional
interval case of the boundary-layer estimate asked about in the question.

Source: https://mathoverflow.net/questions/380342
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_380342

open MeasureTheory

theorem main : ∀ L r : ℝ, 0 ≤ r → 2*r ≤ L →
    volume {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x-L| < r} = ENNReal.ofReal (2*r) := by sorry

end OMA.S_mo_380342