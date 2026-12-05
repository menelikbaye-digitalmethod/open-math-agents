import Mathlib

/-!
# Is every supersmooth function a local polynomial?

Source: https://mathoverflow.net/questions/182423
Credit: @Halldon

This states the separate Baire question. For every sequence of real weights,
the weighted iterated derivatives tend to zero on a comeagre subset of the
open interval. The conclusion says that the open subintervals on which the
function agrees with a polynomial have dense union. Second countability of
the interval gives the equivalent countable collection formulation.

The separate Lebesgue question and the request for higher-dimensional
generalizations are left out.
-/

namespace OMA.S_mo_182423

open Set Filter
open scoped Topology ContDiff

theorem main : ∀ (c d : ℝ) (f : ℝ → ℝ), c < d →
    ContDiffOn ℝ ∞ f (Ioo c d) →
    (∀ a : ℕ → ℝ, ∀ᶠ x : Ioo c d in residual (Ioo c d),
      Tendsto (fun n => a n * iteratedDerivWithin n f (Ioo c d) x) atTop (𝓝 0)) →
    Dense {x : Ioo c d | ∃ (a b : ℝ) (p : Polynomial ℝ),
      (x : ℝ) ∈ Ioo a b ∧ Ioo a b ⊆ Ioo c d ∧ EqOn f p.eval (Ioo a b)} := by
  sorry

end OMA.S_mo_182423
