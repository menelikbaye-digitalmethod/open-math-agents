import Mathlib

namespace OMA.S_mo_218546

/-- In the one-dimensional type-I case, the Cayley transform maps the
    open unit disk into the upper half-plane. This scalar result does not
    claim the higher-dimensional matrix-domain classification.
    Source: https://mathoverflow.net/questions/218546
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (z : ℂ) (hz : Complex.normSq z < 1),
    0 < (Complex.I * (1 + z) / (1 - z)).im := by
  sorry

end OMA.S_mo_218546
