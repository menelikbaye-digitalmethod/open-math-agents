import Mathlib

/-!
Source: https://mathoverflow.net/questions/261343
Formalization: AI-generated with Codex, submitted by @Genbox.

For a degree-one real polynomial, a root lies in (-r,r) exactly when
|a₀| < r|a₁|. This gives the coefficient region whose probability is
asked for in the n=1 real-root case; it does not evaluate that probability.
-/

namespace OMA.S_mo_261343

theorem main : ∀ (a₀ a₁ r : ℝ), a₁ ≠ 0 →
    ((∃ x : ℝ, |x| < r ∧ a₁*x + a₀ = 0) ↔ |a₀| < r * |a₁|) := by
  sorry

end OMA.S_mo_261343