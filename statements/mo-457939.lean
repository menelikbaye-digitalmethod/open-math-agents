import Mathlib

namespace OMA.S_mo_457939

/-- Source: https://mathoverflow.net/questions/457939
A deterministic one-dimensional reduction: an integer path whose upward
steps are at most one and which visits both negative and positive values
arbitrarily late must hit zero arbitrarily late. Thus its singleton convex
hull meets the unit ball infinitely often. The probabilistic oscillation
hypotheses are assumed, not established for any random walk. -/
theorem main : ∀ (f : ℕ → ℤ) (step : ∀ n, f (n+1) ≤ f n + 1) (neg : ∀ N, ∃ i ≥ N, f i < 0) (pos : ∀ N, ∃ j ≥ N, 0 < f j),
    ∀ N, ∃ k ≥ N, f k = 0 := by
  sorry

end OMA.S_mo_457939
