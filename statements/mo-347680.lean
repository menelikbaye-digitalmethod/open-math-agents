import Mathlib

/-!
# The Lorentzian Hadwiger–Nelson problem

Source: https://mathoverflow.net/questions/347680
Credit: @petepp2

Consider the graph on `ℝ²` with an edge between `(x, y)` and `(x', y')` whenever
`(x' - x)² - (y' - y)² = 1`, and let `χ_L` be its chromatic number. Main question: is `χ_L` finite?
(The poser shows `χ_L ≥ 3` and faintly suspects `χ_L = ∞`.)

We state the poser's suspicion: no colouring of `ℝ²` with finitely many colours avoids
monochromatic Lorentzian unit pairs.
-/

namespace OMA.S_mo_347680

/-- MathOverflow 347680: the Lorentzian unit-distance graph of `ℝ²` has infinite chromatic
number. -/
theorem main : ∀ (n : ℕ) (c : ℝ × ℝ → Fin n),
    ∃ p q : ℝ × ℝ, (q.1 - p.1) ^ 2 - (q.2 - p.2) ^ 2 = 1 ∧ c p = c q := by
  sorry

end OMA.S_mo_347680
