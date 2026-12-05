import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Int.Basic

/-!
# Periodic configurations for elementary cellular automata

Source: https://mathoverflow.net/questions/198982
Credit: @yhay81

The source calls a configuration `w ∈ {0,1}^ℤ` periodic for an elementary cellular automaton
`L` if `L^(n)(w) = w` for some `n`, and asks for a description of the periodic configurations;
a comment asks about rule 90 in particular. An answer notes that under rule 90 "not all points
are periodic under this rule; see the configuration which is ON only at a single cell". That
claim is stated here. Rule 90 replaces each cell by the exclusive or of its two neighbours,
`(L w)(i) = w(i-1) xor w(i+1)`; configurations are maps `ℤ → Bool` (`true` is ON). The claim
is that `L^(n)(δ) ≠ δ` for every `n ≥ 1`, where `δ` is ON exactly at cell `0` (`n = 0` is
excluded, since `L^(0)` is the identity).

Not stated here: the rest of the answers (density of the periodic points of rule 90, the
algebraic description of its periodic points, and the remarks on rule 110).
-/

namespace OMA.S_mo_198982

/-- Elementary cellular automaton rule 90: `(L w)(i) = w(i-1) xor w(i+1)`. -/
def rule90 (w : ℤ → Bool) : ℤ → Bool := fun i => xor (w (i - 1)) (w (i + 1))

/-- The configuration that is ON only at cell `0`. -/
def single : ℤ → Bool := fun i => decide (i = 0)

/-- The single-cell configuration is not periodic under rule 90. -/
theorem main : ∀ n : ℕ, 1 ≤ n → rule90^[n] single ≠ single := by
  sorry

end OMA.S_mo_198982
