import Mathlib

/-!
# The shifted partial sums of the divergent series 1 + 2 + 3 + ...

The question considers the sequence `1/12 + ∑_{k=1}^n k` and observes that multiplying by `12`
turns it into the sequence of values of the polynomial `6 n^2 + 6 n + 1`.

This file formalizes exactly that observation: for every natural number `n`,
`12 * (1/12 + ∑_{k=1}^n k) = 6 n^2 + 6 n + 1` in the rationals. The question's actual
(open-ended) ask about arithmetic properties of the values of this polynomial is not formalized.

Source: https://mathoverflow.net/questions/410585
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_410585

theorem main : ∀ n : ℕ,
    12 * ((1 : ℚ) / 12 + ∑ k ∈ Finset.range n, ((k : ℚ) + 1)) = 6 * (n : ℚ) ^ 2 + 6 * n + 1 := by
  sorry

end OMA.S_mo_410585
