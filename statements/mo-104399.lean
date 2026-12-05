import Mathlib

/-!
# Euler's divergent series in `ℚ_p`

The question considers `∑_{n ≥ 0} (-1)^n n!` and recalls that for every prime `p` this series
converges in `ℚ_p`, with sum `s_p ∈ ℚ_p`.

This file formalizes exactly that recalled fact: for every prime `p` the series
`∑ (-1)^n n!` has a sum in `ℚ_[p]` (as an unconditional `HasSum`, which in the non-archimedean
setting is equivalent to convergence of the partial sums). The question's actual ask (a relation
between the numbers `s_p` for different `p` and the real Borel sum `s_∞`) is not formalized.

Source: https://mathoverflow.net/questions/104399
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_104399

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    ∃ s : ℚ_[p], HasSum (fun n : ℕ => (-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])) s := by
  sorry

end OMA.S_mo_104399
