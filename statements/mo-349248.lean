import Mathlib

/-!
# Sums of m-th powers of consecutive terms of an arithmetic progression, m >= 4

The question asks whether `∑_{q=0}^{u} (n + q d)^m ≠ a^m` for all natural numbers `n, u, d, a`
and every exponent `m ≥ 4`. The asker reports a computer search over
`1 ≤ n ≤ 60`, `1 ≤ u ≤ 10`, `1 ≤ d ≤ 20`, `1 ≤ a ≤ 100`, `4 ≤ m ≤ 10` that found no counterexample.

This file formalizes exactly that finite range: for all `n, u, d, a, m` in the stated ranges,
`∑_{q=0}^{u} (n + q d)^m ≠ a^m`. The general claim (all natural numbers, all `m ≥ 4`) is not
formalized.

Source: https://mathoverflow.net/questions/349248
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_349248

theorem main : ∀ n ∈ Finset.Icc 1 60, ∀ u ∈ Finset.Icc 1 10, ∀ d ∈ Finset.Icc 1 20,
    ∀ a ∈ Finset.Icc 1 100, ∀ m ∈ Finset.Icc 4 10,
      ∑ q ∈ Finset.range (u + 1), (n + q * d) ^ m ≠ a ^ m := by
  sorry

end OMA.S_mo_349248
