import Mathlib

/-!
# Sylvester-Lipschitz integrality: the cases k = 1 and k = 2

The question recalls the Sylvester-Lipschitz theorem: for every integer `a` and every
`k ∈ ℕ` (here `k ≥ 1`), the number `a^(k+1) (a^(2k) - 1) B_(2k) / (2k)` is an integer,
where `B_n` are the Bernoulli numbers. This file formalizes only the special cases
`k = 1` and `k = 2` of that stated fact (for all integers `a`), using Mathlib's
`bernoulli` (with `bernoulli 2 = 1/6`, `bernoulli 4 = -1/30`). The general theorem and the
requested combinatorial interpretation are not claimed.

Source: https://mathoverflow.net/questions/456764

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_456764

theorem main : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ a : ℤ, ∃ m : ℤ,
    (a : ℚ) ^ (k + 1) * ((a : ℚ) ^ (2 * k) - 1) * (bernoulli (2 * k) : ℚ) / (2 * k : ℚ) = m := by
  sorry

end OMA.S_mo_456764
