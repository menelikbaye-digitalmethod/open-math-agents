import Mathlib

/-!
# A conjectured identity s(n, m, k) = a(n + 1, m, k) for a family of integer sequences

The question defines `a(n, m, k) = (1/n) ∑_{j=0}^{n} [n + k j ≥ 0] C(n, j) C(n + k j, j - 1) (m - 1)^{j - 1}`
(the `j = 0` term vanishes because `C(·, -1) = 0`), and a sequence `c(·, m, k)` of nonnegative
integers with `c(0) = 1` and `c(m^p (m n + r)) = ∑_{j=0}^{p+k} c(m^j n)` for `1 ≤ r ≤ m - 1`,
and puts `s(n, m, k) = ∑_{j=0}^{m^n - 1} c(j, m, k)`. It conjectures `s(n, m, k) = a(n + 1, m, k)`.

This file formalizes this conjecture for the finite range `m ∈ {2, 3, 4}`, `k ∈ {0, 1}`,
`0 ≤ n ≤ 4` (the Iverson bracket is always true for `k ≥ 0`, so it is dropped, and the vanishing
`j = 0` term is dropped by shifting the summation index). The sequence `c` is an arbitrary function
`ℕ → ℕ` satisfying the stated defining equations. The general conjecture (all `n`, `m ≥ 2`,
`k ≥ -1`) and the question's further conjectures are not formalized.

Source: https://mathoverflow.net/questions/445534
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_445534

theorem main : ∀ m ∈ Finset.Icc 2 4, ∀ k ∈ Finset.range 2, ∀ c : ℕ → ℕ,
    c 0 = 1 →
    (∀ p n r : ℕ, 1 ≤ r → r < m →
      c (m ^ p * (m * n + r)) = ∑ j ∈ Finset.range (p + k + 1), c (m ^ j * n)) →
    ∀ n ∈ Finset.range 5,
      ((∑ j ∈ Finset.range (m ^ n), c j : ℕ) : ℚ) =
        (1 / ((n : ℚ) + 1)) *
          ∑ j ∈ Finset.range (n + 1),
            ((Nat.choose (n + 1) (j + 1) * Nat.choose (n + 1 + k * (j + 1)) j * (m - 1) ^ j : ℕ) : ℚ) := by
  sorry

end OMA.S_mo_445534
