import Mathlib

/-!
# Five over n as a sum of four unit fractions (finite range)

The question asks about writing a/n as a sum of k < a unit fractions (generalizing the
Erdos-Straus conjecture), and in particular whether 5/n = 1/x_1 + 1/x_2 + 1/x_3 + 1/x_4 is
always solvable. We formalize the finite special case a = 5, k = 4: for every 2 <= n <= 100
there are positive integers x_1, ..., x_4 with 5/n = 1/x_1 + 1/x_2 + 1/x_3 + 1/x_4.
(The unbounded question is not formalized.)

Source: https://mathoverflow.net/questions/212865
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_212865

theorem main : ∀ n : ℕ, 2 ≤ n → n ≤ 100 →
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      (5 : ℚ) / n = 1 / a + 1 / b + 1 / c + 1 / d := by
  sorry

end OMA.S_mo_212865
