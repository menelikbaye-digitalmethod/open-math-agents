import Mathlib

/-!
# Minimum of `k⁻¹ (j - t) mod p`: the worked special case from the question

The question considers `i = k⁻¹ · (j - t) (mod p)` for a prime `p`, with `j ≤ m` and `m < k`,
and asks how to find the minimum value of `i` without searching over `j`.
This file formalizes only the worked example stated in the question: `p = 7`, `t = 3`,
`k = 3`, `m = 2`. There `j = 1` gives `i = 4`, `j = 2` gives `i = 2`, and the minimum
value of `i` is `2`. Here `i j` is computed in `ZMod 7` and compared through its
representative in `{0, ..., 6}`; the minimum is taken over all `j` with `j ≤ 2`
(which includes `j = 0`). The general question is not claimed.

Source: https://mathoverflow.net/questions/235529

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_235529

theorem main : let i : ℕ → ZMod 7 := fun j => (3 : ZMod 7)⁻¹ * ((j : ZMod 7) - 3)
    (i 1).val = 4 ∧ (i 2).val = 2 ∧ (∃ j : ℕ, j ≤ 2 ∧ (i j).val = 2) ∧
      ∀ j : ℕ, j ≤ 2 → 2 ≤ (i j).val := by sorry

end OMA.S_mo_235529
