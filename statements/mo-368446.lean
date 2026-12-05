import Mathlib

/-!
# On sum_{k=1}^n k^3 = x^3 + y^3 with x, y >= 1

Source: https://mathoverflow.net/questions/368446
Credit: @JeremyDevs

Question (MathOverflow 368446, 2020; related to OEIS A269839). Consider the solutions of
`∑_{k=1}^n k^3 = x^3 + y^3` with `x, y ≥ 1` (the largest solution found by the asker has
`n = 524^3`). Question: can there be infinitely many solutions to this Diophantine equation?

`main` states that there are infinitely many `n` for which the equation is solvable.

Conventions:
* Infinitely many solutions is rendered as: the set of `n` admitting `x, y ≥ 1` with
  `∑_{k=1}^n k^3 = x^3 + y^3` is infinite (for each `n` there are only finitely many `x, y`).
-/

namespace OMA.S_mo_368446

/-- There are infinitely many `n` such that `1^3 + ⋯ + n^3 = x^3 + y^3` for some `x, y ≥ 1`. -/
theorem main : Set.Infinite {n : ℕ | ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧
    ∑ k ∈ Finset.Icc 1 n, k ^ 3 = x ^ 3 + y ^ 3} := by
  sorry

end OMA.S_mo_368446
