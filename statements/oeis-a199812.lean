import Mathlib

/-!
# OEIS A199812: values of parenthesized ordinal towers `ω^ω^⋯^ω`

Source: https://oeis.org/A199812
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of distinct values taken by `ω^ω^⋯^ω` (with `n` copies of the first
transfinite ordinal `ω`) when parentheses are inserted in all possible ways. Conjecture (OEIS
entry): `a(n) ~ c · dⁿ · n^(-3/2)` with `c = 0.664861…` and `d = A051491 = 2.955765…`.

Conventions:
* Parenthesizations are full binary trees with `n` leaves; a leaf is `ω` and a node `(s, t)` is
  ordinal exponentiation `s ^ t`.
* The constants are read from their quoted digits: `0.664861 ≤ c < 0.664862` and
  `2.955765 ≤ d < 2.955766`; `~` is `Asymptotics.IsEquivalent`.
-/

namespace OMA.S_oeis_a199812

open Filter Asymptotics

/-- Full binary trees. -/
inductive Tree
  | leaf : Tree
  | node : Tree → Tree → Tree

/-- Number of leaves. -/
def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .node s t => s.leaves + t.leaves

/-- Value of a parenthesization: leaves are `ω`, nodes are exponentiation. -/
noncomputable def Tree.val : Tree → Ordinal.{0}
  | .leaf => Ordinal.omega0
  | .node s t => s.val ^ t.val

/-- `a(n)`: number of distinct values over parenthesizations with `n` leaves. -/
noncomputable def a (n : ℕ) : ℕ := (Tree.val '' {t : Tree | t.leaves = n}).ncard

/-- `a(n) ~ c dⁿ n^(-3/2)`. -/
theorem main : ∃ c d : ℝ, 0.664861 ≤ c ∧ c < 0.664862 ∧ 2.955765 ≤ d ∧ d < 2.955766 ∧
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n => c * d ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
  sorry

end OMA.S_oeis_a199812
