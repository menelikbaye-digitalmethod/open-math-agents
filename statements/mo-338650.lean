import Mathlib

/-!
# Integer complexity generalization

Source: https://mathoverflow.net/questions/338650
Credit: @yhay81

The complexity `‖n‖` of a positive integer `n` is the smallest number of ones needed to
write `n` using addition, multiplication and parentheses (no concatenation of ones). The
question recalls the known bounds `3 log₃ n ≤ ‖n‖ ≤ 3 log₂ n` before asking about a
generalization to other digit sets and hyperoperations.

Those bounds are stated here, with expressions built from `1`, `+` and `·`, and `ones e`
the number of ones in `e`. The lower bound says every expression `e` for `n` uses at least
`3 log₃ n` ones (so the minimum `‖n‖` does too). The upper bound says some expression for
`n` uses at most `3 log₂ n` ones; it is stated for `n ≥ 2`, since for `n = 1` the right-hand
side is `0` while `‖1‖ = 1`.

Not stated here: the optimality of the lower bound, the open problem of improving the upper
bound, and the generalization `‖n‖ʰ_A` that the question is about.
-/

namespace OMA.S_mo_338650

/-- Expressions built from the digit `1` with addition and multiplication. -/
inductive Expr : Type
  | one : Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

/-- The value of an expression. -/
def Expr.eval : Expr → ℕ
  | .one => 1
  | .add a b => a.eval + b.eval
  | .mul a b => a.eval * b.eval

/-- The number of ones in an expression. -/
def Expr.ones : Expr → ℕ
  | .one => 1
  | .add a b => a.ones + b.ones
  | .mul a b => a.ones + b.ones

theorem main :
    (∀ e : Expr, 3 * Real.logb 3 (e.eval : ℝ) ≤ (e.ones : ℝ)) ∧
      ∀ n : ℕ, 2 ≤ n → ∃ e : Expr, e.eval = n ∧ (e.ones : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) := by
  sorry

end OMA.S_mo_338650
