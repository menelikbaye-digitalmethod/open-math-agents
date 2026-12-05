import Mathlib

/-!
# Complexity of natural numbers: every n has a stable multiple 3^a n

Source: https://arxiv.org/abs/2302.06224
Credit: @JeremyDevs

The abstract states: "The complexity ‖n‖ of a natural number is the least number of 1 needed to
represent n using the 5 symbols (, ), *, +, 1. A natural number n is called stable if
‖3^k n‖ = ‖n‖ + 3k. For each natural number n, the number 3^a n is stable for some a ≥ 0, ..."

This file formalizes that last sentence: for every natural number n ≥ 1 there is a ≥ 0 such that
3^a n is stable. The results on the closure of the fractions n / 3^⌊‖n‖_st / 3⌋ (self-similarity,
well-ordering, arithmetical properties) and the posed unicity question are not part of this
statement.

Conventions:
* An expression built from 1, + and * (parentheses are implicit in the tree structure) is the
  inductive type `Expr`; `Expr.eval` is its value and `Expr.ones` the number of 1s it uses.
* `cx n` (the complexity ‖n‖) is the least number of 1s over all expressions of value n
  (`sInf`; every n ≥ 1 has such an expression, so the infimum is attained for n ≥ 1).
* Natural numbers here are the positive integers (n ≥ 1), as complexity is defined only there.
* Stable: `∀ k, cx (3^k * m) = cx m + 3 * k`, i.e. the identity holds for every k ≥ 0.
-/

namespace OMA.S_arxiv_2302_06224

/-- Arithmetic expressions built from the constant 1 with + and *. -/
inductive Expr : Type
  | one : Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

/-- The value of an expression. -/
def Expr.eval : Expr → ℕ
  | .one => 1
  | .add a b => a.eval + b.eval
  | .mul a b => a.eval * b.eval

/-- The number of 1s used in an expression. -/
def Expr.ones : Expr → ℕ
  | .one => 1
  | .add a b => a.ones + b.ones
  | .mul a b => a.ones + b.ones

/-- The integer complexity ‖n‖: the least number of 1s in an expression of value n. -/
noncomputable def cx (n : ℕ) : ℕ :=
  sInf {k | ∃ e : Expr, e.eval = n ∧ e.ones = k}

/-- `m` is stable: ‖3^k m‖ = ‖m‖ + 3k for every k ≥ 0. -/
def IsStable (m : ℕ) : Prop :=
  ∀ k : ℕ, cx (3 ^ k * m) = cx m + 3 * k

/-- For every natural number n ≥ 1 there is a ≥ 0 with 3^a n stable. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ a : ℕ, IsStable (3 ^ a * n) := by
  sorry

end OMA.S_arxiv_2302_06224
