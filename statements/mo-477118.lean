import Mathlib

/-!
# Two notions of power-associativity for loops

Following Groupprops, a magma is called power-associative when every element x
has a sequence of positive powers x^1 = x, x^2, x^3, ... with x^m * x^n = x^(m+n)
for all positive m and n. For a loop (a magma with a two-sided identity in which
left and right division are always uniquely possible) the stronger notion asks
for a sequence indexed by all integers, with x^1 = x and x^m * x^n = x^(m+n) for
all integers m and n. A loop has two-sided inverses when every x has a unique y
with x * y = e = y * x.

Question 1 asks whether a loop that is power-associative as a magma is
automatically power-associative as a loop. Question 2 asks the same under the
extra hypothesis that the loop has two-sided inverses.

This file states the negative answer to Question 2: it is not true that every
loop with two-sided inverses which is power-associative as a magma is
power-associative as a loop. A counterexample to Question 2 is in particular a
loop that is power-associative as a magma but not as a loop, so this also gives
the negative answer to Question 1.

Source: https://mathoverflow.net/questions/477118
-/

namespace OMA.S_mo_477118

/-- A loop: `1` is a two-sided identity and left and right division are uniquely
possible. -/
def IsLoop (L : Type) [Mul L] [One L] : Prop :=
  (∀ a : L, 1 * a = a) ∧ (∀ a : L, a * 1 = a) ∧
  (∀ a b : L, ∃! x : L, a * x = b) ∧ (∀ a b : L, ∃! y : L, y * a = b)

/-- Power-associativity in the magma sense: positive powers only. -/
def MagmaPowAssoc (L : Type) [Mul L] : Prop :=
  ∀ x : L, ∃ p : ℕ → L, p 1 = x ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → p m * p n = p (m + n)

/-- Power-associativity in the loop sense: powers indexed by all integers. -/
def LoopPowAssoc (L : Type) [Mul L] : Prop :=
  ∀ x : L, ∃ p : ℤ → L, p 1 = x ∧ ∀ m n : ℤ, p m * p n = p (m + n)

/-- Every element has a unique two-sided inverse. -/
def HasTwoSidedInverses (L : Type) [Mul L] [One L] : Prop :=
  ∀ x : L, ∃! y : L, x * y = 1 ∧ y * x = 1

/-- Negative answer to Question 2 (and hence to Question 1): the implication asked
about fails for some loop. -/
theorem main : ¬ (∀ (L : Type) [Mul L] [One L], IsLoop L → HasTwoSidedInverses L →
    MagmaPowAssoc L → LoopPowAssoc L) := by
  sorry

end OMA.S_mo_477118
