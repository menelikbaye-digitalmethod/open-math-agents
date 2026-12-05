import Mathlib

/-!
# Numbers with square-sum divisors

A positive integer has square-sum divisors if it has at least two (distinct) divisors whose sum
is a perfect square. The question states that `6` has this property (`1 + 3 = 2^2`), that `10`
does not, and that the numbers `3, 8, 14, 20, 34, 35, 46, 55, 62, 94, 95, 130, 142, 143, 155, 158`
are the "trivial generators": all their multiples have the property.

This file formalizes the finite part of these claims: `6` has the property, `10` does not, and
for every `n` with `1 ≤ n ≤ 160` the property holds for `n` while failing for every proper
divisor of `n` exactly when `n` is in the displayed list (so the list is the set of minimal
elements of the property below 161, and by upward closure under multiples it generates the
property there). It does not formalize the density question (the limit of `f(n)/n`).

Source: https://mathoverflow.net/questions/442684
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_442684

/-- `n` has at least two distinct divisors whose sum is a perfect square. -/
def SqSum (n : ℕ) : Prop :=
  ∃ a ∈ n.divisors, ∃ b ∈ n.divisors, a < b ∧ IsSquare (a + b)

theorem main :
    SqSum 6 ∧ ¬ SqSum 10 ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 160 →
      ((SqSum n ∧ ∀ m ∈ n.properDivisors, ¬ SqSum m) ↔
        n ∈ [3, 8, 14, 20, 34, 35, 46, 55, 62, 94, 95, 130, 142, 143, 155, 158]) := by
  sorry

end OMA.S_mo_442684
