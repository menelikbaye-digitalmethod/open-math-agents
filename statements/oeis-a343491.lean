import Mathlib
/-
# A343491: representations of `n!` as a sum of three tetrahedral numbers

Source: https://oeis.org/A343491

The sequence counts the unordered representations of `n!` as a sum of
three tetrahedral numbers (`A000292`), where the index `0` is allowed,
so `tetra k = k * (k + 1) * (k + 2) / 6`.  The published terms begin
`1, 1, 1, 2, 2, 1, 2, 1, 3, 5, 2, 3, 6, 5`.

Conjecture (III): the numbers `n` with no such representation form a
finite sequence.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

An exact computation reproduced the published counts for `n = 1..14`,
and a direct search found representations for `n = 15` and `n = 16`.
The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a343491

/-- The `k`-th tetrahedral number. -/
def tetra (k : ℕ) : ℕ := k * (k + 1) * (k + 2) / 6

/-- `n` admits at least one representation of `n!` as a sum of three
tetrahedral numbers. -/
def hasRepresentation (n : ℕ) : Prop :=
  ∃ a b c : ℕ, Nat.factorial n = tetra a + tetra b + tetra c

/-- Conjecture: only finitely many `n` fail to have such a
representation. -/
theorem main :
    Set.Finite {n : ℕ | ¬ hasRepresentation n} := by
  sorry

end OMA.S_oeis_a343491
