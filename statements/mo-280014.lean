import Mathlib

/-!
# Minimal transversals of a linear family with countably many infinite members

Source: https://mathoverflow.net/questions/280014
Credit: @t1c1

The asker takes a family L of subsets of a set S in which two distinct members share at most one
point, and asks for a set M that meets every member while no set M minus a point of M does.
main states the special case where only countably many members of L are infinite (this covers
every countable S). Members are nonempty (an empty member can never be met), S need not be
infinite, and the minimality condition says that some member misses M minus m.
-/

namespace OMA.S_mo_280014

theorem main : ∀ (S : Type) (L : Set (Set S)),
    (∀ A ∈ L, A.Nonempty) →
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Subsingleton) →
    {A ∈ L | A.Infinite}.Countable →
    ∃ M : Set S, (∀ A ∈ L, (A ∩ M).Nonempty) ∧ ∀ m ∈ M, ∃ A ∈ L, A ∩ (M \ {m}) = ∅ := by
  sorry

end OMA.S_mo_280014
