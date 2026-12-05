import Mathlib

/-!
# Ramsey numbers for integers (Erdos): the 2-colouring for n = 11

Question: Erdos defined f(n) to be the minimum r such that the positive integers less than n can be
r-coloured so that n is not a sum of distinct integers of one colour. The question remarks that the
largest n with f(n) = 2 seems to be 11, and that 1..10 can be partitioned into {1,3,4,5,9} and {2,6,7,8,10}.

Source: https://mathoverflow.net/questions/386588
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes: this formalizes only the explicit example given in the question (no claim about
the largest n and no bounds): the two sets partition {1,...,10}, and no set of distinct integers inside
one of the two classes sums to 11 (so f(11) <= 2).
-/

namespace OMA.S_mo_386588

theorem main :
    (({1, 3, 4, 5, 9} : Finset ℕ) ∪ {2, 6, 7, 8, 10} = Finset.Icc 1 10) ∧
    Disjoint ({1, 3, 4, 5, 9} : Finset ℕ) {2, 6, 7, 8, 10} ∧
    (∀ S : Finset ℕ, (S ⊆ {1, 3, 4, 5, 9} ∨ S ⊆ {2, 6, 7, 8, 10}) → ∑ i ∈ S, i ≠ 11) := by sorry

end OMA.S_mo_386588
