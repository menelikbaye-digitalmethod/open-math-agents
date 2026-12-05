import Mathlib

/-!
# Euclides' sieve: the closure of {1} is {1, 2, 3, 7, 43}

Source: https://mathoverflow.net/questions/297733
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question defines the "Euclides" closure of a set of naturals: repeatedly take products of
elements of the set and add those products plus 1 that are prime. It states, as an example, that
starting from {1} one adds 2, 3, 7, 43 and that "that is all".

Formalization notes:
* Only this explicit example is formalized (the closure of {1}); the open question about the closure
  of the multiset {2, 2} is NOT formalized.
* The closure is the inductive predicate `Reach`: 1 is reached, and for every nonempty finite set `T`
  of reached numbers whose product plus 1 is prime, that prime is reached. Products are taken over
  sets of distinct elements (as in the example: with repeated factors, 2*2+1 = 5 would also be
  added, contradicting the example).
* The statement says the reached numbers are exactly 1, 2, 3, 7, 43.
-/

namespace OMA.S_mo_297733

inductive Reach : ℕ → Prop
  | base : Reach 1
  | step (T : Finset ℕ) (hne : T.Nonempty) (h : ∀ x ∈ T, Reach x)
      (hp : (∏ x ∈ T, x + 1).Prime) : Reach (∏ x ∈ T, x + 1)

theorem main : ∀ n : ℕ, Reach n ↔ n ∈ ({1, 2, 3, 7, 43} : Finset ℕ) := by sorry

end OMA.S_mo_297733
