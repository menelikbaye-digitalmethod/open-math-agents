import Mathlib

/-!
# General lower bound on the number of subgroups of a finite group

Source: https://mathoverflow.net/questions/405065
Credit: @faddat

The question: given a positive integer n, are there any non-trivial lower bounds on the number of
subgroups of a group of order n? Some more specific thinking: we know that in the case of cyclic
groups, the number of subgroups is equal to the number of divisors of the number of elements in
the group. Among all groups of the same order, does the cyclic group have the smallest number of
subgroups? To put it another way, is it true that any group of order n has at least d(n)
subgroups, where d(n) is the number of divisors of n?

We formalise the precise claim asked: every finite group G has at least d(|G|) subgroups, where
d is the number-of-divisors function.

Interpretation choices.
* The order of G is `Nat.card G`, and d(n) is `(Nat.divisors n).card`.
* The number of subgroups is `Nat.card (Subgroup G)`; all subgroups are counted (including the
  trivial subgroup and G itself), exactly as for the cyclic group, which has d(n) subgroups.
-/

namespace OMA.S_mo_405065

/-- A finite group of order n has at least d(n) subgroups. -/
theorem main : ∀ (G : Type*) [Group G] [Finite G],
    (Nat.card G).divisors.card ≤ Nat.card (Subgroup G) := by
  sorry

end OMA.S_mo_405065
