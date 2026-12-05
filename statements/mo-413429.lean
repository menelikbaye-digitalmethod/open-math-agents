import Mathlib

/-!
# Which results in probabilistic group theory generalize from finite groups to compact groups?

Source: https://mathoverflow.net/questions/413429
Credit: @zarnab222-dev

The source opens with: Let G be a finite group. It has been shown that: if the probability
that two randomly selected elements of G generate an abelian group is greater than 5/8, G is
abelian; it adds that this result is more often stated with two randomly selected elements
commute in place of generate an abelian group (two elements generate an abelian subgroup
exactly when they commute). This states that first result for every finite group, in the
commuting form, using Mathlib's commuting probability commProb G (the number of commuting
ordered pairs divided by |G|^2); abelian means that all elements commute.
-/

namespace OMA.S_mo_413429

theorem main : ∀ (G : Type) [Group G] [Finite G], (5 / 8 : ℚ) < commProb G →
    ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mo_413429
