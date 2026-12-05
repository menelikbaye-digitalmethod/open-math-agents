import Mathlib

/-!
# Every profinite group is a quotient of a profinite free group by a normal subgroup that is free profinite?

Source: https://mathoverflow.net/questions/286138
Credit: @yhay81

The question begins with the well-known fact that every group is a quotient of a free group by a
normal subgroup that is itself free: for every group `G` there is a short exact sequence
`1 → F' → F → G → 1` with `F` and `F'` free groups. It then asks (Q1) whether every profinite
group is a quotient of a free profinite group by a normal subgroup that is free profinite, and
(Q2) what can be said about the profinite groups that arise this way.

Stated here: the well-known fact about abstract groups. Freeness is Mathlib's `IsFreeGroup`, and
the exact sequence is expressed as a normal subgroup `N` of a free group `F` with `N` free and
`F ⧸ N ≅ G`.

Not stated here: the profinite questions Q1 and Q2 (an answer settles Q1 affirmatively using
Melnikov's theory of normal subgroups of free profinite groups).
-/

namespace OMA.S_mo_286138

/-- Every group is the quotient of a free group by a normal subgroup that is itself free. -/
theorem main :
    ∀ (G : Type) [Group G], ∃ (F : Type) (_ : Group F), IsFreeGroup F ∧
      ∃ (N : Subgroup F) (_ : N.Normal), IsFreeGroup N ∧ Nonempty (F ⧸ N ≃* G) := by
  sorry

end OMA.S_mo_286138
