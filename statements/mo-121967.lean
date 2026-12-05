import Mathlib

/-!
# Construct a topologically $\infty$-dimensional separable metric space.

Source: https://mathoverflow.net/questions/121967
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The question (MathOverflow 121967, stated there as an open problem going back to about 1960): Does
there exist a separable metric space `X` such that the following two conditions hold: `|X| ≥ 2`;
for every closed `A ⊆ X` such that `X \ A` is disconnected, there exists `Y ⊆ A` homeomorphic to
`X`?

The question has no answer on the site. We state the affirmative answer (such a space exists); a
refutation of this statement would answer the question in the negative.

Conventions.
* `X` is a type with a metric space structure whose topology is separable (`SeparableSpace`).
* `|X| ≥ 2` is `Nontrivial X`.
* `X \ A` is disconnected is read as: the complement of `A` is not preconnected, that is, it can
  be separated by two open sets. With this reading the empty complement (`A = X`) is not counted
  as disconnected; counting it would change nothing, because then `Y = X` works.
* `Y ⊆ A` homeomorphic to `X` means a subset `Y` of `A` which, with the subspace topology, admits
  a homeomorphism onto `X`.
-/

namespace OMA.S_mo_121967

/-- There is a separable metric space with at least two points in which every closed set with
disconnected complement contains a homeomorphic copy of the whole space. -/
theorem main : ∃ (X : Type) (_ : MetricSpace X),
    TopologicalSpace.SeparableSpace X ∧ Nontrivial X ∧
      ∀ A : Set X, IsClosed A → ¬ IsPreconnected Aᶜ →
        ∃ Y : Set X, Y ⊆ A ∧ Nonempty (Y ≃ₜ X) := by
  sorry

end OMA.S_mo_121967
