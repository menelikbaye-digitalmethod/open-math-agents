import Mathlib

/-!
# Interior of fundamental domains of lattices in locally compact groups

Source: https://mathoverflow.net/questions/310108 (Ulrik, 7 September 2018)
Credit: @sobrien032

1. Given $G$ and $\Lambda$ as above, can we find always find a fundamental domain for $B$ in $\Lambda$ with non-empty interior?
2. If 1 is not true in general, what kind of (preferably as general as possible) conditions can we place on $G$ and $\Lambda$ for it to hold?

`main` states the affirmative answer to question 1 for every group and lattice in the post.
Question 2 asks for additional hypotheses only if the answer to question 1 is negative.
Unconditional existence settles the numbered questions with the original hypotheses.

Conventions:
* A locally compact abelian group is a commutative topological group with the usual Hausdorff
  convention. The lattice is a subgroup with the discrete subspace topology and compact
  topological quotient `G ⧸ Λ`.
* The preceding definition in the source fixes the intended meaning of the wording in question 1.
  `B` is a fundamental domain for `Λ` in `G`. It is measurable in the Borel σ-algebra on `G`,
  its interior in `G` is nonempty, and every `x : G` has a unique pair in `B × Λ` whose product
  is `x`.
* Relative compactness and the σ-compact, countable-lattice argument are background in the
  post. Ulrik's follow-up comment about every fundamental domain is a separate question.
  YCor settled the existence question in a comment at the source.
-/

open scoped MeasureTheory

namespace OMA.S_mo_310108

/-- Every lattice in a locally compact abelian group has a Borel fundamental domain with nonempty interior. -/
theorem main :
    ∀ (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] (Λ : Subgroup G) [CompactSpace (G ⧸ Λ)],
      IsDiscrete (Λ : Set G) →
      ∃ B : Set G, MeasurableSet[borel G] B ∧ (interior B).Nonempty ∧
        ∀ x : G, ∃! p : B × Λ, x = (p.1 : G) * (p.2 : G) := by
  sorry

end OMA.S_mo_310108
