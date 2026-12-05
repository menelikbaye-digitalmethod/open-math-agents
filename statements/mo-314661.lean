import Mathlib

/-!
# Labelled versus unlabelled random trees: a property with probabilities tending to 0 and 1

Source: https://mathoverflow.net/questions/314661

Let `T₁(n)` be a uniformly random labelled tree on `n` vertices and `T₂(n)` a uniformly random
unlabelled tree on `n` vertices (that is, a uniformly random isomorphism class of trees on `n`
vertices). The question asks for graph properties that are much more frequent in one model than
in the other, and in particular: can one of the two probabilities tend to `0` while the other
tends to `1`?

The informal requirement that the property be natural cannot be made precise, so we formalize
the definite question for an arbitrary graph property, i.e. an isomorphism invariant predicate
on graphs. The answer on MathOverflow points to the number of leaves: a random labelled tree
has about `n / e` leaves, while a random unlabelled tree has noticeably more, so a threshold on
the number of leaves separates the two models.

Conventions.
* Labelled trees on `n` vertices are the simple graphs `G` on `Fin n` with `G.IsTree`; the
  labelled probability of `P` is the proportion of them satisfying `P`.
* Unlabelled trees are the isomorphism classes of such graphs. To avoid quotients, we count a
  class by giving each labelled tree `G` the weight `1 / k`, where `k` is the number of labelled
  trees on `Fin n` isomorphic to `G` (the size of its class). Summing these weights over a union
  of classes gives exactly the number of those classes. The unlabelled probability of `P` is the
  weighted proportion.
* A property is a family `P n` of predicates on `SimpleGraph (Fin n)` that is invariant under
  graph isomorphism.

The statement: there is such a property for which, as `n → ∞`, one probability tends to `0`
and the other tends to `1`.
-/

namespace OMA.S_mo_314661

open Classical

/-- The labelled trees on the vertex set `Fin n`. -/
noncomputable def trees (n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter fun G => G.IsTree

/-- The number of labelled trees on `Fin n` isomorphic to `G` (the size of its isomorphism
class). -/
noncomputable def classSize {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((trees n).filter fun H => Nonempty (G ≃g H)).card

/-- Probability that a uniformly random labelled tree on `n` vertices satisfies `Q`. -/
noncomputable def probLabelled (n : ℕ) (Q : SimpleGraph (Fin n) → Prop) : ℝ :=
  (((trees n).filter Q).card : ℝ) / ((trees n).card : ℝ)

/-- Probability that a uniformly random unlabelled tree (isomorphism class of trees) on `n`
vertices satisfies the isomorphism invariant predicate `Q`: the number of classes satisfying
`Q` divided by the number of all classes, each class counted via the weights `1 / classSize`. -/
noncomputable def probUnlabelled (n : ℕ) (Q : SimpleGraph (Fin n) → Prop) : ℝ :=
  (∑ G ∈ (trees n).filter Q, (1 : ℝ) / (classSize G : ℝ)) /
    (∑ G ∈ trees n, (1 : ℝ) / (classSize G : ℝ))

theorem main :
    ∃ P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop,
      (∀ (n : ℕ) (G H : SimpleGraph (Fin n)), Nonempty (G ≃g H) → (P n G ↔ P n H)) ∧
      ((Filter.Tendsto (fun n => probLabelled n (P n)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun n => probUnlabelled n (P n)) Filter.atTop (nhds 1)) ∨
        (Filter.Tendsto (fun n => probLabelled n (P n)) Filter.atTop (nhds 1) ∧
          Filter.Tendsto (fun n => probUnlabelled n (P n)) Filter.atTop (nhds 0))) := by
  sorry

end OMA.S_mo_314661
