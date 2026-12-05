import Mathlib

/-!
# Rank and lower-cover counts under interval isomorphism

Gaston Burrull, Nicolas Libedinsky, and Rodrigo Villegas, *Shape and
class of Bruhat Intervals: Towards a classification via Euclidean
geometry*, Lemma 2.2.
https://arxiv.org/abs/2507.14033

Bruhat intervals are finite graded posets by Lemma 2.1. Their grade
is Coxeter length relative to the lower endpoint. The order
isomorphism preserves that grade and the number of elements covered
by the upper endpoint. The statement uses the finite graded interval
structure from that lemma, which suffices for both conclusions.
-/

namespace OMA.S_arxiv_2507_14033

theorem main : ∀ (I J : Type) [PartialOrder I] [PartialOrder J]
    [BoundedOrder I] [BoundedOrder J] [Finite I] [Finite J]
    [GradeMinOrder ℕ I] [GradeMinOrder ℕ J] (e : I ≃o J),
    (∀ x : I, grade ℕ x = grade ℕ (e x)) ∧
    Nat.card { x : I // x ⋖ (⊤ : I) } = Nat.card { y : J // y ⋖ (⊤ : J) } := by
  sorry

end OMA.S_arxiv_2507_14033
