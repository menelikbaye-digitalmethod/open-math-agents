import Mathlib

/-!
# A power series with a polynomial inverse need not have nilpotent higher coefficients

Title of the post: 'Can one characterize power series that have polynomial inverses?'.

Source: https://mathoverflow.net/questions/312145

The posing sentences, quoted from the post (TeX as posted):

'Let $A$ be a commutative ring with unit and let $f(T):=\sum_{k=0}^\infty a_k T^k \in A[[T]]$ be a power
series.'

'Furthermore one might be inclined to conjecture for general $f=\sum_{k=0}^\infty a_k T^k$ that one needs
$a_1, a_2, \ldots \in \operatorname{nil}A$ , but this is clearly false as the simplest example
$$ \frac{1}{1-T} = \sum_{k=0}^\infty T^k $$ shows.'

Reading choices.
* A is any nontrivial commutative ring with unit (over the zero ring every element is nilpotent and the
  conjectured condition holds trivially).
* '$1/f \in A[T]$' is read as: f · p = 1 in `PowerSeries A` for some polynomial p, viewed as a power series.
* 'one needs $a_1, a_2, \ldots \in \operatorname{nil}A$' is the condition that every coefficient a_k with k ≥ 1
  is nilpotent. The post's claim that this conjecture is false is stated for every such A: some f with a
  polynomial inverse does not satisfy the condition (the post's example is f = ∑ T^k = 1/(1 - T)).
* The post's question (a characterization of all f with 1/f ∈ A[T]) is not formalized.

When this statement was written the page had no answers.
-/

namespace OMA.S_mo_312145

theorem main : ∀ (A : Type) [CommRing A] [Nontrivial A],
    ∃ f : PowerSeries A, (∃ p : Polynomial A, f * (p : PowerSeries A) = 1) ∧
      ¬ ∀ k : ℕ, 1 ≤ k → IsNilpotent (PowerSeries.coeff k f) := by
  sorry

end OMA.S_mo_312145
