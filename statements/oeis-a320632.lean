import Mathlib

/-!
# A320632: Numbers k such that there exists a pair of factorizations of k into factors > 1
# where no factor of one divides any factor of the other

Source: https://oeis.org/A320632
Author of the entry: Gus Wiseman, Dec 08 2018.

Conjecture (from the entry): "Mats Granvik has conjectured that these are all the positive
integers k such that sigma_0(k) - 2 > (bigomega(k) - 1) * omega(k), where sigma_0 = A000005,
omega = A001221, and bigomega = A001222. - Gus Wiseman, Nov 12 2019"

Formalization notes.
* Offset 1. A factorization of k into factors > 1 is a multiset of natural numbers, each
  greater than 1, whose product is k (order of the factors does not matter).
* `InSeq k` says that there are two factorizations F and G of k such that no factor of F
  divides a factor of G and no factor of G divides a factor of F. They are required to be
  different; this only matters for k = 1, whose single factorization is empty.
* sigma_0(k) is the number of divisors `k.divisors.card`, bigomega is
  `ArithmeticFunction.cardFactors` and omega is `ArithmeticFunction.cardDistinctFactors`.
  The inequality is stated over the integers, since sigma_0(k) - 2 and bigomega(k) - 1 can
  be negative (k = 1).
* The conjecture says that, for positive k, `InSeq k` holds exactly when the inequality does.
-/

namespace OMA.S_oeis_a320632

/-- `F` is a factorization of `k` into factors greater than 1. -/
def IsFactorization (k : ℕ) (F : Multiset ℕ) : Prop :=
  (∀ x ∈ F, 1 < x) ∧ F.prod = k

/-- k is in A320632: two factorizations of k with no factor of one dividing a factor of the
other. -/
def InSeq (k : ℕ) : Prop :=
  ∃ F G : Multiset ℕ, IsFactorization k F ∧ IsFactorization k G ∧ F ≠ G ∧
    ∀ f ∈ F, ∀ g ∈ G, ¬ f ∣ g ∧ ¬ g ∣ f

theorem main : ∀ k : ℕ, 0 < k →
    (InSeq k ↔ ((k.divisors.card : ℤ) - 2 >
      ((ArithmeticFunction.cardFactors k : ℤ) - 1) * ArithmeticFunction.cardDistinctFactors k)) := by
  sorry

end OMA.S_oeis_a320632
