import Mathlib

/-!
# Lower bound on the absolute value of a nonzero polynomial root

Saugata Basu and Sarah Percival, *Efficient computation of a semi-algebraic basis of
the first homology group of a semi-algebraic set*, Notation 10 and Lemma 3.
https://arxiv.org/abs/2107.08947

The lowest and highest nonzero exponents of the polynomial are q and p.
Any nonzero root has absolute value strictly greater than the reciprocal of
p + 1 times the sum of the squared coefficients normalized by the lowest coefficient.
-/

namespace OMA.S_arxiv_2107_08947

open Finset

theorem main : ∀ {K : Type*} [Field K] [LinearOrder K] (_hord : IsStrictOrderedRing K)
    (p q : ℕ) (a : ℕ → K) (x : K) (_hqp : q ≤ p)
    (_haq : a q ≠ 0) (_hap : a p ≠ 0) (_hx : x ≠ 0)
    (_hroot : ∑ i ∈ range (p - q + 1), a (q + i) * x ^ (q + i) = 0),
    ((p + 1 : K) * ∑ i ∈ range (p - q + 1), (a (q + i) / a q) ^ 2)⁻¹ < |x| := by
  sorry

end OMA.S_arxiv_2107_08947
