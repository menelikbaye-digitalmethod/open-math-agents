import Mathlib

namespace OMA.S_arxiv_2308_08907

/-- Theorem 2.21 of Deepa Antony, Rupam Barman, Stevan Gajović and Daniel
Širola, *On p-adic denseness of quotients of values of integral forms*
(https://arxiv.org/abs/2308.08907). For every field (K), the ring (K[T])
satisfies Schur's property: the values of any positive-degree polynomial
over (K[T]) have infinitely many monic irreducible divisors. Applying
this to the identity polynomial also gives infinitely many nonzero prime
ideals of (K[T]). -/
theorem main :
    ∀ (K : Type*) [Field K] (f : Polynomial (Polynomial K)), 0 < f.natDegree →
      Set.Infinite {p : Polynomial K | p.Monic ∧ Irreducible p ∧
        ∃ a : Polynomial K, p ∣ f.eval a} := by
  sorry

end OMA.S_arxiv_2308_08907
