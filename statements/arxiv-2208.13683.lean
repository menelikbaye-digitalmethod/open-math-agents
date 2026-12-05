import Mathlib

namespace OMA.S_arxiv_2208_13683

open scoped BigOperators

/-- The letters available for loops after fixing the matching endpoints. -/
def unused {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) :
    Finset (Fin m ⊕ Fin n) :=
  (Finset.univ \ A).disjSum (Finset.univ \ B)

/-- The H-triangle in the noncrossing matching model of Proposition 3.1.
The endpoints of a matching determine its edges by pairing in increasing order.
Its loops are any subset of the unused letters. An edge contributes q and a loop qt. -/
def hTriangle {R : Type} [CommSemiring R] (m n : ℕ) (q t : R) : R :=
  ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
    ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
      if A.card = B.card then
        q ^ A.card * ∑ L ∈ (unused A B).powerset, (q * t) ^ L.card
      else 0

/-- Theorem 1.3 of Thomas McConville and Henri Mühle, *Bubble Lattices II:
Combinatorics*, arXiv:2208.13683. The explicit H-triangle by number of matching edges. -/
theorem main :
    ∀ (m n : ℕ) (R : Type) [CommSemiring R] (q t : R),
      hTriangle m n q t = ∑ a ∈ Finset.range (min m n + 1),
        (m.choose a : R) * (n.choose a : R) * q ^ a * (q * t + 1) ^ (m + n - 2 * a) := by
  sorry

end OMA.S_arxiv_2208_13683
