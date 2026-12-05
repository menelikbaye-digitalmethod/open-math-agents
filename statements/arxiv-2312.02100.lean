import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.NoncommRing

namespace OMA.S_arxiv_2312_02100

-- Lee, arXiv:2312.02100, proof of Lemma 4.6(ii).
-- D is Novikov differentiation and B is classical cup multiplication.
-- The parameter t commutes with both operators.
theorem main : ∀ {R : Type*} [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (t D B : R) (htD : Commute t D) (htB : Commute t B)
    (hDB : Commute D B) (hD : D ^ p = D),
    (t * D + B) ^ p = t ^ p * D + B ^ p ∧
    (t * D + B) ^ p - t ^ (p - 1) * (t * D + B) = B ^ p - t ^ (p - 1) * B := by
  sorry

end OMA.S_arxiv_2312_02100
