import Mathlib

namespace OMA.S_arxiv_2002_08737

/-- Possible sizes of a finite generating set for a unital algebra. The least
size, when it exists, is the degree of polynomial freedom. -/
def generatingSizes (K A : Type*) [CommSemiring K] [Semiring A] [Algebra K A] :
    Set ℕ :=
  {n | ∃ S : Finset A, Algebra.adjoin K (S : Set A) = ⊤ ∧ S.card = n}

/-- Proposition 6.1 of André Diatta, Bakary Manga and Ameth Mbaye,
*On systems of commuting matrices, Frobenius Lie algebras and Gerstenhaber's
Theorem* (https://arxiv.org/abs/2002.08737).
Conjugate matrix algebras have the same degree of polynomial freedom.
More generally, isomorphic algebras have the same possible generator counts. -/
theorem main :
    ∀ (K A B : Type*) [CommSemiring K] [Semiring A] [Semiring B]
      [Algebra K A] [Algebra K B], (A ≃ₐ[K] B) →
      generatingSizes K A = generatingSizes K B := by
  sorry

end OMA.S_arxiv_2002_08737
