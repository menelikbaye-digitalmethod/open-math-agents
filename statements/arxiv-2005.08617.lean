import Mathlib

namespace OMA.S_arxiv_2005_08617

/-- Codimensions of linear spaces on which the polynomial vanishes. For a
positive-degree form, their minimum is its slice rank. -/
def vanishingCodimensions {K : Type*} [Field K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) : Set ℕ :=
  {r | ∃ W : Submodule K (Fin n → K), (∀ x ∈ W, MvPolynomial.eval x p = 0) ∧
    Module.finrank K ((Fin n → K) ⧸ W) = r}

/-- Proposition 2.7 of Arthur Bik and Alessandro Oneto, *On the strength of
general polynomials* (https://arxiv.org/abs/2005.08617), using the vanishing
subspace characterization of slice rank. Over an infinite field, the slice
rank of a product is the minimum of the slice ranks of its factors. The
least-codimension formulation also applies to inhomogeneous polynomials
vanishing at the origin. -/
theorem main :
    ∀ (K : Type*) [Field K] [Infinite K] (n : ℕ) (p q : MvPolynomial (Fin n) K),
      MvPolynomial.eval 0 p = 0 → MvPolynomial.eval 0 q = 0 →
      ∃ r s : ℕ, IsLeast (vanishingCodimensions p) r ∧ IsLeast (vanishingCodimensions q) s ∧
        IsLeast (vanishingCodimensions (p * q)) (min r s) := by
  sorry

end OMA.S_arxiv_2005_08617
