import Mathlib

/-!
# A polynomial vanishing on a pointed box has degree at least the height of its corner

Source: https://arxiv.org/abs/2206.00456, Lemma 2.7 (Alexander Caviedes Castro, Milena Pabiniak and
Silvia Sabatini, "Generalizing the Mukai Conjecture to the symplectic category and the Kostant game")

For a vector m = (m_1, ..., m_l) of nonnegative integers, the pointed box at m (Definition 2.6) is
the set of all vectors k of nonnegative integers with k_i ≤ m_i for every i and k ≠ m. Lemma 2.7:
if a polynomial P in l variables with rational coefficients is nonzero at m and vanishes at every
point of the pointed box at m, then the degree of P is at least the height
ht(m) = m_1 + ... + m_l.

Modelling notes: the variables are indexed by `Fin l`, the polynomial ring is
`MvPolynomial (Fin l) ℚ`, the degree is `MvPolynomial.totalDegree`, and integer points are
evaluated through the cast from ℕ to ℚ. The order `k ≤ m` on `Fin l → ℕ` is the componentwise one.
This is the algebraic lemma the paper uses for its index bounds (Theorem 2.4, Corollary 2.8); the
generalised Mukai inequality asked about in the paper is not what is stated here.
-/

namespace OMA.S_arxiv_2206_00456

theorem main : ∀ (l : ℕ) (m : Fin l → ℕ) (P : MvPolynomial (Fin l) ℚ),
    MvPolynomial.eval (fun i => (m i : ℚ)) P ≠ 0 →
    (∀ k : Fin l → ℕ, k ≤ m → k ≠ m → MvPolynomial.eval (fun i => (k i : ℚ)) P = 0) →
    ∑ i, m i ≤ P.totalDegree := by
  sorry

end OMA.S_arxiv_2206_00456
