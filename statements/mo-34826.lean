import Mathlib

/-!
# Inversion of a convolution

Source: https://mathoverflow.net/questions/34826
Credit: @Aryan-Poonacha

Martin Rubey asked for an explicit expression for F in terms of L.
His answer of 2010-08-09 sums over strict divisor chains. Only the
Lean formalization is this submission's own. The equality is a formal
Laurent polynomial identity, so the variable and its inverse are units.
The kth power of the operator step sums the contributions of all chains
of length k. The alternative request involving another family R is
unnecessary once F is known.
-/

namespace OMA.S_mo_34826

variable {R : Type*} [CommRing R]

noncomputable def dilate (d : ℕ) : LaurentPolynomial R →+* LaurentPolynomial R :=
  AddMonoidAlgebra.mapDomainRingHom R (d • AddMonoidHom.id ℤ)

noncomputable def weight (d : ℕ) : LaurentPolynomial R :=
  (1 + LaurentPolynomial.T (-1)) ^ (d-1)

noncomputable def step (P : ℕ → LaurentPolynomial R) (n : ℕ) : LaurentPolynomial R :=
  ∑ d ∈ n.divisors.erase 1, weight d * dilate d (P (n/d))

theorem main : ∀ (F L : ℕ → Polynomial R),
    (∀ n, 0 < n →
      (∑ d ∈ n.divisors, weight d * dilate d (Polynomial.toLaurent (F (n/d)))) =
        Polynomial.toLaurent (L n)) →
    ∀ n, 0 < n → Polynomial.toLaurent (F n) =
      ∑ k ∈ Finset.range n, (-1 : LaurentPolynomial R)^k *
        (step^[k] (fun j => Polynomial.toLaurent (L j))) n := by
  sorry

end OMA.S_mo_34826
