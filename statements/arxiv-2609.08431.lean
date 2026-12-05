import Mathlib

/-!
# Decoupling of the second Taylor coefficient of a product of power series

Source: https://arxiv.org/abs/2609.08431 (Barinder S. Banwait, Second derivatives of p-adic
L-functions and the Shafarevich–Tate group of rank-two CM elliptic curves, Lemma (Decoupling),
part (1))

> Let R be a commutative ring and let A, B ∈ R[[T]] satisfy c_0(B) = c_1(B) = 0. Then
> c_2(AB) = A(0) c_2(B).

What is stated: exactly part (1) of the Decoupling Lemma, the ring-generic identity about power
series that the paper applies with A = c_p u(T) and B the Katz-side series L^K(T). Part (2) of
the lemma (the arithmetic consequence v_p(c_2(p)) = v_p(c_2(L^K)) for CM elliptic curves) needs
Iwasawa-theoretic objects that are not in Mathlib and is not stated here.

Conventions: R[[T]] is `PowerSeries R`; c_j(F) is the j-th Taylor coefficient
`PowerSeries.coeff j F` (the paper's notation F(T) = Σ_j c_j T^j); A(0) is the constant
coefficient `PowerSeries.constantCoeff A`. The ring R ranges over all commutative rings in
`Type`.
-/

namespace OMA.S_arxiv_2609_08431

theorem main :
    ∀ (R : Type) [CommRing R] (A B : PowerSeries R),
      PowerSeries.coeff 0 B = 0 → PowerSeries.coeff 1 B = 0 →
        PowerSeries.coeff 2 (A * B) = PowerSeries.constantCoeff A * PowerSeries.coeff 2 B := by
  sorry

end OMA.S_arxiv_2609_08431
