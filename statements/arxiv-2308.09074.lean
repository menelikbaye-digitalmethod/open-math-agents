import Mathlib

/-!
# Coefficients of powers of a power series with constant term one are polynomial in the exponent

Source: https://arxiv.org/abs/2308.09074, Lemma 3.4(a) and Lemma 3.8(a) (Georg Oberdieck,
"On the descendent Gromov-Witten theory of a K3 surface")

Let f and g be formal power series in q with constant term one over a ring R.
* Lemma 3.4(a): for every n, the coefficient of q^n in f^k is a polynomial in k of degree at most
  n with coefficients in R.
* Lemma 3.8(a): for every n, the coefficient of q^n in f^k g^l is a polynomial in k, l of (total)
  degree at most n.

Modelling notes. The paper says only that R is a ring; its proof expands f^k by the binomial
theorem and uses that the binomial coefficient C(k, i) is a polynomial of degree i in k, which
needs the integers to be invertible (over the integers the claim already fails for f = 1 + q and
n = 2). In the paper R is the complex numbers or a similar coefficient ring, so R is taken to be
an arbitrary commutative algebra over the rationals. The exponents k, l range over the natural
numbers and are substituted into the polynomial through the canonical map from the naturals to R.
A polynomial in k, l is an element of `MvPolynomial (Fin 2) R`, with variable 0 for k and
variable 1 for l, and its degree is the total degree. These two lemmas are auxiliary results that
the paper proves; the conjectures of the paper are not what is stated here.
-/

namespace OMA.S_arxiv_2308_09074

theorem main : ∀ (R : Type*) [CommRing R] [Algebra ℚ R],
    (∀ f : PowerSeries R, PowerSeries.constantCoeff f = 1 → ∀ n : ℕ,
      ∃ P : Polynomial R, P.natDegree ≤ n ∧
        ∀ k : ℕ, PowerSeries.coeff n (f ^ k) = P.eval (k : R)) ∧
    (∀ f g : PowerSeries R, PowerSeries.constantCoeff f = 1 → PowerSeries.constantCoeff g = 1 →
      ∀ n : ℕ, ∃ P : MvPolynomial (Fin 2) R, P.totalDegree ≤ n ∧
        ∀ k l : ℕ, PowerSeries.coeff n (f ^ k * g ^ l) =
          MvPolynomial.eval ![(k : R), (l : R)] P) := by
  sorry

end OMA.S_arxiv_2308_09074
