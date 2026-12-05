import Mathlib

/-!
# Degrees and leading coefficients of the numerator and denominator of x(nP)

Title of the post: 'Formula for multiplication by $n$ on an elliptic curve'.

The posing sentences, quoted from the post (TeX as posted):

'Let $E$ be an elliptic curve, given by a Weierstrass equation $y^2 + a_1 x y + a_3 y = x^3 + a_2 x^2 + a_4 x +
a_6$. If $P = (x, y)$ is a point on $E$ and $n$ is a (positive) integer, then the point $nP$ has coordinates
$(x_n, y_n)$, which can be expressed as: $$x_n = \frac{F_n(x)}{G_n(x)}, y_n = \frac{U_n(x)}{V_n(x)}y,$$ where
$F_n, G_n, U_n, V_n$ are polynomials in $x$. It SEEMS that: • $F_n$ has degree $n^2$, leading coeffcient
$1$, and all other coefficients are polynomials of $a_1, \cdots, a_6$; • $G_n$ has degree $n^2 - 1$, leading
coefficient $n^2$, and all other coefficients are polynomials of $a_1, \cdots, a_6$;'

Reading choices.
* F_n and G_n are the classical polynomials of the division-polynomial recursion, φ_n = xψ_n² - ψ_{n+1}ψ_{n-1}
  and ψ_n², for which x(nP) = φ_n(x)/ψ_n(x)²; these are Mathlib's `WeierstrassCurve.Φ` and
  `WeierstrassCurve.ΨSq`. The identification is a reading choice; the formula for x(nP) is not part of the
  statement.
* The curve is a Weierstrass curve over a field K. The claims hold for every Weierstrass equation, singular or
  not, and are stated in that generality.
* 'leading coefficient n²' needs n² ≠ 0 in K, so the claims about G_n are stated when (n : K) ≠ 0 (always
  true in characteristic 0).
* 'all other coefficients are polynomials of a_1, …, a_6' is read as: there are F and G in R[X] with
  R = ℤ[a_1, a_2, a_3, a_4, a_6] (variables 0, …, 4) whose specialization at the coefficients of any curve over
  any field gives F_n and G_n.
* The third claim, about the degrees of U_n and V_n, is not formalized.

Formalized here: the first two claims, for every n ≥ 1.

Source: https://mathoverflow.net/questions/279406
-/

namespace OMA.S_mo_279406

theorem main : ∀ n : ℕ, 0 < n →
    (∃ F G : Polynomial (MvPolynomial (Fin 5) ℤ), ∀ (K : Type) [Field K] (W : WeierstrassCurve K),
      W.Φ n = F.map (MvPolynomial.eval₂Hom (Int.castRingHom K) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]) ∧
      W.ΨSq n = G.map (MvPolynomial.eval₂Hom (Int.castRingHom K) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆])) ∧
    ∀ (K : Type) [Field K] (W : WeierstrassCurve K),
      (W.Φ n).natDegree = n ^ 2 ∧ (W.Φ n).leadingCoeff = 1 ∧
      ((n : K) ≠ 0 → (W.ΨSq n).natDegree = n ^ 2 - 1 ∧ (W.ΨSq n).leadingCoeff = (n : K) ^ 2) := by
  sorry

end OMA.S_mo_279406
