import Mathlib

/-!
Source: https://mathoverflow.net/questions/72679
Credit: @joaonevess

More precise version of question. Here's the precise case I am interested in.
Let $R$ be a valuation ring, where 2 is a unit. Let $Q$ be the standard graded ring
$Q=R[s,t]$ over $R$, i.e. $\text{deg}(s)=\text{deg}(t)=1$ and $Q_0=R$.
The ring $Q$ inherits a valuation from $R$. Let $f$ as above, where $a$, $b$,
and $c$ are all homogeneous elements of $Q$, and where
$\text{deg}(a)+\text{deg}(c)=2\cdot\text{deg}(b)$.

Claim: If $b^2-4ac$ has valuation at least $\nu$, then there exist $d,e,f$,
and $a',b',c'$ in $Q$, such that
$$ax^2+bxy+cy^2=d(ex+fy)^2 + (a'x^2+b'xy+c'y^2),$$
where $a',b',c'$ all have valuation at least $\nu/2$.

The posted completing-square answer works with unit polynomial coefficients.
The other answer gives a counterexample for the rough version in a different
coefficient ring. An independent counterexample settles the precise claim above.
Over the valuation ring of rational formal power series in $u$, use
$a=s^2+u^2t^2$, $b=2u^2st$, $c=u^4t^2$. The discriminant is $-4u^6t^4$.
After setting $t=1$, comparing the first three power series coefficients
contradicts the proposed decomposition with remainder divisible by $u^3$.

The two polynomial variables are indexed by Fin 2 and use the total-degree
grading. The Gauss valuation of a polynomial has additive value given by the
minimum of the values of its coefficients. Mathlib's canonical valuation for
the fraction field of the valuation ring writes values multiplicatively and
reverses the additive order. Thus the input bound is imposed on every
coefficient value, and the half-threshold bound is imposed on the square of
each coefficient value. Equivalently, twice the additive value is at least
the threshold. The identity in the independent formal variables $x,y$ is
given by equality of the three quadratic coefficients. The six polynomials
in the conclusion are arbitrary elements of $Q$.
-/

namespace OMA.S_mo_72679

abbrev CoeffRing (R : Type) [CommRing R] := MvPolynomial (Fin 2) R

noncomputable def value {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    (r : R) : ValuationRing.ValueGroup R (FractionRing R) :=
  ValuationRing.valuation R (FractionRing R) (algebraMap R (FractionRing R) r)

theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] [ValuationRing R], IsUnit (2 : R) →
      ∀ (a b c : CoeffRing R) (na nb nc : ℕ),
        a.IsHomogeneous na → b.IsHomogeneous nb → c.IsHomogeneous nc →
        na + nc = 2 * nb →
        ∀ ν : ValuationRing.ValueGroup R (FractionRing R),
          (∀ m, value ((b ^ 2 - 4 * a * c).coeff m) ≤ ν) →
          ∃ d e f a' b' c' : CoeffRing R,
            a = d * e ^ 2 + a' ∧ b = 2 * d * e * f + b' ∧ c = d * f ^ 2 + c' ∧
            (∀ m, value (a'.coeff m) ^ 2 ≤ ν) ∧
            (∀ m, value (b'.coeff m) ^ 2 ≤ ν) ∧
            (∀ m, value (c'.coeff m) ^ 2 ≤ ν) := by
  sorry

end OMA.S_mo_72679

