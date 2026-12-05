import Mathlib

/-!
# Injective homogeneous harmonic polynomial maps

Source: https://mathoverflow.net/questions/195491 (user66638, 2015-02-02; CC BY-SA).
Credit: @Toolbloxindex

Can a homogeneous harmonic polynomial mapping $p(x)=(p_1(x),p_2(x),p_3(x))$, $p(0)=0$, of odd degree $m\ge 3$, of the unit ball $B^3$ into $R^3$ be injective. This means that $p_i$ are harmonic polynomials and $p_i(tx)=t^m p_i(x)$ for every $i$.

Conventions: The degree is a natural number and the coordinates are indexed by `Fin 3`.
Both copies of real three-space are `EuclideanSpace ℝ (Fin 3)`. The unit ball is the
open Euclidean ball of radius one about zero. Each coordinate is a real `MvPolynomial`.
Homogeneity is `MvPolynomial.IsHomogeneous`, expressed by the total degree of every
monomial with nonzero coefficient, and encodes the scaling identity for all real scalars
and all real inputs. Harmonicity is vanishing of the polynomial Laplacian, the sum of
the three iterated formal partial derivatives in the same variable. Injectivity is
`Set.InjOn` for coordinatewise polynomial evaluation on the unit ball.

Not stated here: The comment's suggested restriction to a sphere and projection of the output.
-/

namespace OMA.S_mo_195491

/-- The sum of the three pure second partial derivatives of a polynomial. -/
noncomputable def polynomialLaplacian {R : Type*} [CommSemiring R]
    (q : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  ∑ j : Fin 3, MvPolynomial.pderiv j (MvPolynomial.pderiv j q)

/-- The map obtained by evaluating a triple of polynomials coordinatewise. -/
noncomputable def polynomialMap (p : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => (p i).eval (fun j => x j))

theorem main :
    ∃ (m : ℕ) (p : Fin 3 → MvPolynomial (Fin 3) ℝ),
      3 ≤ m ∧ Odd m ∧
        polynomialMap p 0 = 0 ∧
        (∀ i, (p i).IsHomogeneous m ∧ polynomialLaplacian (p i) = 0) ∧
        Set.InjOn (polynomialMap p) (Metric.ball 0 1) := by
  sorry

end OMA.S_mo_195491
