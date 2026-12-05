import Mathlib

/-!
# Pointless, non-singular, absolutely irreducible affine plane curves over finite fields

Source: https://mathoverflow.net/questions/332763 (joro)
Credit: @evnsnclr

For every prime p beyond a single bound and every natural genus g at least one,
there is a nonsingular, absolutely irreducible affine plane curve over the
field of p elements with no points over that field.
-/

namespace OMA.S_mo_332763

/-- Extend the coefficients of the plane equation to an algebraic closure. -/
noncomputable abbrev geometricEquation {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k) :
    MvPolynomial (Fin 2) (AlgebraicClosure k) :=
  MvPolynomial.map (algebraMap k (AlgebraicClosure k)) f

/-- At every geometric affine zero, at least one partial derivative is nonzero. -/
def IsNonsingular {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k) : Prop :=
  ∀ a : Fin 2 → AlgebraicClosure k, MvPolynomial.eval a (geometricEquation f) = 0 →
    ∃ i : Fin 2, MvPolynomial.eval a (MvPolynomial.pderiv i (geometricEquation f)) ≠ 0

/-- The coordinate ring of the curve after extension to an algebraic closure. -/
abbrev GeometricCoordinateRing {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k) :=
  MvPolynomial (Fin 2) (AlgebraicClosure k) ⧸ Ideal.span {geometricEquation f}

/-- Rational differentials regular at every valuation ring containing the constants.
At a valuation ring V, the regular differentials are the image of its module
of Kähler differentials in the function field. This image is spanned over k
by the products a db with a and b in V. -/
noncomputable def regularDifferentials (k K : Type*) [Field k] [Field K] [Algebra k K] :
    Submodule k (KaehlerDifferential k K) :=
  ⨅ (V : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ V),
    Submodule.span k {ω | ∃ a ∈ V, ∃ b ∈ V, ω = a • KaehlerDifferential.D k K b}

/-- The geometric genus is the dimension of the space of everywhere regular
differentials in the function field over the algebraic closure. -/
def HasGenus {k : Type*} [Field k] {f : MvPolynomial (Fin 2) k}
    (hf : Irreducible (geometricEquation f)) (g : ℕ) : Prop :=
  letI : IsDomain (GeometricCoordinateRing f) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr
      ((Ideal.span_singleton_prime hf.ne_zero).mpr (irreducible_iff_prime.mp hf))
  let K := FractionRing (GeometricCoordinateRing f)
  Module.finrank (AlgebraicClosure k) (regularDifferentials (AlgebraicClosure k) K) = g

/--
The phrase *for all sufficiently large primes and all natural g at least one*
places the prime bound before g. The single affine plane equation uses two
variables over ZMod p, the prime field. In the phrase *non-singular, absolutely
irreducible*, the Jacobian condition is checked at affine zeros over the
algebraic closure, and irreducibility is checked over the same closure.
The genus in *of genus g* is that of the smooth projective model, as in the
discussion of the Hasse–Weil bound. The affine equation determines its
function field. The valuation rings containing the constants encode the
points of that smooth projective model for the regularity of differentials
(the field itself imposes no condition). In *doesn't have any rational
points*, the points are affine pairs over ZMod p.

Numerical controls for the point condition used p = 3, 5, 13 and g = 1, 2.
For each pair we checked squarefreeness by gcd with the derivative for
h = x^(2g+1) + b*x + 1, with b = 1 except b = 2 for (p,g) = (3,2).
We enumerated all p^2 pairs for both y^2 = h(x) and the equation obtained
by substituting y = (x^p - x)*z + 1 - h(x)^(p-1). In genus order, the
original counts were (3,6), (8,5), and (17,14), and all substituted counts
were zero.

Not stated here: the literature-status question and the illustrative special
cases and resultant construction, since the theorem states the general
existence question.
-/
theorem main :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ g : ℕ, 1 ≤ g →
        ∃ (f : MvPolynomial (Fin 2) (ZMod p))
          (hf : Irreducible (geometricEquation f)),
          IsNonsingular f ∧ HasGenus hf g ∧ ∀ a : Fin 2 → ZMod p, MvPolynomial.eval a f ≠ 0 := by
  sorry

end OMA.S_mo_332763
