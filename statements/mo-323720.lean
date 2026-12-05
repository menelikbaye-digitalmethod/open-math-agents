import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Trace.Defs

/-!
# Kronecker's theorem in higher dimension

Source: https://mathoverflow.net/questions/323720
Credit: @flash631

François Brunault asks for a characterization of the non-reciprocal irreducible
polynomials of total degree `d` with `2 * d ^ 2` toric points. The characterization
selected here combines the real torus equations of Schroeter and de Wolff,
*The Boundary of Amoebas*, §5 (https://arxiv.org/abs/1310.7363), and the trace-form
criterion in Patil and Verma, *Rational points and generalized trace forms on a finite algebra
over a real closed field*, Theorem 4.5 (https://arxiv.org/abs/1901.08364).
-/

namespace OMA.S_mo_323720

open MvPolynomial
open scoped BigOperators

noncomputable section

abbrev Bivariate := MvPolynomial (Fin 2) ℤ

/-- Reverse the exponents in the box given by the two coordinate degrees. -/
def reversal (P : Bivariate) : Bivariate :=
  ∑ m ∈ P.support, monomial
    (Finsupp.equivFunOnFinite.symm (fun i => P.degreeOf i - m i)) (P.coeff m)

def toricPoints (P : Bivariate) : Set (ℂ × ℂ) :=
  {z | ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 ∧
    P.eval₂ (algebraMap ℤ ℂ) (fun i => if i = 0 then z.1 else z.2) = 0}

/-- Substitute `u + iv` and `s + it` into `P`, with variables in the order `u,v,s,t`. -/
def complexExpansion (P : Bivariate) : MvPolynomial (Fin 4) ℂ :=
  P.eval₂ (algebraMap ℤ (MvPolynomial (Fin 4) ℂ)) (fun i =>
    if i = 0 then X 0 + C Complex.I * X 1 else X 2 + C Complex.I * X 3)

def coefficientPart (part : ℂ → ℝ) (Q : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial (Fin 4) ℝ :=
  ∑ m ∈ Q.support, monomial m (part (Q.coeff m))

/-- The two parts of the expanded equation and the two unit-circle equations. -/
def toricIdeal (P : Bivariate) : Ideal (MvPolynomial (Fin 4) ℝ) :=
  let Q := complexExpansion P
  Ideal.span {coefficientPart Complex.re Q, coefficientPart Complex.im Q,
    X 0 ^ 2 + X 1 ^ 2 - 1, X 2 ^ 2 + X 3 ^ 2 - 1}

abbrev CoordinateAlgebra (P : Bivariate) := MvPolynomial (Fin 4) ℝ ⧸ toricIdeal P

/-- Maximal toric-point count is equivalent to full dimension and a positive
definite trace form for the real algebra given by the four equations. -/
theorem main :
    ∀ P : Bivariate, Irreducible P → 0 < P.totalDegree →
      (reversal P ≠ P ∧ reversal P ≠ -P) →
      let d := P.totalDegree
      let A := CoordinateAlgebra P
      (toricPoints P).ncard = 2 * d ^ 2 ↔
        Module.finrank ℝ A = 2 * d ^ 2 ∧ ∀ a : A, a ≠ 0 → 0 < Algebra.trace ℝ A (a * a) := by
  sorry

end

end OMA.S_mo_323720

