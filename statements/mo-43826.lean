import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.Trace.Defs

/-!
# Quadratic reciprocity in characteristic 2

Source: https://mathoverflow.net/questions/43826

For every polynomial $a$ and every irreducible $f$ over `ZMod 2`, the theorem computes
the field trace of the class of $a$ in `AdjoinRoot f`, the quotient by $(f)$.
Write $r$ for the reciprocal polynomial $t^{\deg f} f(1/t)$ reduced modulo
$t^{\deg a+1}$, using exponent $1$ for $a=0$. The trace is the sum, weighted by
the coefficients of $a$, of the corresponding coefficients of the power series
$(\deg f \bmod 2) - t r'(t)/r(t)$.
The reciprocal polynomial has constant coefficient $1$, so the series division
uses an invertible denominator. The formula determines both trace values and gives
a modulus at infinity together with the degree parity.
-/

namespace OMA.S_mo_43826

/-- The trace as a function of the degree parity and the truncated reciprocal polynomial. -/
noncomputable def traceFromReciprocal (a : Polynomial (ZMod 2)) (degreeParity : ZMod 2)
    (r : Polynomial (ZMod 2)) : ZMod 2 :=
  let series : PowerSeries (ZMod 2) :=
    PowerSeries.C degreeParity -
      PowerSeries.X * (r.derivative : PowerSeries (ZMod 2)) *
        (r : PowerSeries (ZMod 2))⁻¹
  ∑ i ∈ Finset.range (a.natDegree + 1), a.coeff i * PowerSeries.coeff i series

theorem main : ∀ (a f : Polynomial (ZMod 2)), Irreducible f →
    Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.mk f a) =
      traceFromReciprocal a (f.natDegree : ZMod 2)
        (PowerSeries.trunc (a.natDegree + 1) (f.reverse : PowerSeries (ZMod 2))) := by sorry

end OMA.S_mo_43826
