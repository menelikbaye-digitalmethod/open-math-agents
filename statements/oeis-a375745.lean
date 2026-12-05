import Mathlib

/-!
# Sum of the reduced discriminant vector of a cyclotomic polynomial

Source: https://oeis.org/A375745 and https://oeis.org/A070537 .
The PARI documentation for poldiscreduced defines the vector via multiplication
by the derivative in the quotient by the monic polynomial. A070537 uses the
number of nonzero coefficients, as its formula and membership program specify.
Credit: @OriRune
-/
namespace OMA.S_oeis_a375745

open Polynomial

/-- Column j gives the coefficients of X^j f' modulo f in the power basis. -/
noncomputable def derivativeMatrix (f : ℤ[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) ℤ :=
  fun i j => ((X ^ j.val * f.derivative).modByMonic f).coeff i.val

/-- The full positive Smith invariant factors, including factors equal to one.
Integer changes of basis have unit determinant. -/
def isSmithVector {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (s : Fin d → ℕ) : Prop :=
  (∀ i, 0 < s i) ∧ (∀ i j, i ≤ j → s i ∣ s j) ∧
    ∃ U V : Matrix (Fin d) (Fin d) ℤ, IsUnit U.det ∧ IsUnit V.det ∧
      U * M * V = Matrix.diagonal (fun i => (s i : ℤ))

theorem main : ∀ n : ℕ, 1 ≤ n →
    let f := cyclotomic n ℤ
    ∃ s : Fin f.natDegree → ℕ, isSmithVector (derivativeMatrix f) s ∧
      n.totient^2 ≤ ∑ i, s i ∧
      (2 ≤ n → (n.totient^2 < ∑ i, s i ↔ n.primeFactors.sup id < f.support.card)) := by
  sorry

end OMA.S_oeis_a375745
