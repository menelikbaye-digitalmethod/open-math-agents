import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-!
# Two rational diagonals for Legendre coefficients

Source: https://oeis.org/A352654 (Peter Bala, April 2022)
Credit: @NOELOO6

P is the ordinary Legendre polynomial defined by Rodrigues' formula.
The three formal variables x,y,z belong to successive power series
rings. Coefficient extraction proceeds in x, then y, then z.
-/
namespace OMA.S_oeis_a352654
open PowerSeries
noncomputable section
abbrev U := PowerSeries ℚ
abbrev B := PowerSeries U
abbrev T := PowerSeries B

def P (m : ℕ) : Polynomial ℚ :=
  Polynomial.C (((2:ℚ)^m*(m.factorial:ℚ))⁻¹)*
  Polynomial.derivative^[m] ((Polynomial.X^2-1:Polynomial ℚ)^m)
def arg : U := (1+X)*(invOneSubPow ℚ 1).val
def a (m : ℕ) := coeff (m+1) (Polynomial.aeval arg (P m))
def x : T := X
def y : T := C (X:B)
def z : T := C (C (X:U))

theorem main : ∃ G : T, (1-x-x*y-y*z-x*z-x*y*z)*G=1 ∧
    ∀ m : ℕ, a m=coeff (m+1) (coeff m (coeff m G)) ∧
      a m=coeff m (coeff (m+1) (coeff m G)) := by
  sorry

end
end OMA.S_oeis_a352654
