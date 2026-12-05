import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Bala's three conjectures for Herscovici's ascent triangle
Source: https://oeis.org/A336633 and https://arxiv.org/abs/2007.13205
Credit: @NOELOO6

Table index n represents words of length n+1. The recursion below is
Herscovici's Theorem 3.1 with both arrow weights set to one. Coefficients
are polynomials in the indeterminate t over the rationals. The primitive
is the zero-constant-term formal integral of the reciprocal of f.
-/
namespace OMA.S_oeis_a336633
open PowerSeries Finset
noncomputable section

abbrev R := Polynomial ℚ
abbrev S := PowerSeries R
def t : R := Polynomial.X

def table : ℕ → ℕ → ℕ
  | 0,k => if k=0 then 1 else 0
  | n+1,0 => (n+2)*table n 0
  | n+1,k+1 => (n+3+k)*table n (k+1)+(2*n+2-k)*table n k

def row (n : ℕ) : R := ∑ k ∈ range (n+1), (table n k : R)*t^k

def A : S := mk fun
  | 0 => 0
  | n+1 => Polynomial.C ((((n+1).factorial : ℕ) : ℚ)⁻¹)*row n

def f {B : Type*} [CommSemiring B] (t x : B) := (1+x)^2*(1+t*x)^2
def reciprocal : S := invOfUnit (f (C t) X) 1
def H : S := mk fun
  | 0 => 0
  | n+1 => Polynomial.C (((n+1 : ℕ) : ℚ)⁻¹)*coeff n reciprocal

def D : Derivation R (Polynomial R) (Polynomial R) :=
  f (Polynomial.C t) Polynomial.X • Polynomial.derivative'

theorem main :
    derivative R A=f (C t) A ∧
    (f (C t) X : S)*reciprocal=1 ∧ derivative R H=reciprocal ∧
    H.subst A=X ∧ A.subst H=X ∧
    ∀ n : ℕ, Polynomial.eval 0 (D^[n] (f (Polynomial.C t) Polynomial.X))=row n := by
  sorry
end
end OMA.S_oeis_a336633
