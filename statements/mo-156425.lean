import Mathlib

/-!
# Lagrangean equations for quadrangulations (MathOverflow 156425)

We work in the ring of formal power series over the rationals. At the
origin the uncomposed radical from the question has no ordinary Taylor
series. Once the variable is squared, the composed radical has a
nontrivial branch characterized by an ordinary Lagrangean equation.
The map series with the question's zero constant requires an additive
one to match its quadrangulation series.
-/

namespace OMA.S_mo_156425
open PowerSeries
abbrev Series := PowerSeries ℚ

def regular (L M:Series) : Prop :=
  constantCoeff L=0 ∧ L*(1-3*L)=X^2 ∧ M*(1-3*L)^2=1-4*L

def composedRadical (U:Series) : Prop :=
  ∃S:Series,U=X*S ∧ S^2*(1-3*U)=U

theorem main :
    (¬∃A:Series,A^2*(1-3*X)=X) ∧
    ∃L M l m:Series,regular L M ∧
      (∀U V:Series,regular U V → U=L ∧ V=M) ∧
      L≠0 ∧ (∀U:Series,composedRadical U ↔ U=0 ∨ U=L) ∧
      constantCoeff M=1 ∧ constantCoeff l=0 ∧ constantCoeff m=0 ∧
      l=3*X*(1+l)^2 ∧ 3*m=l*(2-l) ∧ M=1+expand 2 (by decide) m ∧
      ∀n:ℕ,coeff (2*n) M=2*(3:ℚ)^n*((2*n).choose n:ℚ)/(((n:ℚ)+1)*(n+2)) ∧
            coeff (2*n+1) M=0 := by
  sorry

end OMA.S_mo_156425

