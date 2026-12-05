import Mathlib

namespace OMA.S_mo_389501

abbrev Q := ℝ × ℝ × ℝ × ℝ

def qmul (x y : Q) : Q :=
  (x.1*y.1-x.2.1*y.2.1-x.2.2.1*y.2.2.1-x.2.2.2*y.2.2.2,
   x.1*y.2.1+x.2.1*y.1+x.2.2.1*y.2.2.2-x.2.2.2*y.2.2.1,
   x.1*y.2.2.1-x.2.1*y.2.2.2+x.2.2.1*y.1+x.2.2.2*y.2.1,
   x.1*y.2.2.2+x.2.1*y.2.2.1-x.2.2.1*y.2.1+x.2.2.2*y.1)

def qc (x : Q) : Q := (x.1,-x.2.1,-x.2.2.1,-x.2.2.2)
def qa (x y : Q) : Q := (x.1+y.1,x.2.1+y.2.1,x.2.2.1+y.2.2.1,x.2.2.2+y.2.2.2)
def qs (x y : Q) : Q := (x.1-y.1,x.2.1-y.2.1,x.2.2.1-y.2.2.1,x.2.2.2-y.2.2.2)
def om (x y : Q × Q) : Q × Q :=
  (qs (qmul x.1 y.1) (qmul (qc y.2) x.2), qa (qmul y.2 x.1) (qmul x.2 (qc y.1)))

/-- Source: https://mathoverflow.net/questions/389501
For the standard Cayley–Dickson multiplication of quaternion pairs, the
three indicated basis vectors witness nonassociativity of the octonions.
This proves a concrete instance of the source's stated observation; it does
not characterize all Cayley–Dickson algebras. -/
theorem main :
    let e₁ : Q × Q := ((0,1,0,0),(0,0,0,0))
    let e₂ : Q × Q := ((0,0,1,0),(0,0,0,0))
    let e₄ : Q × Q := ((0,0,0,0),(1,0,0,0))
    om (om e₁ e₂) e₄ ≠ om e₁ (om e₂ e₄) := by
  sorry

end OMA.S_mo_389501