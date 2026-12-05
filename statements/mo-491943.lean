import Mathlib

/-! # Degree of bisector curve of two plane algebraic curves
Source: https://mathoverflow.net/questions/491943 -/

namespace OMA.S_mo_491943

abbrev PlanePoly := MvPolynomial (Fin 2) ℝ
abbrev Point := Fin 2 → ℝ

noncomputable def sqDist (p q : Point) : ℝ := (p 0 - q 0)^2 + (p 1 - q 1)^2

def IsNormalFoot (f : PlanePoly) (p q : Point) : Prop :=
  MvPolynomial.eval q f = 0 ∧
    -(MvPolynomial.eval q ((MvPolynomial.pderiv 1) f)) * (p 0 - q 0) +
      MvPolynomial.eval q ((MvPolynomial.pderiv 0) f) * (p 1 - q 1) = 0

def DefinesBisector (f g h : PlanePoly) : Prop :=
  ∀ p : Point, MvPolynomial.eval p h = 0 ↔
    ∃ q r : Point, IsNormalFoot f p q ∧ IsNormalFoot g p r ∧ sqDist p q = sqDist p r

/-- There is no formula in the two input degrees, even if the output degree
is taken to be the least degree of an equation defining the real locus. -/
theorem main : ¬ ∃ D : ℕ → ℕ → ℕ, ∀ f g : PlanePoly,
    (∃ h, DefinesBisector f g h) →
    ∃ h, DefinesBisector f g h ∧ h.totalDegree = D f.totalDegree g.totalDegree ∧
      ∀ k, DefinesBisector f g k → h.totalDegree ≤ k.totalDegree := by sorry

end OMA.S_mo_491943
