import Mathlib
/-! # Characterizing regular Galois extensions by their specializations
https://mathoverflow.net/questions/225024

Quadratic covers in the squarefree Weierstrass family y²=x³+A*x (A ≠ 0).
The branch quartic includes the point at infinity. -/
namespace OMA.S_mo_225024

def cubic (a x : ℚ) := x^3+a*x
/-- Nonzero radicands of all residue fields, including the trivial field at a branch. -/
def specs (a : ℚ) : Set ℚ := {d | d ≠ 0 ∧ (IsSquare d ∨ ∃ x y : ℚ, y ≠ 0 ∧ cubic a x = d*y^2)}

def branch (a x z : ℝ) := x*z*(x^2+a*z^2)

theorem main : ∀ a b : ℚ, a ≠ 0 → b ≠ 0 → specs a = specs b →
 ∃ p q r s : ℚ, p*s-q*r ≠ 0 ∧ ∀ x z : ℝ,
 branch b x z = 0 ↔ branch a (p*x+q*z) (r*x+s*z) = 0 := by sorry
end OMA.S_mo_225024
