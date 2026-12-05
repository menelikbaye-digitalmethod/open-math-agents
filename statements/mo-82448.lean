import Mathlib

/-!
# Birational parameterization

Source: https://mathoverflow.net/questions/82448
Credit: @zarnab222-dev

For the surface 2 x1^2 x2 - 2 x3 - 5 x1 x2 x3 + 2 x2 x3^2 = 0 in complex affine 3-space the source gives
the parameterization x1 = s(-1+4t^2)/(3t), x2 = 2(-1+t^2)/(3st), x3 = 2s(-1+t^2)/(3t) and says: In this
case, I was not able to find the inverse map, and so I believe that this is not a birational
parameterization. But how to prove it?
This states that the map is a parameterization of the surface (its image satisfies the equation
wherever s, t != 0) and that it is not birational in the following strong form: on no nonempty Zariski
open set {h != 0} (h a nonzero polynomial in s, t) intersected with the domain s t != 0 does the map have
a left inverse, rational or not.
Conventions: points of C^3 are triples (x1, x2, x3); the open set is given by h in C[s,t], h != 0.
-/

namespace OMA.S_mo_82448

/-- The surface equation f(x1,x2,x3) = 2 x1^2 x2 - 2 x3 - 5 x1 x2 x3 + 2 x2 x3^2. -/
def f (x : ℂ × ℂ × ℂ) : ℂ :=
  2 * x.1 ^ 2 * x.2.1 - 2 * x.2.2 - 5 * x.1 * x.2.1 * x.2.2 + 2 * x.2.1 * x.2.2 ^ 2

/-- The second parameterization of the source. -/
noncomputable def φ (s t : ℂ) : ℂ × ℂ × ℂ :=
  (s * (-1 + 4 * t ^ 2) / (3 * t), 2 * (-1 + t ^ 2) / (3 * s * t), 2 * s * (-1 + t ^ 2) / (3 * t))

theorem main : (∀ s t : ℂ, s ≠ 0 → t ≠ 0 → f (φ s t) = 0) ∧
    ∀ h : MvPolynomial (Fin 2) ℂ, h ≠ 0 → ¬ ∃ g : ℂ × ℂ × ℂ → ℂ × ℂ,
      ∀ s t : ℂ, s ≠ 0 → t ≠ 0 → MvPolynomial.eval ![s, t] h ≠ 0 → g (φ s t) = (s, t) := by
  sorry

end OMA.S_mo_82448
