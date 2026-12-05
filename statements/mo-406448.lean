import Mathlib

/-!
# The Beta function through the Gamma function

The question asks for an upper bound on the complex Beta function `B(s, z) = Γ(s)Γ(z)/Γ(s + z)` in a strip.
Formalized here: the identity behind that formula, for the Beta integral: for `Re s, Re t > 0`,
`Γ(s)·Γ(t) = Γ(s + t)·B(s, t)`.

Source: https://mathoverflow.net/questions/406448
-/

namespace OMA.S_mo_406448

theorem main : ∀ s t : ℂ, 0 < s.re → 0 < t.re →
    Complex.Gamma s * Complex.Gamma t = Complex.Gamma (s + t) * Complex.betaIntegral s t := by
  sorry

end OMA.S_mo_406448
