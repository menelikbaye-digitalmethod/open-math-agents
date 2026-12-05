import Mathlib

/-!
# Division by a power series with unit constant coefficient
The question asks for multivariable analogues of p-adic power-series
Weierstrass division. In the special case corresponding to n = 0, if the
constant coefficient of f is a unit then every g has a unique quotient q
with g = qf; the remainder is zero. This holds for any number of variables.

Source: https://mathoverflow.net/questions/405068
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_405068

theorem main : ∀ (p m : ℕ) [Fact p.Prime]
    (f g : MvPowerSeries (Fin m) (PadicInt p)),
    IsUnit (MvPowerSeries.constantCoeff f) → ∃! q, q*f=g := by sorry

end OMA.S_mo_405068