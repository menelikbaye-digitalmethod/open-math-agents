import Mathlib

/-!
# Stability of the Taylor operator in a rank-bounded determinant variable

Source: https://mathoverflow.net/questions/197975
Credit: @strickvl

For rank at most r, det(A+zB) has degree at most r in z, by column
multilinearity. Freeze other variables at points of the upper half-plane.
The resulting univariate complex polynomial encodes the stability test.
Hasse derivatives over the complex numbers are ordinary derivatives divided
by the factorial. The finite Taylor operator then agrees with translation.
At order two it already fails on a real-coefficient cubic without the
degree restriction.
-/

namespace OMA.S_mo_197975

open Polynomial

noncomputable def truncTaylor (r : ℕ) (p : ℂ[X]) (z t : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (r+1), (hasseDeriv k p).eval z * t^k

def upperStable (p : ℂ[X]) : Prop := ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0

theorem main :
    (∀ r : ℕ, ∀ p : ℂ[X], p.natDegree ≤ r →
      (∀ z t : ℂ, truncTaylor r p z t = p.eval (z+t)) ∧
      (upperStable p → ∀ z t : ℂ, 0 < z.im → 0 ≤ t.im → truncTaylor r p z t ≠ 0)) ∧
    (upperStable (X^3 : ℂ[X]) ∧ ∃ z : ℂ, 0 < z.im ∧ truncTaylor 2 (X^3) z 1 = 0) := by
  sorry

end OMA.S_mo_197975
