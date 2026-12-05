import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Data.Rat.Defs

/-!
# Equality of bivariate formal series

Source: https://mathoverflow.net/questions/417010
Credit: @marcusbuffett

The indeterminates `u` and `z` have indices `0` and `1`. The two equations
are read in the formal power series ring over the rationals, with formal
partial derivatives in the indicated indeterminates.
-/

namespace OMA.S_mo_417010

abbrev Series := MvPowerSeries (Fin 2) ℚ

noncomputable def U : Series := MvPowerSeries.X 0
noncomputable def Z : Series := MvPowerSeries.X 1

theorem main : ∀ L₁ L₂ : Series,
    L₁ = U * Z + Z * L₁ ^ 2 + Z * MvPowerSeries.pderiv ℚ 0 L₁ →
    L₂ = U * Z + Z ^ 2 + Z * L₂ ^ 2 + 2 * Z ^ 4 * MvPowerSeries.pderiv ℚ 1 L₂ →
    L₁ = L₂ := by
  sorry

end OMA.S_mo_417010
