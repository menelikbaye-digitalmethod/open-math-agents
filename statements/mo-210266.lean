import Mathlib

/-!
# An ordinary generating function for noncrossing substitution
Source: https://mathoverflow.net/questions/210266
Credit: @ihor-sokoliuk

For positive block count j+1, the Kreweras weight in the source is
(n choose j)/(j+1). The coefficient of g^(j+1) sums the products of
block weights over ordered compositions, because g has zero constant term.
The empty partition contributes the constant coefficient of f.
-/

namespace OMA.S_mo_210266

open PowerSeries
open scoped PowerSeries.WithPiTopology

noncomputable def krewerasOGF (f g : PowerSeries ℚ) : PowerSeries ℚ :=
  C (coeff 0 f) + PowerSeries.mk (fun n =>
    ∑ j ∈ Finset.range n,
      coeff (j+1) f * (n.choose j : ℚ) / (j+1 : ℚ) * coeff n (g^(j+1)))

theorem main :
    ∀ (f g : PowerSeries ℚ), constantCoeff g = 0 →
      HasSum (fun j : ℕ => C (coeff (j+1) f / (j+1).factorial) *
        (X^j * ((derivative ℚ)^[j]) (g^(j+1))))
        (krewerasOGF f g - C (coeff 0 f)) := by
  sorry

end OMA.S_mo_210266
