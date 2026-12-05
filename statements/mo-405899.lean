import Mathlib

/-!
# A discrepancy in a displayed Pochhammer formula
The question displays (x,n) = Γ(x+n)/Γ(n) = x(x+1)…(x+n-1). At x = 3
and n = 1 the gamma quotient is 6 while the product is 3, so the displayed
formula does not hold at this point. The usual denominator is Γ(x).

Source: https://mathoverflow.net/questions/405899
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_405899

theorem main : Complex.Gamma ((3:ℂ)+1) / Complex.Gamma (1:ℂ) ≠ (3:ℂ) := by sorry

end OMA.S_mo_405899