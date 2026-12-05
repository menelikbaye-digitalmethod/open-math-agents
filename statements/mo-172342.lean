import Mathlib

/-!
# Taylor expansion of the reciprocal Gamma function at 0

Source: https://mathoverflow.net/questions/172342

The question asks for a derivation of the Taylor series of the entire function `1/Γ(z)` at `0`.
The answer states the expansion

`1/Γ(z) = z + γ z^2 + (γ^2/2 - π^2/12) z^3 + ⋯`

where `γ` is the Euler–Mascheroni constant. Only these coefficients are claimed.

Formalization notes:
* `1/Γ(z)` is `(Complex.Gamma z)⁻¹` on `ℂ`. In Lean `Complex.Gamma` has poles at
  `0, -1, -2, …` and `0⁻¹ = 0`, which agrees with the entire function `1/Γ`.
* The Taylor coefficient of `z^n` at `0` is `iteratedDeriv n f 0 / n!`.
  The claim is that the coefficients of `z^0, z^1, z^2, z^3` are
  `0, 1, γ, γ^2/2 - π^2/12`.

-- Credit: @max-otc
-/

namespace OMA.S_mo_172342

theorem main :
    iteratedDeriv 0 (fun z : ℂ => (Complex.Gamma z)⁻¹) 0 / (Nat.factorial 0 : ℂ) = 0 ∧
    iteratedDeriv 1 (fun z : ℂ => (Complex.Gamma z)⁻¹) 0 / (Nat.factorial 1 : ℂ) = 1 ∧
    iteratedDeriv 2 (fun z : ℂ => (Complex.Gamma z)⁻¹) 0 / (Nat.factorial 2 : ℂ)
      = (Real.eulerMascheroniConstant : ℂ) ∧
    iteratedDeriv 3 (fun z : ℂ => (Complex.Gamma z)⁻¹) 0 / (Nat.factorial 3 : ℂ)
      = (Real.eulerMascheroniConstant : ℂ) ^ 2 / 2 - (Real.pi : ℂ) ^ 2 / 12 := by
  sorry

end OMA.S_mo_172342
