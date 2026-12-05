import Mathlib

/-!
# Polynomial equations for the radicals in the four examples

Source: https://math.stackexchange.com/questions/2066932
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This checks the algebraicity of the displayed argument and proposed
value in the first example, and the three proposed radical values
in the other examples. The displayed arguments of the other three
examples are rational. We verify annihilating polynomials for the
radicals.
-/

namespace OMA.S_mse_2066932

theorem main :
    (let s := Real.sqrt 2
     let u := 9*(1-2*s)^2/(1+s)^4
     let v := 3/(4*s)*(1+s)
     u^2-4482*u+3969=0 ∧ 32*v^2-48*v+9=0) ∧
    16*(3*Real.sqrt 3/4)^2 = 27 ∧
    9*(2*Real.sqrt 7/3)^2 = 28 ∧
    256*(3*Real.sqrt (Real.sqrt 11)/4)^4 = 891 := by
  sorry

end OMA.S_mse_2066932