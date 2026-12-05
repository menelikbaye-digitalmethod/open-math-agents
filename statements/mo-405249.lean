import Mathlib

/-!
# A characteristic solution of the transport equation
For constant speed c and quadratic initial data g(x) = x², the initial-data
branch of the question's characteristic formula is u(t,x) = (x − ct)².
It has the stated initial value and satisfies uₜ + c uₓ = 0.

Source: https://mathoverflow.net/questions/405249
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_405249

theorem main : ∀ (c t x : ℝ),
    HasDerivAt (fun s : ℝ => (x - c * s)^2) (-2*c*(x-c*t)) t ∧
    HasDerivAt (fun y : ℝ => (y - c * t)^2) (2*(x-c*t)) x ∧
    (-2*c*(x-c*t)) + c*(2*(x-c*t)) = 0 ∧ (x-c*0)^2 = x^2 := by sorry

end OMA.S_mo_405249