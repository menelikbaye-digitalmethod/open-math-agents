import Mathlib

/-!
The first variation of the nonlinear transport term u uₓ in the question is
u vₓ + v uₓ. Thus both terms appear when linearizing around a nonconstant
background; the second vanishes for a constant background.

Source: https://mathoverflow.net/questions/232888
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_232888

theorem main : ∀ (u v : ℝ → ℝ) (x : ℝ), DifferentiableAt ℝ u x →
    DifferentiableAt ℝ v x →
    deriv (fun ε : ℝ => (u x + ε * v x) * deriv (fun y => u y + ε * v y) x) 0 =
       u x * deriv v x + v x * deriv u x := by sorry

end OMA.S_mo_232888