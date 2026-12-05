import Mathlib
/-! # Overview of the combinatorial technique of Selberg’s symmetry formula
https://mathoverflow.net/questions/346997
-/
namespace OMA.S_mo_346997
open ArithmeticFunction
/-- Weight coefficients by the logarithm of their index. -/
noncomputable def D (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => Real.log n * f n, by simp⟩
theorem main : (∀ f g : ArithmeticFunction ℝ, D (f*g) = D f * g + f * D g) ∧
  D vonMangoldt + vonMangoldt * vonMangoldt = (moebius : ArithmeticFunction ℝ) * D log := by sorry
end OMA.S_mo_346997
