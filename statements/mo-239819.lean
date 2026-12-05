import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Monotonicity of integral of Bessel functions

Source: https://mathoverflow.net/questions/239819
The parameter is real, as in the discussion of differentiation in the source.
-/

namespace OMA.S_mo_239819

noncomputable def besselI0 (u : ℝ) : ℝ :=
  ∑' k : ℕ, (u ^ 2 / 4) ^ k / (k.factorial : ℝ) ^ 2

noncomputable def besselI1 (u : ℝ) : ℝ :=
  u / 2 * ∑' k : ℕ, (u ^ 2 / 4) ^ k / ((k.factorial : ℝ) * (k + 1).factorial)

noncomputable def psi (n : ℝ) : ℝ :=
  n * ∫ x in Set.Ioi (0 : ℝ),
    Real.exp (-x) * besselI0 (x / n) ^ (n - 1) * besselI1 (x / n)

theorem main : StrictAntiOn psi (Set.Ici (3 : ℝ)) := by
  sorry

end OMA.S_mo_239819
