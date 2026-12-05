import Mathlib

/-!
# Unboundedness of the Littlewood-Paley vertical square function on L^infinity

Source: https://mathoverflow.net/questions/359116

The classical heat semigroup on ℝ is defined by
  W_t f(x) = t⁻¹ * ∫ y, exp (-π * ((x - y) / t) ^ 2) * f y
for t > 0, and the Littlewood-Paley vertical square function is
  g(f)(x) = ‖∂_t W_t f(x)‖_{L^2((0, ∞), t dt)}.
We state that g is not bounded on L^∞(ℝ): there is no constant C such that
‖g(f)‖_{L^∞} ≤ C * ‖f‖_{L^∞} for all f ∈ L^∞(ℝ).
-/

namespace OMA.S_mo_359116

open MeasureTheory
open scoped ENNReal

/-- The classical heat semigroup W_t f(x) on ℝ for t > 0. -/
noncomputable def heatSemigroup (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  t⁻¹ * ∫ y : ℝ, Real.exp (-Real.pi * ((x - y) / t) ^ 2) * f y

/-- The Littlewood-Paley vertical square function g(f)(x) = ‖∂_t W_t f(x)‖_{L^2((0, ∞), t dt)}. -/
noncomputable def verticalSquare (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (t * (deriv (fun s => heatSemigroup f s x) t) ^ 2)) ^ (1 / 2 : ℝ)

theorem main :
    ¬ ∃ C : ℝ, ∀ f : ℝ → ℝ, MemLp f ⊤ volume →
      ∀ᵐ x : ℝ, verticalSquare f x ≤ ENNReal.ofReal C * eLpNorm f ⊤ volume := by
  sorry

end OMA.S_mo_359116
