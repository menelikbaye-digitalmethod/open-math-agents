import Mathlib

/-!
# A rational power series with Fibonacci coefficients
The question notes that coefficients of rational x-adic expansions satisfy
linear recurrences. As a concrete instance, the Fibonacci series F satisfies
(1-X-X²)F=X; its coefficients are therefore those of the rational function
X/(1-X-X²).

Source: https://mathoverflow.net/questions/255310
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_255310

noncomputable def fibSeries : PowerSeries ℚ := PowerSeries.mk fun n => Nat.fib n

theorem main : (1-PowerSeries.X-PowerSeries.X^2)*fibSeries = PowerSeries.X := by sorry

end OMA.S_mo_255310