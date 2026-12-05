import Mathlib

/-! # Asymptotics vs Puiseux series
Source: https://mathoverflow.net/questions/129288

A negative answer to unrestricted transfer of valuation-order arguments:
there is no totally ordered order map on positive real sequences that captures
both the stated asymptotic equivalence and the stated strict comparison.
We use the question's sign convention (smaller means ratio tends to zero).
This already fails for positive sequences, so zeros and undefined ratios are
not responsible for the obstruction. Consequently additional restrictions on
the sequences are necessary before transferring Puiseux valuation arguments.
-/
namespace OMA.S_mo_129288
open Filter
open scoped Topology

theorem main : ∀ (Γ : Type*) [LinearOrder Γ],
    ¬ ∃ v : (ℕ → ℝ) → Γ, ∀ f g : ℕ → ℝ,
      (∀ n, 0 < f n) → (∀ n, 0 < g n) →
      (v f = v g ↔ ∃ c : ℝ, c ≠ 0 ∧
        Tendsto (fun n => f n / g n) atTop (𝓝 c)) ∧
      (v f < v g ↔ Tendsto (fun n => f n / g n) atTop (𝓝 0)) := by
  sorry
end OMA.S_mo_129288
