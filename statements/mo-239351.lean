import Mathlib

/-!
For the circle heat kernel, the nonconstant spectral tail is bounded by a
geometric series: ∑_{n≥1}q^{n²}≤q/(1−q) for 0≤q<1. This gives an explicit
large-time bound after setting q=e^{−t}. The heat-kernel expansion itself is
not asserted here.

Source: https://mathoverflow.net/questions/239351
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_239351

theorem main : ∀ q : ℝ, 0 ≤ q → q < 1 →
    Summable (fun n : ℕ => q^((n+1)^2)) ∧
    (∑' n : ℕ, q^((n+1)^2)) ≤ q/(1-q) := by sorry

end OMA.S_mo_239351