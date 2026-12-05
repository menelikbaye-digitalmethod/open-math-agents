import Mathlib

/-!
# Certified approximation detects inequality

Source: https://mathoverflow.net/questions/83004
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This formalizes the approximation observation for two periods.
Given rational approximants with common rational error bounds
tending to zero, the exact values differ if and only if the
approximants eventually give a strict separation certificate.

Restatement: identical content to the original submission, with every binder of `main` moved after the
colon (`∀ …, … →`), as the statement lint requires `theorem main : <statement> := by sorry`.
-/

namespace OMA.S_mo_83004

open Filter Topology

theorem main : ∀ (x y : ℝ) (a b e : ℕ → ℚ),
    (∀ n, |x-(a n:ℝ)| ≤ e n) → (∀ n, |y-(b n:ℝ)| ≤ e n) →
    Tendsto (fun n => (e n:ℝ)) atTop (𝓝 0) →
    (x ≠ y ↔ ∀ᶠ n in atTop, 2*e n < |a n-b n|) := by
  sorry

end OMA.S_mo_83004
