import Mathlib

/-! Source: https://mathoverflow.net/questions/48026 -/

namespace OMA.S_mo_48026

open Real Finset

noncomputable def likelihood {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ) (s : ℝ) : ℝ :=
  (∏ i, exp (-a i / s)) * ∏ j, (1 - exp (-b j / s))

noncomputable def odds {k : ℕ} (b : Fin k → ℝ) (u : ℝ) : ℝ :=
  ∑ j, b j / (exp (b j * u) - 1)

def Maximizes (f : ℝ → ℝ) (s : ℝ) : Prop := 0 < s ∧ ∀ t > 0, f t ≤ f s

/-- For positive coin parameters and at least one observation, a finite MLE exists
exactly for mixed data. It is the reciprocal of the unique positive odds-equation root. -/
theorem main : ∀ (m k : ℕ) (a : Fin m → ℝ) (b : Fin k → ℝ),
    (∀ i, 0 < a i) → (∀ j, 0 < b j) → 0 < m + k →
    ((∃ s, Maximizes (likelihood a b) s) ↔ 0 < m ∧ 0 < k) ∧
    (0 < m → 0 < k → ∃! u : ℝ,
      0 < u ∧ odds b u = ∑ i, a i ∧ Maximizes (likelihood a b) u⁻¹) := by sorry

end OMA.S_mo_48026
