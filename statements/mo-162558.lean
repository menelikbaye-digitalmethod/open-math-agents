import Mathlib

/-!
# Can the following quantitative version of Chen's theorem be obtained?

Source: https://mathoverflow.net/questions/162558
Credit: @sjortiz
-/

namespace OMA.S_mo_162558

/-- Count the triples `(p, q₁, q₂)` with `N = p + q₁ * q₂` and `q₂` at most the given bound. -/
noncomputable def representationCount (N : ℕ) (bound : ℝ) : ℕ :=
  Set.ncard {triple : ℕ × ℕ × ℕ |
    let (p, q₁, q₂) := triple
    p.Prime ∧ q₁.Prime ∧ (q₂.Prime ∨ q₂ = 1) ∧
      N = p + q₁ * q₂ ∧ (q₂ : ℝ) ≤ bound}

/-- For some positive exponent below `1/8`, the count tends to infinity along the even integers
with a constant in the factor bound that is uniform in `N`. -/
theorem main : ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 8 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ m : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      m ≤ representationCount N (C * (N : ℝ) ^ θ) := by
  sorry

end OMA.S_mo_162558
