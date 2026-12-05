import Mathlib

/-!
# Control of an ODE to attain target

Source: https://mathoverflow.net/questions/503748
Credit: Sudharsan Rajendiran

The asker considers the system
  R_1' = -λ_1 R_1 + λ_1 (β_0 - β_1 R_1 + β_2 R_2) C,
  R_2' = -λ_2 R_2 + λ_2 (β_0 - β_1 R_1 + β_2 R_2)^2,
with β_0, β_1, β_2 > 0 and φ_0 = β_0 - β_1 R_1(0) + β_2 R_2(0) < 0, and a target r* with
R_1(0) < r* (confirmed by the asker in the comments). The asker's intuition (from an Euler-scheme
heuristic) is that by choosing the control C negative enough, R_1 reaches r*. We state this.

Formalisation conventions:
* λ_1, λ_2 are taken to be positive rates (the question does not state their sign; for λ_1 ≤ 0
  the claim fails trivially or changes meaning).
* Negative enough is read as: there is C_0 < 0 such that for every C ≤ C_0 the solution starting
  at (R_1(0), R_2(0)) = (a, b) attains R_1(t) = r* at some time t > 0.
* Since the right-hand side is smooth (locally Lipschitz), solutions are unique while they exist,
  so this is expressed as the existence of a solution on [0, t] (one-sided derivatives at the
  endpoints, via HasDerivWithinAt on Set.Icc 0 t) with R_1(t) = r*.
-/

namespace OMA.S_mo_503748

theorem main :
    ∀ (l₁ l₂ β₀ β₁ β₂ a b r : ℝ), 0 < l₁ → 0 < l₂ → 0 < β₀ → 0 < β₁ → 0 < β₂ →
      β₀ - β₁ * a + β₂ * b < 0 → a < r →
      ∃ C₀ : ℝ, C₀ < 0 ∧ ∀ C : ℝ, C ≤ C₀ →
        ∃ t : ℝ, 0 < t ∧ ∃ R₁ R₂ : ℝ → ℝ, R₁ 0 = a ∧ R₂ 0 = b ∧
          (∀ s ∈ Set.Icc (0 : ℝ) t,
            HasDerivWithinAt R₁
              (-l₁ * R₁ s + l₁ * (β₀ - β₁ * R₁ s + β₂ * R₂ s) * C) (Set.Icc 0 t) s ∧
            HasDerivWithinAt R₂
              (-l₂ * R₂ s + l₂ * (β₀ - β₁ * R₁ s + β₂ * R₂ s) ^ 2) (Set.Icc 0 t) s) ∧
          R₁ t = r := by
  sorry

end OMA.S_mo_503748
