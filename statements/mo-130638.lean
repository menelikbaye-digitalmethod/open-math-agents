import Mathlib

/-!
# The modified arithmetic-geometric mean as a telescoping sum

Let `β > 1`. The question defines the arithmetic-geometric iteration `x₀ = β`, `y₀ = 1`,
`x_{n+1} = (x_n + y_n) / 2`, `y_{n+1} = √(x_n y_n)`, and the "modified" iteration
`ξ₀ = β²`, `η₀ = 1`, `ζ₀ = 0`, `ξ_{n+1} = (ξ_n + η_n) / 2`,
`η_{n+1} = ζ_n + √((ξ_n - ζ_n)(η_n - ζ_n))`, `ζ_{n+1} = ζ_n - √((ξ_n - ζ_n)(η_n - ζ_n))`
(all over `ℝ`, with the nonnegative square root), and asks for a proof of
`ξ_n = β² - ∑_{m=0}^{n-1} 2^m (x_m² - y_m²) / 2`.

This file formalizes exactly that identity, for every `β > 1` and every `n`. (Convergence of the two
iterations to a common limit is not part of the statement.)

Source: https://mathoverflow.net/questions/130638
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_130638

/-- The pair `(x_n, y_n)` of the arithmetic-geometric mean iteration started at `(β, 1)`. -/
noncomputable def agm (β : ℝ) : ℕ → ℝ × ℝ
  | 0 => (β, 1)
  | n + 1 => (((agm β n).1 + (agm β n).2) / 2, Real.sqrt ((agm β n).1 * (agm β n).2))

/-- The triple `(ξ_n, η_n, ζ_n)` of the modified iteration started at `(β², 1, 0)`. -/
noncomputable def magm (β : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (β ^ 2, 1, 0)
  | n + 1 =>
    (((magm β n).1 + (magm β n).2.1) / 2,
      (magm β n).2.2 + Real.sqrt (((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2)),
      (magm β n).2.2 - Real.sqrt (((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2)))

theorem main : ∀ β : ℝ, 1 < β → ∀ n : ℕ,
    (magm β n).1 = β ^ 2 - ∑ m ∈ Finset.range n, 2 ^ m * (((agm β m).1 ^ 2 - (agm β m).2 ^ 2) / 2) := by
  sorry

end OMA.S_mo_130638
