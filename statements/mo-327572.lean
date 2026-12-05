import Mathlib

/-!
# What is the right basis of solutions of the Picard-Fuchs equation of the Legendre family around 0?

Source: https://mathoverflow.net/questions/327572
Credit: @bry789123-star

The post recalls the classical fact that the Picard-Fuchs equation
`4λ(1-λ)Ω'' + 4(1-2λ)Ω' - Ω = 0` has a unique holomorphic solution around `0` with `Ω(0) = 1`,
namely `Ω₁(λ) = ∑_{n ≥ 0} binom(-1/2, n)^2 λ^n`. Stated here: `Ω₁` is holomorphic at `0`, has
`Ω₁(0) = 1` and solves the equation near `0`, and every function holomorphic at `0` with value `1`
at `0` that solves the equation near `0` agrees with `Ω₁` near `0`. `binom(-1/2, n)` is the
generalized binomial coefficient `Ring.choose`. The post's actual question (which basis of
solutions gives the period lattice of `E_λ`) is not what is stated.
-/

namespace OMA.S_mo_327572

/-- The series `∑_{n ≥ 0} binom(-1/2, n)^2 λ^n` from the post. -/
noncomputable def Omega1 (z : ℂ) : ℂ :=
  ∑' n : ℕ, (Ring.choose (-1 / 2 : ℂ) n) ^ 2 * z ^ n

theorem main :
    (AnalyticAt ℂ Omega1 0 ∧ Omega1 0 = 1 ∧
      ∀ᶠ z in nhds (0 : ℂ),
        4 * z * (1 - z) * deriv (deriv Omega1) z + 4 * (1 - 2 * z) * deriv Omega1 z
          - Omega1 z = 0) ∧
    ∀ G : ℂ → ℂ, AnalyticAt ℂ G 0 → G 0 = 1 →
      (∀ᶠ z in nhds (0 : ℂ),
        4 * z * (1 - z) * deriv (deriv G) z + 4 * (1 - 2 * z) * deriv G z - G z = 0) →
      ∀ᶠ z in nhds (0 : ℂ), G z = Omega1 z := by
  sorry

end OMA.S_mo_327572
