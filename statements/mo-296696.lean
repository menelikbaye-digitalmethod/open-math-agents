import Mathlib

/-!
# Are the continued fractions [1!, 2!, 3!, ...] and [1, 2, 4, 8, ...] transcendental?

Source: https://mathoverflow.net/questions/296696

Liouville produced a transcendental real from the decimal expansion ∑ 10^(-n!). The post asks
whether the analogous phenomenon holds for continued fractions that converge very quickly, and
in particular whether the two simple continued fractions with partial quotients
1!, 2!, 3!, ... and 1, 2, 4, 8, ... are transcendental.

The number of a simple continued fraction with partial quotients a 0, a 1, ... is the limit of
its convergents pₙ / qₙ, given by the classical recurrences pₙ = aₙ pₙ₋₁ + pₙ₋₂ and
qₙ = aₙ qₙ₋₁ + qₙ₋₂ with p₋₂ = 0, p₋₁ = 1, q₋₂ = 1, q₋₁ = 0. This file states that the
convergents converge and that the two limits are transcendental.
-/

namespace OMA.S_mo_296696

/-- The numerator `pₙ` of the `n`th convergent of the simple continued fraction with partial
quotients `a 0, a 1, ...`: `p₋₂ = 0`, `p₋₁ = 1` and `pₙ = aₙ pₙ₋₁ + pₙ₋₂`. -/
def cfH (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | 1 => a 0 * a 1 + 1
  | n + 2 => a (n + 2) * cfH a (n + 1) + cfH a n

/-- The denominator `qₙ` of the `n`th convergent: `q₋₂ = 1`, `q₋₁ = 0` and
`qₙ = aₙ qₙ₋₁ + qₙ₋₂`. -/
def cfK (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a 1
  | n + 2 => a (n + 2) * cfK a (n + 1) + cfK a n

/-- The `n`th convergent `[a 0; a 1, ..., aₙ]` as a real number. -/
noncomputable def convergent (a : ℕ → ℕ) (n : ℕ) : ℝ := (cfH a n : ℝ) / (cfK a n : ℝ)

theorem main :
    (∃ α : ℝ, Filter.Tendsto (convergent (fun n => Nat.factorial (n + 1))) Filter.atTop
        (nhds α) ∧ Transcendental ℚ α) ∧
      ∃ α : ℝ, Filter.Tendsto (convergent (fun n => 2 ^ n)) Filter.atTop (nhds α) ∧
        Transcendental ℚ α := by
  sorry

end OMA.S_mo_296696
