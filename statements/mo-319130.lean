import Mathlib

/-!
# Lattice points in thin annuli with arbitrary centre

Source: https://mathoverflow.net/questions/319130
Credit: @petepp2

For centre `0` the number of lattice points `z ∈ ℤ²` with `R² ≤ |z|² ≤ R² + 1/π` (an annulus of area
one) is `O(R^ε)` by the divisor bound for `r₂`. Does the same bound hold uniformly in the centre
`c ∈ ℝ²`? That is, for every `ε > 0` is there `C_ε` with
`#{z ∈ ℤ² : R² ≤ |z - c|² ≤ R² + 1/π} ≤ C_ε R^ε` for all `R ≥ 1` and all `c`?

We state the positive answer.
-/

namespace OMA.S_mo_319130

/-- MathOverflow 319130: the lattice point count of area-one annuli is `O(R^ε)` uniformly in the
centre. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (R : ℝ) (c : ℝ × ℝ), 1 ≤ R →
    (({z : ℤ × ℤ | R ^ 2 ≤ ((z.1 : ℝ) - c.1) ^ 2 + ((z.2 : ℝ) - c.2) ^ 2 ∧
        ((z.1 : ℝ) - c.1) ^ 2 + ((z.2 : ℝ) - c.2) ^ 2 ≤ R ^ 2 + 1 / Real.pi}.ncard : ℕ) : ℝ) ≤
      C * R ^ ε := by
  sorry

end OMA.S_mo_319130
