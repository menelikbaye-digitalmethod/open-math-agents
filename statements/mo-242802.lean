import Mathlib

/-!
# The spectral norm of the truncated exponential of a dissipative matrix

Source: https://mathoverflow.net/questions/242802

If `A* + A ≤ 0` then `‖exp (t A)‖₂ ≤ 1` for all `t ≥ 0`. For the truncated exponential
`p_n(t) = I + t A + t² A² / 2! + ⋯ + tⁿ Aⁿ / n!`, is there a constant `c_n > 0` such that
`‖p_n(t)‖₂ ≤ 1` whenever `A* + A ≤ 0`, `t ≥ 0` and `t ‖A‖₂ ≤ c_n`?

The answer: no for `n = 1` and `n = 2`, already for real `2 × 2` skew-symmetric matrices. Here
`A + Aᵀ ≤ 0` is written as `v ⬝ (A + Aᵀ) v ≤ 0` for all `v`, the bound `t ‖A‖₂ ≤ c` as
`t² |A v|² ≤ c² |v|²` for all `v`, and `‖p_n(t)‖₂ ≤ 1` as `|p_n(t) v|² ≤ |v|²` for all `v`.
-/

namespace OMA.S_mo_242802

open Matrix

/-- The truncated exponential `∑_{j ≤ n} (tʲ / j!) Aʲ`. -/
noncomputable def truncExp {d : ℕ} (n : ℕ) (t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ j ∈ Finset.range (n + 1), (t ^ j / (j.factorial : ℝ)) • A ^ j

theorem main :
    ∀ n ∈ ({1, 2} : Finset ℕ), ¬ ∃ c > (0 : ℝ),
      ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ), (∀ v, v ⬝ᵥ ((A + Aᵀ) *ᵥ v) ≤ 0) →
        ∀ t : ℝ, 0 ≤ t → (∀ v, t ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) ≤ c ^ 2 * (v ⬝ᵥ v)) →
          ∀ v, (truncExp n t A *ᵥ v) ⬝ᵥ (truncExp n t A *ᵥ v) ≤ v ⬝ᵥ v := by
  sorry

end OMA.S_mo_242802
