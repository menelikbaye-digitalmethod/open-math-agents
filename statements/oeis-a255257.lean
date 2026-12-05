import Mathlib

/-!
# A255257: Mean-square growth for a product of Ramanujan theta functions

Source: https://oeis.org/A255257
-/

namespace OMA.S_oeis_a255257

/-- The coefficient of `x ^ n` in `psi(x) * phi(-x^2)^2`.
The index `j` runs over nonnegative triangular numbers and `a,b` are the
signed integer coordinates in the two copies of `phi`. -/
noncomputable def thetaCoefficient (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1),
    ∑ a ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ∑ b ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if (j * (j + 1) / 2 : ℕ) + 2 * a.natAbs ^ 2 + 2 * b.natAbs ^ 2 = n
        then (-1 : ℤ) ^ (a.natAbs ^ 2 + b.natAbs ^ 2) else 0

/-- Kotesovec conjectures an asymptotic of `c * n^(3/2)` and reports
`3.147...` for the constant, expressed here as a decimal-prefix bound. -/
theorem main :
    ∃ c : ℝ, 3147 / 1000 ≤ c ∧ c < 3148 / 1000 ∧
      Filter.Tendsto
        (fun n : ℕ =>
          (∑ i ∈ Finset.range n, (thetaCoefficient (i + 1) : ℝ) ^ 2) /
            (n : ℝ) ^ (3 / 2 : ℝ))
        Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a255257
