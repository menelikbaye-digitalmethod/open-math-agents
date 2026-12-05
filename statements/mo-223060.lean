import Mathlib

/-!
# An explicit error bound for the distribution of the least common multiple

Source: https://mathoverflow.net/questions/223060
Credit: @romechenko

The distribution is for two independent uniform choices from 1 through n.
The main term is the Diaconis–Erdős formula, as stated by Fernández and
Fernández (arXiv:1305.0536). The error bound is uniform in n ≥ 2 for a given
threshold t, with the explicit coefficient 20/t.
-/

namespace OMA.S_mo_223060

open scoped BigOperators

noncomputable def lcmCDF (n : ℕ) (t : ℝ) : ℝ := by
  classical
  let pairs := (Finset.Icc 1 n).product (Finset.Icc 1 n)
  exact ((pairs.filter fun ab =>
    (Nat.lcm ab.1 ab.2 : ℝ) ≤ t * (n : ℝ) ^ 2).card : ℝ) / (n : ℝ) ^ 2

noncomputable def limitCDF (t : ℝ) : ℝ :=
  1 - (6 / Real.pi ^ 2) *
    ∑ j ∈ Finset.Icc 1 ⌊1 / t⌋₊,
      (1 - (j : ℝ) * t * (1 - Real.log ((j : ℝ) * t))) / (j : ℝ) ^ 2

theorem main :
    ∀ (t : ℝ), 0 < t → t ≤ 1 →
      ∀ n : ℕ, 2 ≤ n →
        |lcmCDF n t - limitCDF t| ≤ (20 / t) * (Real.log n / n) := by
  sorry

end OMA.S_mo_223060
