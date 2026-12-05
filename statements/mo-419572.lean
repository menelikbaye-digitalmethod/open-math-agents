import Mathlib

/-! Source: https://mathoverflow.net/questions/419572 -/

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_419572

/-- The double factorial ratio at index zero uses `(-1)!! = 0!! = 1`. -/
noncomputable def weight (n : ℕ) : ℝ :=
  ((4 * n - 1).doubleFactorial : ℝ) / ((4 * n).doubleFactorial : ℝ)

noncomputable def entry (i j : ℕ) : ℝ :=
  (4 * (i : ℝ) + 4 * (j : ℝ) + 1) / (1 - (4 * (i : ℝ) - 4 * (j : ℝ)) ^ 2) *
    Real.sqrt (weight i * weight j)

noncomputable def sectionForm (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), entry i j * x i * x j

/-- For a real symmetric matrix the minimum unit Rayleigh quotient is its
smallest eigenvalue. Indices run from `0` to `N` inclusive. -/
noncomputable def sectionMin (N : ℕ) : ℝ :=
  sInf {y | ∃ x : ℕ → ℝ, (∑ i ∈ Finset.range (N + 1), x i ^ 2) = 1 ∧ sectionForm N x = y}

noncomputable def lowestValue : ℝ := ⨅ N : ℕ, sectionMin N

/-- Finite sections give effective enclosures for the requested limiting
smallest eigenvalue. -/
theorem main :
    Tendsto sectionMin atTop (𝓝 lowestValue) ∧
    ∀ K : ℕ, 0 < K →
      lowestValue ≤ sectionMin (3 + K ^ 2) ∧
      sectionMin (3 + K ^ 2) ≤ lowestValue + 8 / (K : ℝ) := by sorry

end OMA.S_mo_419572
