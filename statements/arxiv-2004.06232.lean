import Mathlib

/-!
# A triple integral analog of a multiple zeta value

Source: https://arxiv.org/abs/2004.06232
Credit: @max-otc

Claim: the triple integral ∫_{x=1}^∞ ∫_{y=0}^1 ∫_{z=0}^1 dz dy dx / (x (x+y) (x+y+z)) equals (5/24) ζ(3),
and the double sum ∑_{k≥1} ∑_{j≥k} (-1)^(k-1) / k^2 * 1/(j 2^j) equals (13/24) ζ(3).
Conventions: the integral is iterated, with z innermost; ζ(3) is the real part of riemannZeta 3.
The sum is reindexed as k+1 and j = k+1+i, with i ≥ 0.
Not stated here: the open challenge of relating these quantities to ζ(3) directly.
-/

namespace OMA.S_arxiv_2004_06232

/-- The iterated triple integral, with z innermost and x over (1, ∞). -/
noncomputable def tripleIntegral : ℝ :=
  ∫ x in Set.Ioi (1 : ℝ), ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
    1 / (x * (x + y) * (x + y + z))

/-- The double sum, with k ≥ 1 and j ≥ k. -/
noncomputable def doubleSum : ℝ :=
  ∑' k : ℕ, ∑' i : ℕ,
    ((-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2) *
      (1 / (((k : ℝ) + 1 + i) * (2 : ℝ) ^ (k + 1 + i)))

theorem main :
    tripleIntegral = (5 / 24) * (riemannZeta 3).re ∧
    doubleSum = (13 / 24) * (riemannZeta 3).re := by
  sorry

end OMA.S_arxiv_2004_06232
