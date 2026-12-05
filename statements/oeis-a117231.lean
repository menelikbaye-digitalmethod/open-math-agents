import Mathlib

/-!
# OEIS A117231

Decimal expansion of `∫ x in 0..1, cos (log x / x) / x`.

Claim (conjectural): this integral is the value of the Borel sum of the divergent series
`∑ n ≥ 1, (-1)^(n+1) * (2n)^(2n-1)`.

Formalization:
* The term indexed by `n` is given degree `2n`, so the Borel transform is
  `∑ n ≥ 1, (-1)^(n+1) * (2n)^(2n-1) * t^(2n) / (2n)!`.
  This series converges near `0`. `F` is its analytic continuation along `[0, ∞)`.
* The Borel sum `S` is the improper integral `∫ t in 0..∞, exp (-t) * F t`.
* The integral over `(0, 1]` is improper at `0`, where it does not converge absolutely.
  It is therefore stated as the limit of `∫ x in ε..1` as `ε → 0⁺`.

Source: https://oeis.org/A117231

-- Credit: @max-otc
-/

namespace OMA.S_oeis_a117231

open Filter Topology

theorem main :
    ∃ (F : ℝ → ℝ) (S : ℝ),
      AnalyticOnNhd ℝ F (Set.Ici 0) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        HasSum (fun k : ℕ =>
          (-1 : ℝ) ^ k * ((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k + 1)
            * t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) (F t)) ∧
      Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Real.exp (-t) * F t) atTop (𝓝 S) ∧
      Tendsto (fun ε : ℝ => ∫ x in ε..(1 : ℝ), Real.cos (Real.log x / x) / x)
        (𝓝[>] (0 : ℝ)) (𝓝 S) := by
  sorry

end OMA.S_oeis_a117231
