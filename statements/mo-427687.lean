import Mathlib

/-!
# Weyl sums in the arithmetic progressions

Source: https://mathoverflow.net/questions/427687

Given `α : ℝ` with Diophantine approximation `α = l / q + θ / q ^ 2` (`gcd(l, q) = 1`,
`q ≥ 1`, `|θ| ≤ 1`), for all integers `M, N ≥ 2`, `1 ≤ P ≤ M`, and `a : ℕ`, the sum of
`min(N, 1 / ‖m α‖)` over `1 ≤ m ≤ M` with `m ≡ a [MOD P]` satisfies the bound
`≪ (1 + M / q) * (N + q * log N)`.
-/

namespace OMA.S_mo_427687

/-- Distance from a real number `x` to the nearest integer. -/
noncomputable def distNearestInt (x : ℝ) : ℝ := |x - round x|

/-- The summand `min (N, 1 / ‖x‖)`, taking the value `N` when `‖x‖ = 0`. -/
noncomputable def weylTerm (N : ℕ) (x : ℝ) : ℝ :=
  if distNearestInt x = 0 then (N : ℝ) else min (N : ℝ) (1 / distNearestInt x)

/-- For `α` satisfying `|α - l / q| ≤ 1 / q ^ 2` with `gcd(l, q) = 1`, and for `M, N ≥ 2`,
`1 ≤ P ≤ M`, `a : ℕ`, the arithmetic-progression sum of `min(N, 1 / ‖m α‖)` over `1 ≤ m ≤ M`
with `m ≡ a [MOD P]` is `≪ (1 + M / q) * (N + q * log N)`. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (α : ℝ) (l : ℤ) (q : ℕ), 0 < q → Nat.Coprime l.natAbs q →
        |α - (l : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) →
      ∀ (M N P a : ℕ), 2 ≤ M → 2 ≤ N → 1 ≤ P → P ≤ M →
        (∑ m ∈ (Finset.Icc 1 M).filter (fun m => m ≡ a [MOD P]),
          weylTerm N ((m : ℝ) * α)) ≤
          C * (1 + (M : ℝ) / (q : ℝ)) * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ)) := by
  sorry

end OMA.S_mo_427687
