import Mathlib

/-!
# Series for ζ(5) with second-order harmonic numbers (Z.-W. Sun, Conjecture 1)

Source: https://mathoverflow.net/questions/436279
Credit: @max-otc

The claim is the conjunction of the three identities (4), (5), (6), each stated as a HasSum over k ≥ 1 (so convergence is part of the claim).
Convention: H2 n is the sum of 1/j^2 over 0 < j ≤ n, and the sums are reindexed as k = n+1 with n ≥ 0.
The values are real: ζ(5) is taken as the real part of riemannZeta 5, which is real.
-/

namespace OMA.S_mo_436279

/-- Second-order harmonic number `H_n^{(2)} = ∑_{0<j≤n} 1/j^2`, valued in ℝ. -/
noncomputable def H2 (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2

/-- Term of series (4) at index k ≥ 1. -/
noncomputable def t4 (k : ℕ) : ℝ :=
  (-1) ^ k * ((205 * (k : ℝ) ^ 2 - 160 * k + 32) * (4 * H2 (2 * k - 1) - 12 * H2 (k - 1)) - 43)
    / ((k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 5)

/-- Term of series (5) at index k ≥ 1. -/
noncomputable def t5 (k : ℕ) : ℝ :=
  (-256) ^ k * ((10 * (k : ℝ) ^ 2 - 6 * k + 1) * (4 * H2 (2 * k - 1) - 3 * H2 (k - 1)) - 2)
    / ((k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 5)

/-- Term of series (6) at index k ≥ 1. -/
noncomputable def t6 (k : ℕ) : ℝ :=
  (-64) ^ k * ((28 * (k : ℝ) ^ 2 - 18 * k + 3) * (2 * H2 (2 * k - 1) - 3 * H2 (k - 1)) - 2)
    / ((k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 4 * (Nat.choose (3 * k) k : ℝ))

theorem main :
    HasSum (fun n : ℕ => t4 (n + 1)) (-8 * (riemannZeta 5).re) ∧
    HasSum (fun n : ℕ => t5 (n + 1)) (-124 * (riemannZeta 5).re) ∧
    HasSum (fun n : ℕ => t6 (n + 1)) (-31 * (riemannZeta 5).re) := by
  sorry

end OMA.S_mo_436279
