import Mathlib

/-!
# A conjectural series with third-order harmonic numbers (Zhi-Wei Sun)

Source: https://arxiv.org/abs/2210.07238
(Zhi-Wei Sun, Series with summands involving harmonic numbers)
Credit: @faddat

From the abstract. For each positive integer m, the m-th order harmonic numbers are
H_n^(m) = sum_{0 < k <= n} 1 / k^m (n = 0, 1, 2, ...). The conjecture is

  sum_{k >= 0} (6k + 1) * binom(2k, k)^3 / 256^k * (H_{2k}^(3) - (7/64) * H_k^(3))
    = 25 * zeta(3) / (8 * pi) - G,

where G denotes the Catalan constant sum_{k >= 0} (-1)^k / (2k + 1)^2.

Here zeta(3) = sum_{n >= 1} 1 / n^3 and G are written as their defining series. The
series for zeta(3) converges absolutely; the alternating series for G also converges
absolutely, so the unordered sum used below has the usual value.
-/

namespace OMA.S_arxiv_2210_07238

/-- The harmonic number of order three: `H3 n = ∑_{0 < k ≤ n} 1 / k ^ 3`. -/
noncomputable def H3 (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 3

/-- `ζ(3) = ∑_{n ≥ 1} 1 / n ^ 3`. -/
noncomputable def zeta3 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3

/-- The Catalan constant `G = ∑_{k ≥ 0} (-1) ^ k / (2 k + 1) ^ 2`. -/
noncomputable def catalan : ℝ := ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2

/-- Conjecture: the series converges to `25 ζ(3) / (8 π) - G`. -/
theorem main :
    HasSum
      (fun k : ℕ =>
        (6 * (k : ℝ) + 1) * ((Nat.choose (2 * k) k : ℝ) ^ 3 / (256 : ℝ) ^ k) *
          (H3 (2 * k) - 7 / 64 * H3 k))
      (25 * zeta3 / (8 * Real.pi) - catalan) := by
  sorry

end OMA.S_arxiv_2210_07238
