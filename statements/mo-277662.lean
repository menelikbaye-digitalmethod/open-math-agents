import Mathlib

/-!
# What is the entropy of binomial decay?

Source: https://mathoverflow.net/questions/277662
Credit: @zarnab222-dev

N indistinguishable tokens; every turn each token disappears with probability p. The source
writes the entropy as E = sum of p_i ln p_i over outcomes (no minus sign), finds
E(N=1) = ((1-p)/p) ln(1-p) + ln p, and states: For N=2 and T=infinity, my calculation
simplifies down to E = (2-2p)/(2-p) ln 2 + 2 ln p + (2-2p)/p ln(1-p). This states that N = 2
formula for 0 < p < 1. A token disappears at turn i (i = 0, 1, 2, ...) with probability
(1-p)^i p, independently; since the tokens are indistinguishable, an outcome is an unordered
pair of turns: {i, i} with probability ((1-p)^i p)^2, or {i, j} with i < j, written
j = i + d + 1, with probability 2 (1-p)^i p (1-p)^j p. The entropy is the sum over both kinds.
-/

namespace OMA.S_mo_277662

/-- Probability that both tokens disappear at turn `i`. -/
noncomputable def Pdiag (p : ℝ) (i : ℕ) : ℝ := ((1 - p) ^ i * p) ^ 2

/-- Probability that the tokens disappear at turns `i` and `i + d + 1` (in some order). -/
noncomputable def Poff (p : ℝ) (x : ℕ × ℕ) : ℝ :=
  2 * ((1 - p) ^ x.1 * p) * ((1 - p) ^ (x.1 + x.2 + 1) * p)

/-- The source's entropy (sum of `P ln P` over all outcomes) for `N = 2`, `T = ∞`. -/
noncomputable def entropy2 (p : ℝ) : ℝ :=
  (∑' i : ℕ, Pdiag p i * Real.log (Pdiag p i)) + ∑' x : ℕ × ℕ, Poff p x * Real.log (Poff p x)

theorem main : ∀ p : ℝ, 0 < p → p < 1 →
    entropy2 p = (2 - 2 * p) / (2 - p) * Real.log 2 + 2 * Real.log p +
      (2 - 2 * p) / p * Real.log (1 - p) := by
  sorry

end OMA.S_mo_277662
