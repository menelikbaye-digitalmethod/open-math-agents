import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1
import Mathlib

/-!
# The block sum is the valuation of the falling factorial (`Erdos396.R3.H2.R3.H2.R2.H3.R1.H2.R2`)

The step asks, for arbitrarily large `k`, for some `n > k` such that at every prime `p` the
total valuation `v_p(n) + v_p(n - 1) + ⋯ + v_p(n - k)` is at most the Legendre quotient sum
`∑_{1 ≤ j ≤ 2n} (⌊2n / p^j⌋ - 2 ⌊n / p^j⌋)`.

For `k < n` the numbers `n, n - 1, …, n - k` are positive, so the total valuation at a prime `p`
is the exponent of `p` in their product, the falling factorial `n (n - 1) ⋯ (n - k)`
(`Nat.descFactorial n (k + 1)`). This is `H1`.

`H2` is the step with the block sum replaced by `v_p(n (n - 1) ⋯ (n - k))`: the open core with
the block sum folded into one valuation.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R2

open Finset

/-- For `k < n` the total `p`-adic valuation of `n, n - 1, …, n - k` is the exponent of `p` in
the falling factorial `n (n - 1) ⋯ (n - k)`. -/
def H1 : Prop :=
  ∀ p n k : ℕ, p.Prime → k < n →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) = (Nat.descFactorial n (k + 1)).factorization p

/-- The cofinal Legendre criterion stated with the falling factorial. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    (Nat.descFactorial n (k + 1)).factorization p ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, n, hkn, h⟩ := h2 K
  refine ⟨k, hK, n, hkn, fun p hp => ?_⟩
  rw [h1 p n k hp hkn]
  exact h p hp

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R2
