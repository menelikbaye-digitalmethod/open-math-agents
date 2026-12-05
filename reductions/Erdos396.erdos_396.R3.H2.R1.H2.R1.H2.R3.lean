import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1
import Mathlib

/-!
# Only large primes dividing the block matter (`Erdos396.R3.H2.R1.H2.R1.H2.R3`)

The step asks, for arbitrarily large `k`, for a bound `B`, an `n > k` and exponents `L p` such
that the total valuation of `n, n - 1, …, n - k` at each prime `p ≤ B` is at most `L p` with
`p ^ L p ∣ n + 1`, and at each prime `p > B` is at most the number of carries.

A prime `p` dividing none of `n, n - 1, …, n - k` has total valuation `0` in that block, so the
carry bound holds trivially. This is `H1`.

`H2` is the step with the large-prime clause restricted to the primes `p > B` dividing some
`n - i` with `i ≤ k`: the open core with the vacuous part removed.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3

open Finset

/-- A prime dividing none of `n, n - 1, …, n - k` has total valuation zero in the block. -/
def H1 : Prop :=
  ∀ n k p : ℕ, (∀ i ≤ k, ¬ p ∣ n - i) → ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0

/-- The cofinal smooth-prefix carry criterion with large primes restricted to block divisors. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ B n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B < p → (∃ i ≤ k, p ∣ n - i) →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, B, n, hkn, L, hsmall, hlarge⟩ := h2 K
  refine ⟨k, hK, B, n, hkn, L, hsmall, fun p hp hBp => ?_⟩
  by_cases hd : ∃ i ≤ k, p ∣ n - i
  · exact hlarge p hp hBp hd
  · push_neg at hd
    rw [h1 n k p hd]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3
