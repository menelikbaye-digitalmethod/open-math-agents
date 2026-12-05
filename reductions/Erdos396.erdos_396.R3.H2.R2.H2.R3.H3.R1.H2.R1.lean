import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1
import Mathlib

/-!
# Primes above `n` play no role (`Erdos396.R3.H2.R2.H2.R1.H2.R1`)

The step asks, for arbitrarily large `k`, for some `n > k` meeting a carry bound on the total
valuation at each small prime `p ≤ k + 1` and a pointwise carry bound at each large prime
`p > k + 1`.

A prime `p > n` divides none of `n, n - 1, …, n - k`: these are positive (as `k < n`) and smaller
than `p`. So every such valuation is `0` and the pointwise bound holds trivially. This is `H1`.

`H2` is the step with the large-prime clause restricted to the primes `k + 1 < p ≤ n`, a finite
range: the open core with the vacuous part removed.
-/

-- Credit: @LordMike
-- Port of reductions/Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1

open Finset

/-- A prime above `n` has valuation zero in each of `n, n - 1, …, n - k` when `k < n`. -/
def H1 : Prop :=
  ∀ n k p i : ℕ, k < n → i ≤ k → n < p → padicValNat p (n - i) = 0

/-- The cofinal split carry criterion with large primes restricted to `p ≤ n`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ n → ∀ i ≤ k,
      padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, n, hkn, hsmall, hlarge⟩ := h2 K
  refine ⟨k, hK, n, hkn, hsmall, fun p hp hkp i hi => ?_⟩
  by_cases hpn : p ≤ n
  · exact hlarge p hp hkp hpn i hi
  · rw [h1 n k p i hkn hi (by omega)]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1
