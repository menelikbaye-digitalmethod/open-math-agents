import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1
import Mathlib

/-!
# Primes above `n` play no role (`Erdos396.R3.H2.R3.H2.R1.H2.R2`)

The step asks, for every `k`, for some `n > k` such that at every prime `p` the total
valuation `v_p(n) + v_p(n - 1) + ⋯ + v_p(n - k)` is at most `v_p(C(2n, n))`.

A prime `p > n` divides none of `n, n - 1, …, n - k`: these are positive (as `k < n`) and smaller
than `p`. So the total valuation at such a prime is `0` and the bound holds trivially. This is
`H1`.

`H2` is the step with the prime clause restricted to the primes `p ≤ n`, a finite range: the open
core with the vacuous part removed.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2

open Finset

/-- A prime above `n` has total valuation zero in `n, n - 1, …, n - k` when `k < n`. -/
def H1 : Prop :=
  ∀ n k p : ℕ, k < n → n < p → ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0

/-- The valuation criterion with primes restricted to `p ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime → p ≤ n →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, h⟩ := h2 k
  refine ⟨n, hkn, fun p hp => ?_⟩
  by_cases hpn : p ≤ n
  · exact h p hp hpn
  · rw [h1 n k p hkn (by omega)]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2
