import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1
import Mathlib

/-!
# Only primes dividing the block matter (`Erdos396.R3.H2.R3.H2.R1.H2.R3`)

The step asks, for every `k`, for some `n > k` such that at every prime `p` the total
valuation `v_p(n) + v_p(n - 1) + ⋯ + v_p(n - k)` is at most `v_p(C(2n, n))`.

A prime `p` dividing none of `n, n - 1, …, n - k` has total valuation `0` in that block, so the
bound holds trivially. This is `H1`.

`H2` is the step with the prime clause restricted to the primes dividing some `n - i` with
`i ≤ k`: the open core with the vacuous part removed.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3

open Finset

/-- A prime dividing none of `n, n - 1, …, n - k` has total valuation zero in the block. -/
def H1 : Prop :=
  ∀ n k p : ℕ, (∀ i ≤ k, ¬ p ∣ n - i) → ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0

/-- The valuation criterion at the primes dividing the block. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime → (∃ i ≤ k, p ∣ n - i) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, h⟩ := h2 k
  refine ⟨n, hkn, fun p hp => ?_⟩
  by_cases hd : ∃ i ≤ k, p ∣ n - i
  · exact h p hp hd
  · push_neg at hd
    rw [h1 n k p hd]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3
