import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3
import Mathlib

/-!
# The block sum is the valuation of the falling factorial (`Erdos396.R3.H2.R3.H2.R1.H2.R3.H2.R1`)

The step asks, for every `k`, for some `n > k` such that at every prime `p` dividing one of
`n, n - 1, …, n - k` the total valuation `v_p(n) + v_p(n - 1) + ⋯ + v_p(n - k)` is at most
`v_p(C(2n, n))`.

For `k < n` the numbers `n, n - 1, …, n - k` are positive, so the total valuation at a prime `p`
is the exponent of `p` in their product, the falling factorial `n (n - 1) ⋯ (n - k)`
(`Nat.descFactorial n (k + 1)`). This is `H1`.

`H2` is the step stated directly as `v_p(n (n - 1) ⋯ (n - k)) ≤ v_p(C(2n, n))` at every prime
dividing the block: the open core with the block sum folded into one valuation.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R1

open Finset

/-- For `k < n` the total `p`-adic valuation of `n, n - 1, …, n - k` is the exponent of `p` in
the falling factorial `n (n - 1) ⋯ (n - k)`. -/
def H1 : Prop :=
  ∀ p n k : ℕ, p.Prime → k < n →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) = (Nat.descFactorial n (k + 1)).factorization p

/-- The valuation criterion for the falling factorial at the primes dividing the block. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime → (∃ i ≤ k, p ∣ n - i) →
    (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, h⟩ := h2 k
  refine ⟨n, hkn, fun p hp hd => ?_⟩
  rw [h1 p n k hp hkn]
  exact h p hp hd

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R1
