import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2
import Mathlib

/-!
# Primes above `n` play no role (`Erdos396.R3.H2.R2.H2.R2.H3.R1`)

The step is an implication: from two carry-counting facts it concludes that for every `k` some
`n > k` meets a carry bound on the total valuation at each small prime `p ≤ k + 1` and a
pointwise carry bound at each large prime `p > k + 1`.

A prime `p > n` divides none of `n, n - 1, …, n - k`: these are positive (as `k < n`) and smaller
than `p`. So every such valuation is `0` and the pointwise bound holds trivially. This is `H1`.

`H2` is the conclusion with the large-prime clause restricted to the primes `k + 1 < p ≤ n`, a
finite range: the open core with the vacuous part removed. It gives the step without using the
two premises.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1

open Finset

/-- A prime above `n` has valuation zero in each of `n, n - 1, …, n - k` when `k < n`. -/
def H1 : Prop :=
  ∀ n k p i : ℕ, k < n → i ≤ k → n < p → padicValNat p (n - i) = 0

/-- The split carry criterion with large primes restricted to `p ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ n → ∀ i ≤ k,
      padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2.H3 := by
  intro h1 h2 _ _ k
  obtain ⟨n, hkn, hsmall, hlarge⟩ := h2 k
  refine ⟨n, hkn, hsmall, fun p hp hkp i hi => ?_⟩
  by_cases hpn : p ≤ n
  · exact hlarge p hp hkp hpn i hi
  · rw [h1 n k p i hkn hi (by omega)]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1
