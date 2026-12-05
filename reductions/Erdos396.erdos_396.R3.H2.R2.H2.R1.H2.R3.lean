import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1
import Mathlib

/-!
# Large primes only matter where they divide (`Erdos396.R3.H2.R2.H2.R1.H2.R3`)

The step asks, for arbitrarily large `k`, for some `n > k` meeting a carry bound on the total
valuation at each small prime `p ≤ k + 1` and a pointwise carry bound on `v_p(n - i)` at each
large prime `p > k + 1` and each `i ≤ k`.

If a prime `p` does not divide `m` then `v_p(m) = 0`. This is `H1`. So the pointwise bound holds
trivially at every pair `(p, i)` with `p ∤ n - i`.

`H2` is the step with the large-prime clause restricted to the pairs with `p ∣ n - i`: the open
core with the vacuous part removed.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3

open Finset

/-- A prime that does not divide `m` has valuation zero in `m`. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → ¬ p ∣ m → padicValNat p m = 0

/-- The cofinal split carry criterion with the large-prime clause only at divisors. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, n, hkn, hsmall, hlarge⟩ := h2 K
  refine ⟨k, hK, n, hkn, hsmall, fun p hp hkp i hi => ?_⟩
  by_cases hd : p ∣ n - i
  · exact hlarge p hp hkp i hi hd
  · rw [h1 p (n - i) hp hd]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3
