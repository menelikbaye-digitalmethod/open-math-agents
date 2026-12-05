import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2
import Mathlib

/-!
# Primes above `n` play no role (`Erdos396.R3.H2.R1.H2.R2.H3.R1`)

The step is an implication: from two carry-counting facts it concludes that for every `k` there
are a bound `B`, an `n > k` and exponents `L p` such that the total valuation of
`n, n - 1, …, n - k` at each prime `p ≤ B` is at most `L p` with `p ^ L p ∣ n + 1`, and at each
prime `p > B` is at most the number of carries.

A prime `p > n` divides none of `n, n - 1, …, n - k`: these are positive (as `k < n`) and smaller
than `p`. So the total valuation at such a prime is `0` and the carry bound holds trivially.
This is `H1`.

`H2` is the conclusion with the large-prime clause restricted to the primes `B < p ≤ n`, a finite
range: the open core with the vacuous part removed. It gives the step without using the two
premises.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1

open Finset

/-- A prime above `n` has total valuation zero in `n, n - 1, …, n - k` when `k < n`. -/
def H1 : Prop :=
  ∀ n k p : ℕ, k < n → n < p → ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0

/-- The smooth-prefix carry criterion with large primes restricted to `p ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B < p → p ≤ n →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2.H3 := by
  intro h1 h2 _ _ k
  obtain ⟨B, n, hkn, L, hsmall, hlarge⟩ := h2 k
  refine ⟨B, n, hkn, L, hsmall, fun p hp hBp => ?_⟩
  by_cases hpn : p ≤ n
  · exact hlarge p hp hBp hpn
  · rw [h1 n k p hkn (by omega)]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1
