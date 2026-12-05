import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
# Falling factorial valuation as a block sum (`R3.H2.R2.H2.R1.H2.R3.H2.R2.H2.R3`)

The step bounds the `p`-adic valuation of the falling factorial `n.descFactorial (k + 1)`
(for the small primes p ≤ k + 1).

`H1` is the elementary identity: for `k < n` every factor `n - i` (`i ≤ k`) is nonzero, so the
valuation of the product `n (n - 1) ⋯ (n - k)` is the sum of the valuations
`∑ i ∈ range (k + 1), padicValNat p (n - i)` (induction on `k` with `Nat.descFactorial_succ`).

`H2` is the step with the falling factorial valuation replaced by that block sum; it is
equivalent to the step given `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R3

open Finset

/-- The `p`-adic valuation of the falling factorial `n (n - 1) ⋯ (n - k)` is the sum of the
valuations of its `k + 1` factors. -/
def H1 : Prop :=
  ∀ n k p : ℕ, p.Prime → k < n →
    (Nat.descFactorial n (k + 1)).factorization p = ∑ i ∈ range (k + 1), padicValNat p (n - i)

/-- The step with the falling factorial valuation written as a sum over the block. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, n, hn, hs, hl⟩ := h2 K
  exact ⟨k, hK, n, hn, fun p hp hpk => by rw [h1 n k p hp hn]; exact hs p hp hpk, hl⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R3
