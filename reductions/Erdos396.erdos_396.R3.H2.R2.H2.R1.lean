import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2
import Mathlib

/-!
# Arbitrarily large `k` suffice for the split carry criterion (`Erdos396.R3.H2.R2.H2.R1`)

The step asks, for every `k`, for some `n > k` meeting a carry bound on the total valuation at
each small prime `p ≤ k + 1` and a pointwise carry bound at each large prime `p > k + 1`.

One `n` serves a whole initial segment of `k`: if `n` works for `k` it works for every `k' ≤ k`.
At a prime `p ≤ k' + 1` the sum for `k'` is a sub-sum of the sum for `k`. At a prime `p > k' + 1`
either `p > k + 1` and the pointwise bound for `k` applies, or `p ≤ k + 1` and each single
valuation is at most the total, which the small-prime bound for `k` controls. This is `H1`.

So the step only needs solutions for a cofinal set of `k`, which is `H2`: the open core, now free
to skip any finite or sparse set of lengths (for instance to take `k + 1` prime, or `k` of a
shape adapted to a construction).
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1

open Finset

/-- Downward closure in `k` of the split carry criterion at a fixed `n`. -/
def H1 : Prop :=
  ∀ k k' n : ℕ, k' ≤ k →
    ((∀ p : ℕ, p.Prime → p ≤ k + 1 →
        ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
          ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
      (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
        padicValNat p (n - i) ≤
          ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)) →
    ((∀ p : ℕ, p.Prime → p ≤ k' + 1 →
        ∑ i ∈ range (k' + 1), padicValNat p (n - i) ≤
          ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
      (∀ p : ℕ, p.Prime → k' + 1 < p → ∀ i ≤ k',
        padicValNat p (n - i) ≤
          ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card))

/-- The split carry criterion is solvable for arbitrarily large `k`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2.H2 := by
  intro h1 h2 k'
  obtain ⟨k, hk, n, hkn, hsmall, hlarge⟩ := h2 k'
  obtain ⟨hs, hl⟩ := h1 k k' n hk ⟨hsmall, hlarge⟩
  exact ⟨n, lt_of_le_of_lt hk hkn, hs, hl⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1
