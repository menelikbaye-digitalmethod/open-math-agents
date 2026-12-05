import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1
import Mathlib

/-!
# Window Single-Hit Collapse and `Ico` Legendre Sum Reduction for `Erdos396.R1.H2.R1.H2.R1.H2`

We reduce `OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.H2` via two unconditional
large-prime window and `Ico` carry bounds:

1. `H1`: for primes `p > k + 1` and `k < n`, the window `p`-adic valuation sum
   `∑_{i ≤ k} padicValNat p (n - i)` collapses to at most `m` whenever each term is `≤ m`.
2. `H2`: the `Ico 1 (2n + 1)` Legendre sum is bounded above by the Kummer carry count.
3. `H3`: residual progression parameter existence equipped with `H1` and `H2`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3

open Finset

/-- Large-prime single-hit collapse across `k + 1` consecutive shifts `n - i`. -/
def H1 : Prop :=
  ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m

/-- `Ico` Legendre quotient-difference sum bounded by Kummer carry count. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Residual progression parameter existence equipped with single-hit collapse and Legendre bound. -/
def H3 : Prop :=
  (∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) →
  ∃ t : ℕ,
    let M := 2431 * Nat.factorial 18
    let n := M * (t + 1) - 1
    ∀ i ∈ range 18, let q := M / (i + 1) * (t + 1) - 1
      ∀ p ∈ q.primeFactors, q.factorization p ≤
        ((Ico 1 (Nat.log p (n + n) + 1)).filter fun a =>
          p ^ a ≤ n % p ^ a + n % p ^ a).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3
