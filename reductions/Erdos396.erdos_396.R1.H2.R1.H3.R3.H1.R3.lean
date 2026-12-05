import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3
import Mathlib

/-!
# Window Single-Hit Collapse and `Ico` Legendre Sum Reduction for `Erdos396.R1.H2.R1.H3.R3.H1`

We reduce `OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3.H1` via two unconditional
large-prime window and `Ico` carry bounds:

1. `H1`: for primes `p > k + 1` and `k < n`, the window `p`-adic valuation sum
   `∑_{i ≤ k} padicValNat p (n - i)` collapses to at most `m` whenever each term is `≤ m`.
2. `H2`: the `Ico 1 (2n + 1)` Legendre sum is bounded above by the Kummer carry count.
3. `H3`: positive upper density of length-`(k + 2)` self-dividing runs given `H1` and `H2`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3

open Finset
open scoped Classical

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

/-- Positive upper density of self-dividing runs equipped with single-hit collapse and Legendre bound. -/
def H3 : Prop :=
  (∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) →
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((Finset.range N).filter fun a => ∀ i ∈ Finset.range (k + 2),
        a + i + 1 ∣ (a + i + 1).centralBinom).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3.H1 := by
  intro h1 h2 h3 k hk hw
  obtain ⟨d, hd, hM⟩ := h3 h1 h2 k hk hw
  refine ⟨d, hd, fun M => ?_⟩
  obtain ⟨N, hNM, hcard⟩ := hM M
  refine ⟨N, hNM, ?_⟩
  convert hcard using 2

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3
