import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2
import Mathlib

/-!
# Window Single-Hit Collapse and `Ico` Prefix Carry Reduction for `Erdos396.R1.H2.R1.H3.R2.H1`

We reduce `OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2.H1` via two unconditional
large-prime window and `Ico` carry bounds:

1. `H1`: for primes `p > k + 1` and `k < n`, the window `p`-adic valuation sum
   `∑_{i ≤ k} padicValNat p (n - i)` collapses to at most `m` whenever each term is `≤ m`.
2. `H2`: divisibility `p ^ L ∣ n + 1` forces at least `L` carries in `Ico 1 (2 * n + 1)`.
3. `H3`: aligned endpoint existence equipped with `H1` and `H2`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3

open Finset
open scoped BigOperators

/-- Large-prime single-hit collapse across `k + 1` consecutive shifts `n - i`. -/
def H1 : Prop :=
  ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m

/-- `Ico` prefix carry bound under `p ^ L ∣ n + 1`. -/
def H2 : Prop :=
  ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Aligned large-prime propagation step equipped with single-hit collapse and `Ico` prefix carries. -/
def H3 : Prop :=
  (∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m) →
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) →
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ n : ℕ, k + 2 ≤ n ∧ ((k + 2).factorial *
        ∏ p ∈ (Finset.Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → k + 2 < p →
        (n.descFactorial (k + 2)).factorization p ≤ n.centralBinom.factorization p

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2.H1 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3
