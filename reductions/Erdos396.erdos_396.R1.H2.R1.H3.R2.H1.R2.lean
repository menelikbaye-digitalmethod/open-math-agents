import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2
import Mathlib

/-!
# Kummer Prefix Carry and Truncated Legendre Sum Reduction for `Erdos396.R1.H2.R1.H3.R2.H1`

We reduce the aligned large-prime propagation step `OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2.H1`
using two unconditional carry bounds on `Icc 1 (Nat.log p (2 * n))`:

1. `H1`: divisibility `p ^ L ∣ n + 1` forces at least `L` Kummer carries in
   `Icc 1 (Nat.log p (2 * n))`.
2. `H2`: the truncated Legendre sum on `Icc 1 (Nat.log p (2 * n))` is bounded above
   by the Kummer carry count.
3. `H3`: aligned endpoint existence equipped with `H1` and `H2`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2

open Finset
open scoped BigOperators

/-- Prefix Kummer carry generation from `p ^ L ∣ n + 1`. -/
def H1 : Prop :=
  ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Truncated Legendre sum upper bound by Kummer carry count. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Aligned large-prime propagation step equipped with prefix carry and Legendre bounds. -/
def H3 : Prop :=
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ n : ℕ, k + 2 ≤ n ∧ ((k + 2).factorial *
        ∏ p ∈ (Finset.Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → k + 2 < p →
        (n.descFactorial (k + 2)).factorization p ≤ n.centralBinom.factorization p

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2.H1 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2
