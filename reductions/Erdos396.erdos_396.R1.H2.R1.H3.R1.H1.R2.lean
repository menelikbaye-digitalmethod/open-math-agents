import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1
import Mathlib

/-!
# Kummer Prefix Carry and Truncated Legendre Sum Reduction for `Erdos396.R1.H2.R1.H3.R1.H1`

We reduce the squared-factorial aligned propagation step
`OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1.H1` via two unconditional carry lemmas
on `Icc 1 (Nat.log p (2 * n))`:

1. `H1`: `p ^ L ∣ n + 1` forces at least `L` carries in `Icc 1 (Nat.log p (2 * n))`.
2. `H2`: the truncated Legendre sum on `Icc 1 (Nat.log p (2 * n))` is bounded above
   by the Kummer carry count.
3. `H3`: squared-factorial aligned large-prime certificate existence given `H1` and `H2`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2

open Finset

/-- Prefix Kummer carry generation from `p ^ L ∣ n + 1`. -/
def H1 : Prop :=
  ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Truncated Legendre sum upper bound by Kummer carry count. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Squared-factorial aligned window propagation equipped with `H1` and `H2`. -/
def H3 : Prop :=
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ a : ℕ, (k + 2).factorial ^ 2 ∣ a + (k + 2) + 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ k + 2 → ∀ p : ℕ, p.Prime → k + 2 < p →
        (a + j).factorization p ≤ (a + j).centralBinom.factorization p

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2
