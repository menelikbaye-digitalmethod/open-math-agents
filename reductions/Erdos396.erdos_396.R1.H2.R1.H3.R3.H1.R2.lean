import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3
import Mathlib

/-!
# Kummer Prefix Carry and Truncated Legendre Sum Reduction for `Erdos396.R1.H2.R1.H3.R3.H1`

We reduce the positive upper-density self-dividing run goal
`OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3.H1` via two unconditional carry lemmas
on `Icc 1 (Nat.log p (2 * n))`:

1. `H1`: `p ^ L ∣ n + 1` forces at least `L` Kummer carries in `Icc 1 (Nat.log p (2 * n))`.
2. `H2`: the truncated Legendre sum on `Icc 1 (Nat.log p (2 * n))` is bounded above
   by the Kummer carry count.
3. `H3`: positive upper density of length-`(k + 2)` self-dividing runs given `H1` and `H2`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2

open Finset
open scoped Classical

/-- Prefix Kummer carry generation from `p ^ L ∣ n + 1`. -/
def H1 : Prop :=
  ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Truncated Legendre sum upper bound by Kummer carry count. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Positive upper density of self-dividing runs equipped with prefix carry and Legendre bounds. -/
def H3 : Prop :=
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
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

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2
