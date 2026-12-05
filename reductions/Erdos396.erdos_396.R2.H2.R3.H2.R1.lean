import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3
import Mathlib

/-!
# Complementary Sieve and Higher-Scale Remainder Reduction for `R2.H2.R3.H2`

We split `OMA.R_Erdos396_erdos_396_R2_H2_R3.H2` into three steps:
1. `H1`: complementary cardinality lower bound `E.card + m < T → m < (range T \ E).card`.
2. `H2`: any higher-scale Kummer carry `p ^ j ≤ 2 * (n % p ^ j)` (`2 ≤ j`) simultaneously
   implies `p ^ 2 ≤ 2 * n` and the strict Legendre jump `2 * (n / p ^ j) < (2 * n) / p ^ j`.
3. `H3`: complementary bad-set sieve phrased via higher-scale (`2 ≤ j`) Kummer remainders.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1

open Finset

/-- Complementary cardinality bound inside `Finset.range T`. -/
def H1 : Prop :=
  ∀ (T m : ℕ) (E : Finset ℕ), E ⊆ range T → E.card + m < T → m < (range T \ E).card

/-- A higher-scale carry `p ^ j ≤ 2 * (n % p ^ j)` (`2 ≤ j`) forces both `p ^ 2 ≤ 2 * n`
and `2 * (n / p ^ j) < (2 * n) / p ^ j`. -/
def H2 : Prop :=
  ∀ n p j : ℕ, p.Prime → 2 ≤ j → p ^ j ≤ 2 * (n % p ^ j) →
    p ^ 2 ≤ 2 * n ∧ 2 * (n / p ^ j) < (2 * n) / p ^ j

/-- Complementary exceptional-set sieve for higher-scale (`2 ≤ j`) Kummer carries. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R3.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, hkB, hBM⟩ := h3 k
  refine ⟨B, hkB, fun M hkM hsmooth => ?_⟩
  obtain ⟨T, E, hET, hEcard, hgood⟩ := hBM M hkM hsmooth
  refine ⟨T, range T \ E, Finset.sdiff_subset, h1 T _ E hET hEcard, ?_⟩
  intro t ht p hp hBp i hik hdvd
  rw [Finset.mem_sdiff, Finset.mem_range] at ht
  obtain ⟨j, hj2, hrem⟩ := hgood t ht.1 ht.2 p hp hBp i hik hdvd
  obtain ⟨hsq, hjump⟩ := h2 (M * (t + 1) - 1) p j hp hj2 hrem
  exact ⟨hsq, j, hj2, hjump⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1
