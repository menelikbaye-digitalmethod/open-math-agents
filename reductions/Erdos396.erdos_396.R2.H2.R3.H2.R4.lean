import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3
import Mathlib

/-!
# Erdős 396, step `R2.H2.R3.H2`: the square bound is implied by a higher-scale jump

The step asks, on a `B`-smooth progression `n = M * (t + 1) - 1`, for many `t` such that every
prime `p > B` dividing some `n - i` (`i ≤ k`) satisfies both `p ^ 2 ≤ 2 * n` and a Legendre
quotient jump `2 * (n / p ^ j) < (2 * n) / p ^ j` at some scale `j ≥ 2`.

* `H1` (a lemma, proved in a companion pull request): for `p > 0` and `j ≥ 2`, a jump
  `2 * (n / p ^ j) < (2 * n) / p ^ j` forces `(2 * n) / p ^ j ≥ 1`, hence `p ^ j ≤ 2 * n`, and
  so `p ^ 2 ≤ p ^ j ≤ 2 * n`.
* `H2` (the remaining core): the same sieve asking only for the higher-scale jump at every such
  prime; the square bound `p ^ 2 ≤ 2 * n` is no longer required.

Given `H1`, `H2` is equivalent to the step; `main` recovers the square bound from the jump.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4

open Finset

/-- A Legendre quotient jump at a scale `j ≥ 2` forces `p ^ 2 ≤ 2 * n`. -/
def H1 : Prop :=
  ∀ n p j : ℕ, 0 < p → 2 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ^ 2 ≤ 2 * n

/-- The higher-scale jump sieve without the square bound. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 2 ≤ j ∧
            2 * ((M * (t + 1) - 1) / p ^ j) < (2 * (M * (t + 1) - 1)) / p ^ j

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨B, hkB, hBM⟩ := h2 k
  refine ⟨B, hkB, fun M hkM hsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := hBM M hkM hsmooth
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hik hdvd => ?_⟩
  obtain ⟨j, hj2, hjump⟩ := hG t ht p hp hBp i hik hdvd
  exact ⟨h1 _ p j hp.pos hj2 hjump, j, hj2, hjump⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4
