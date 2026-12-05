import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3
import Mathlib

/-!
# Erdős 396, step `R1.H2.R3.H2.R2.H2.R3.H3`: carries counted over the Kummer range

The step is the statement of `R1.H2.R3.H2.R2.H2` under two extra premises (which it does not need). Its
clauses compare valuations with base-`p` carry counts taken over the index range
`Ico 1 (2 * m + 1)`.

* `H1` (a lemma, proved in a companion pull request): for every base `p > 1` and every `m`, a
  carry index `j` (one with `p ^ j ≤ 2 * (m % p ^ j)`) satisfies `p ^ j ≤ 2 * m`, hence
  `j ≤ Nat.log p (2 * m)`; so counting carries over `Ico 1 (2 * m + 1)` or over the Kummer range
  `Icc 1 (Nat.log p (2 * m))` gives the same number.
* `H2` (the remaining core): the statement with every carry count taken over the Kummer range.

Given `H1`, `H2` is equivalent to the statement; `main` ignores the two premises of the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1

open Finset
open scoped BigOperators

/-- Carry indices of `m + m` in base `p` never exceed `Nat.log p (2 * m)`. -/
def H1 : Prop :=
  ∀ p m : ℕ, 1 < p →
    ((Ico 1 (2 * m + 1)).filter fun j => p ^ j ≤ 2 * (m % p ^ j)).card =
      ((Icc 1 (Nat.log p (2 * m))).filter fun j => p ^ j ≤ 2 * (m % p ^ j)).card

/-- The statement with the carry counts taken over the Kummer range. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * ((n - i) / p ^ padicValNat p (n - i))))).filter fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3.H3 := by
  intro h1 h2 _ _ k hk
  obtain ⟨n, hkn, hA, hB, hC⟩ := h2 k hk
  refine ⟨n, hkn, fun p hp hpk => ?_, fun p hp hpk hpk2 i hi hd => ?_,
    fun p hp hpk i hi hd => ?_⟩
  · rw [h1 p n hp.one_lt]
    exact hA p hp hpk
  · rw [h1 p n hp.one_lt]
    exact hB p hp hpk hpk2 i hi hd
  · rw [h1 p _ hp.one_lt]
    exact hC p hp hpk i hi hd

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1
