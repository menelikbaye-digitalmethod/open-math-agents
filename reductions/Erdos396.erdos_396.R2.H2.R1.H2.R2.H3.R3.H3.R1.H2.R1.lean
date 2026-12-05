import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R1
import Mathlib

/-!
# Large last digits (`R2.H2.R1.H2.R2.H3.R3.H3.R1.H2.R1`)

The step (under its four premises) asks for a large digit of `n` at the large primes with a given last digit.

`H1` handles large last digits: if `n % p = i` and `p ≤ 2 i`, then the digit at position `0`
is large, `p ≤ 2 (n / p ^ 0 % p)`.

`H2` is the step for the remaining last digits, those with `2 i < p`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R1_H2_R1

open Finset
open scoped BigOperators

/-- A last digit `i` with `p ≤ 2 i` is a large digit at position `0`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, n % p = i → p ≤ 2 * i → ∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)

/-- The step restricted to the last digits `i` with `2 i < p`. -/
def H2 : Prop :=
  (∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom) →
  (∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0) →
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
  L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
  ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
  ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
  (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
  ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
  (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
  ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
  (M * (t + 1) - 1) % p = i → 2 * i < p →
  ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R1.H2 := by
  intro h1 h2 q1 q2 q3 q4 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 q1 q2 q3 q4 k
  refine ⟨B, hB2, hkB, fun M hM hs => ?_⟩
  obtain ⟨T, G, hG, hc, hg⟩ := h M hM hs
  refine ⟨T, G, hG, hc, fun t ht p hp hBp i hi hr => ?_⟩
  by_cases hpi : p ≤ 2 * i
  · exact h1 _ p i hr hpi
  · exact hg t ht p hp hBp i hi hr (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R1_H2_R1
