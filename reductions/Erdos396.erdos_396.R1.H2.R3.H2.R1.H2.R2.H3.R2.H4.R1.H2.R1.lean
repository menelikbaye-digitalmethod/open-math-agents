import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2_H4_R1
import Mathlib

/-!
# Legendre terms as carry indicators (`R1.H2.R3.H2.R1.H2.R2.H3.R2.H4.R1.H2.R1`)

The step (under its premises) bounds the valuations of the factors `n - i` by the number of carry positions
`j ∈ [1, 2 n]` of `n + n`.

`H1` evaluates each Legendre term: `⌊2 n / p ^ j⌋ - 2 ⌊n / p ^ j⌋` is `1` when there is a carry
at position `j` (that is, `p ^ j ≤ 2 (n % p ^ j)`) and `0` otherwise.

`H2` is the step with each Legendre sum replaced by the number of carry positions in the same
range. By `H1` the two quantities are equal.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2_H4_R1_H2_R1

open Finset
open scoped BigOperators

/-- Each Legendre term of the central binomial coefficient is the carry indicator at position `j`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, 0 < p →
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0

/-- The step with the Legendre sums replaced by counts of carry positions. -/
def H2 : Prop :=
  (∀ n p j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1) →
  (∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ^ j ≤ 2 * n) →
  (∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j)) →
  ((∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
 L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
 (∀ p n : ℕ, p.Prime →
 ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
 ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
 ∀ k : ℕ, 17 ≤ k → ∃ n : ℕ, k < n ∧
 (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), (n - i).factorization p ≤
 ∑ j ∈ Finset.Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
 (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i → (n - i).factorization p ≤
 ∑ j ∈ Finset.Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2_H4_R1.H2 := by
  intro h1 h2 q1 q2 q3 q4 q5 k hk
  have e : ∀ p X : ℕ, 0 < p →
      ((Finset.Ico 1 (2 * X + 1)).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card =
      ∑ j ∈ Finset.Ico 1 (2 * X + 1), ((2 * X) / p ^ j - 2 * (X / p ^ j)) := by
    intro p X hp
    rw [Finset.card_filter]
    exact (Finset.sum_congr rfl (fun j _ => h1 p X j hp)).symm
  obtain ⟨n, hn, ha, hb⟩ := h2 q1 q2 q3 q4 q5 k hk
  exact ⟨n, hn, fun p hp hpk => by rw [e p n hp.pos]; exact ha p hp hpk,
    fun p hp hkp i hi hd => by rw [e p n hp.pos]; exact hb p hp hkp i hi hd⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2_H4_R1_H2_R1
