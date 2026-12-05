import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2
import Mathlib

/-!
# Carry positions are at most `log_p (2 n)` (`R1.H2.R2.H2.R2.H2.R2.H3.R2.H4.R1`)

The step (under its premises) bounds the `p`-adic valuations of the factors `n - i` of the falling factorial by counts of base-`p` carry positions.

`H1` bounds carry positions: if `j ≥ 1` and `p ^ j ≤ 2 (n % p ^ j)` then `j ≤ log_p (2 n)`,
since `p ^ j ≤ 2 (n % p ^ j) ≤ 2 n`.

`H2` is the step with the carry positions counted over the range `[1, 2 n]` instead of
`[1, log_p (2 n)]`. By `H1` every carry position in that range lies in `[1, log_p (2 n)]`, so the
counts agree and `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2_H4_R1

open Finset
open scoped BigOperators

/-- A base-`p` carry position `j ≥ 1` of `n` satisfies `j ≤ log_p (2 n)`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

/-- The step with carry positions counted over `[1, 2 n]`. -/
def H2 : Prop :=
  (∀ n p j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1) →
  (∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ^ j ≤ 2 * n) →
  (∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j)) →
  ((∀ p n : ℕ, p.Prime →
 ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
 ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
 (∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
 (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
 ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m) →
 ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
 (∃ L : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ k + 1 →
 p ^ L p ∣ n + 1 ∧
 (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ L p) ∧
 (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i : ℕ, i ≤ k →
 (n - i).factorization p ≤
 ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2.H4 := by
  intro h1 h2 a b c d e k hk
  have sub : ∀ p X : ℕ, p.Prime →
      ((Finset.Ico 1 (2 * X + 1)).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * X))).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
    intro p X hp
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj.1.1, h1 p X j hp hj.1.1 hj.2⟩, hj.2⟩
  obtain ⟨n, hn, ha, hb⟩ := h2 a b c d e k hk
  exact ⟨n, hn, ha, fun p hp hkp i hi => (hb p hp hkp i hi).trans (sub p n hp)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2_H4_R1
