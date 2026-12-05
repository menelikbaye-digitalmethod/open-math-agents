import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R1
import Mathlib

/-!
# Legendre terms as carry indicators (`R1.H2.R1.H3.R1.H1.R2.H3.R1.H2.R1`)

The step (under its two premises) bounds `p`-adic valuations by the number of carry positions
`r ∈ [1, 2 m]` of `m + m`.

`H1` evaluates each Legendre term: `⌊2 n / p ^ j⌋ - 2 ⌊n / p ^ j⌋` is `1` when there is a carry
at position `j` (that is, `p ^ j ≤ 2 (n % p ^ j)`) and `0` otherwise.

`H2` is the step with each Legendre sum replaced by the number of carry positions in the same
range. By `H1` the two quantities are equal.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R1_H2_R1

open Finset

/-- Each Legendre term of the central binomial coefficient is the carry indicator at position `j`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, 0 < p →
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0

/-- The step with the Legendre sums replaced by counts of carry positions. -/
def H2 : Prop :=
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ a : ℕ, (k + 2).factorial ^ 2 ∣ a + (k + 2) + 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ k + 2 → ∀ p : ℕ, p.Prime → k + 2 < p →
        (a + j).factorization p ≤ ∑ r ∈ Finset.Ico 1 (2 * (a + j) + 1), ((2 * (a + j)) / p ^ r - 2 * ((a + j) / p ^ r))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R1.H2 := by
  intro h1 h2 q1 q2 k hk hw
  have e : ∀ p X : ℕ, 0 < p →
      ((Finset.Ico 1 (2 * X + 1)).filter fun r => p ^ r ≤ 2 * (X % p ^ r)).card =
      ∑ r ∈ Finset.Ico 1 (2 * X + 1), ((2 * X) / p ^ r - 2 * (X / p ^ r)) := by
    intro p X hp
    rw [Finset.card_filter]
    exact (Finset.sum_congr rfl (fun j _ => h1 p X j hp)).symm
  obtain ⟨a, ha, h⟩ := h2 q1 q2 k hk hw
  exact ⟨a, ha, fun j hj0 hjk p hp hkp => by rw [e p (a + j) hp.pos]; exact h j hj0 hjk p hp hkp⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R1_H2_R1
