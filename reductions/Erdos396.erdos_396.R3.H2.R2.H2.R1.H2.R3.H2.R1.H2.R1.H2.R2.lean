import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# Carry positions are at most `log_p (2 n)` (`R3.H2.R2.H2.R1.H2.R3.H2.R1.H2.R1.H2.R2`)

The step asks for `n` with `n + 1` a multiple of `(k + 1)! ^ (k + 1)` such that the `p`-adic valuations of
the factors `n - i` at the large primes are bounded by carry counts of `n + n`.

`H1` bounds carry positions: if `j ≥ 1` and `p ^ j ≤ 2 (n % p ^ j)` then `j ≤ log_p (2 n)`,
since `p ^ j ≤ 2 (n % p ^ j) ≤ 2 n`.

`H2` is the step with the carry positions counted over the range `[1, 2 n]` instead of
`[1, log_p (2 n)]`. By `H1` every carry position in that range lies in `[1, log_p (2 n)]`, so the
counts agree and `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2

open Finset

/-- A base-`p` carry position `j ≥ 1` of `n` satisfies `j ≤ log_p (2 n)`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

/-- The step with carry positions counted over `[1, 2 n]`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k < n ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 K
  have sub : ∀ p X : ℕ, p.Prime →
      ((Finset.Ico 1 (2 * X + 1)).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * X))).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
    intro p X hp
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj.1.1, h1 p X j hp hj.1.1 hj.2⟩, hj.2⟩
  obtain ⟨k, hK, t, n, he, hn, h⟩ := h2 K
  exact ⟨k, hK, t, n, he, hn, fun p hp hkp i hi hd => (h p hp hkp i hi hd).trans (sub p n hp)⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2
