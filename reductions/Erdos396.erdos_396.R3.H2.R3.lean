import OMAReductions.R_Erdos396_erdos_396_R3
import Mathlib

/-!
# Legendre Quotient-Difference Sum Reformulation for Erdős 396 (`R3.H2.R3`)

Rewrites the combinatorial carry count into Legendre's floor-quotient difference sum
`∑_{j=1}^{2n} ((2 * n) / p ^ j - 2 * (n / p ^ j))`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3

open Finset

/-- Legendre floor-quotient difference sum lower-bounds the base-`p` carry count. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Solvability of the Legendre floor-quotient difference inequality across all primes. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

lemma le_trans_nat {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Nat.le_trans h1 h2

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hleg⟩ := h2 k
  exact ⟨n, hkn, fun p hp => le_trans_nat (hleg p hp) (h1 p n hp)⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R3
