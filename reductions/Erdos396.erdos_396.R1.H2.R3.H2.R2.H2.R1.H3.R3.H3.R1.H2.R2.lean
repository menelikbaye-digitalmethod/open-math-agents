import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1
import Mathlib

/-!
# Digit count over the full range `Ico 1 (2X + 1)` for `Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R3.H3.R1.H2`

* `H1`: base-`p` digits of `X` vanish beyond position `log_p X`, so counting high digits over `Ico 1 (2X + 1)` gives at
  most the count over the original range.
* `H2`: the remaining core with every digit count taken over `Ico 1 (2X + 1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1_H2_R2

open Finset

def H1 : Prop :=
  ∀ p X : ℕ, p.Prime →
    ((Ico 1 (2 * X + 1)).filter fun j => p ≤ 2 * ((X / p ^ (j - 1)) % p)).card ≤
      ((Finset.Ico 1 (Nat.log p X + 2)).filter fun j => p ≤ 2 * ((X / p ^ (j - 1)) % p)).card

/-- Remaining core. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k < n ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Ico 1 (2 * n + 1)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter fun j => p ≤ 2 * ((((n - i) / p ^ padicValNat p (n - i)) / p ^ (j - 1)) % p)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨t, n, hn, hkn, hl0, hl1⟩ := h2 k hk
  refine ⟨t, n, hn, hkn, ?_, ?_⟩
  all_goals
    intro p hp
    intros
    first | exact le_trans (by apply hl0 p hp <;> assumption) (h1 p _ hp) | exact le_trans (by apply hl1 p hp <;> assumption) (h1 p _ hp) | (apply hl0 p hp <;> assumption) | (apply hl1 p hp <;> assumption)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1_H2_R2
