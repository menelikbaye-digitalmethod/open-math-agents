import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Kummer swap of the large-prime bound for `Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R2.H2.R1.H2`

* `H1`: Kummer: the carry count of `n + n` in base `p` is at most `v_p(C(2n, n))` (both count the same carries, by `padicValNat_choose`).
* `H2`: the remaining core with the large-prime bound stated through the carry count.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card ≤
      (Nat.centralBinom n).factorization p

/-- Remaining core. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        (Nat.centralBinom ((n - i) / p ^ (n - i).factorization p)).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨t, n, hn, hkn, hl0, hl1⟩ := h2 k hk
  refine ⟨t, n, hn, hkn, ?_, ?_⟩
  all_goals
    intro p hp
    intros
    first | exact le_trans (by apply hl0 p hp <;> assumption) (h1 p n hp) | exact le_trans (by apply hl1 p hp <;> assumption) (h1 p n hp) | (apply hl0 p hp <;> assumption) | (apply hl1 p hp <;> assumption)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
