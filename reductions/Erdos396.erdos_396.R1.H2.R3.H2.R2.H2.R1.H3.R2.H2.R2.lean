import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2
import Mathlib

/-!
# Nested reduction of step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R2.H2

The target is the Erdos-396 core existence statement for every k >= 5. H1 is that target
with exactly one substantive extra premise, (k + 1 < 2 ^ (k + 1)): deleting that single premise recovers
the target verbatim. It is the only regime the parent reduction still needs.

H2 is the proved complementary bridge. Its extra premise is the negation of the same
arithmetic fact, which Mathlib proves unconditionally as Nat.lt_two_pow_self, so H2 is
established outright with no target hypothesis and no imported step. main splits on that
fact and passes the matching branch of H1 or H2 to the target.

Credit: @PetrouilFan
-/

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R2.H2.R2 of step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R2.H2
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R2

/-- The target with one substantive extra premise: k + 1 < 2 ^ (k + 1). -/
def H1 : Prop := ∀ k : ℕ, 5 ≤ k → (k + 1 < 2 ^ (k + 1)) → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p ((n - i) / p ^ padicValNat p (n - i)) + 2)).filter
          fun j => p ≤ 2 * ((((n - i) / p ^ padicValNat p (n - i)) / p ^ (j - 1)) % p)).card)

/-- The complementary regime: the negation of k + 1 < 2 ^ (k + 1) is impossible. -/
def H2 : Prop := ∀ k : ℕ, 5 ≤ k → ¬ (k + 1 < 2 ^ (k + 1)) → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p ((n - i) / p ^ padicValNat p (n - i)) + 2)).filter
          fun j => p ≤ 2 * ((((n - i) / p ^ padicValNat p (n - i)) / p ^ (j - 1)) % p)).card)

lemma small_exponent_bridge : H2 := by
  intro k hk hsmall
  exact False.elim (hsmall (Nat.lt_two_pow_self (n := k + 1)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2.H2 := by
  intro h1 h2 k hk
  by_cases hbig : (k + 1 < 2 ^ (k + 1))
  · exact h1 k hk hbig
  · exact h2 k hk hbig

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R2
