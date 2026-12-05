import OMAStatements.S_oeis_a224496
import Mathlib

namespace OMA.R_oeis_a224496_R1

open OMA.S_oeis_a224496

/-- Every odd prime p admits k ≥ 1 with the four-step chain from p all prime. -/
def H1 : Prop := ∀ p : ℕ, Nat.Prime p → p ≠ 2 → ∃ k : ℕ, 0 < k ∧
    (Nat.Prime (step k p) ∧ Nat.Prime (step k (step k p)) ∧
     Nat.Prime (step k (step k (step k p))) ∧
     Nat.Prime (step k (step k (step k (step k p)))))

/-- The prime 2 admits k ≥ 1 with the four-step chain from 2 all prime. -/
def H2 : Prop := ∃ k : ℕ, 0 < k ∧
    (Nat.Prime (step k 2) ∧ Nat.Prime (step k (step k 2)) ∧
     Nat.Prime (step k (step k (step k 2))) ∧
     Nat.Prime (step k (step k (step k (step k 2)))))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224496.main := by
  intro h1 h2 n _
  have hp : Nat.Prime (Nat.nth Nat.Prime (n - 1)) := Nat.prime_nth_prime _
  by_cases h : Nat.nth Nat.Prime (n - 1) = 2
  · rw [h]; exact h2
  · exact h1 _ hp h

end OMA.R_oeis_a224496_R1
