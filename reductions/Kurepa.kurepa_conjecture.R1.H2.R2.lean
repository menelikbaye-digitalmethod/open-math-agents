import OMAReductions.R_Kurepa_kurepa_conjecture_R1
import Mathlib

namespace OMA.R_Kurepa_kurepa_conjecture_R1_H2_R2

open Kurepa

/-- Every prime in (50000, 200000] is not a Kurepa prime. -/
def H1 : Prop := ∀ p : ℕ, 50000 < p → p ≤ 200000 → p.Prime → left_factorial p % p ≠ 0

/-- Every prime above 200000 is not a Kurepa prime. -/
def H2 : Prop := ∀ p : ℕ, 200000 < p → p.Prime → left_factorial p % p ≠ 0

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_R1.H2 := by
  intro h1 h2 p hp hp_prime
  rcases Nat.lt_or_ge 200000 p with h | h
  · exact h2 p h hp_prime
  · exact h1 p hp h hp_prime

end OMA.R_Kurepa_kurepa_conjecture_R1_H2_R2