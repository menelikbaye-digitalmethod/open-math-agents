import OMAStatements.S_oeis_a032448

/-!
# Reduction oeis-a032448.R1 of A032448: Smallest prime congruent to -1 mod p.
Splits the conjecture at p = 300 into a finite range H1 and the open tail H2.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a032448_R1

def H1 : Prop := ∀ p : ℕ, p ≤ 300 → Nat.Prime p → ∃ q : ℕ, Nat.Prime q ∧ p ∣ (q + 1) ∧ q ≤ p ^ 2 - 1

def H2 : Prop := ∀ p : ℕ, 300 < p → Nat.Prime p → ∃ q : ℕ, Nat.Prime q ∧ p ∣ (q + 1) ∧ q ≤ p ^ 2 - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a032448.main := by
  intro h1 h2 p hp
  rcases Nat.lt_or_ge 300 p with h | h
  · exact h2 p h hp
  · exact h1 p h hp

end OMA.R_oeis_a032448_R1
