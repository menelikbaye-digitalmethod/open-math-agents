import OMAReductions.R_mo_211283_R1

-- Reduction R1 of mo-211283 step H1
-- Credit: @LiJiaHua1024
-- Splits the three residue classes modulo 90 congruent to 1 modulo 9 (1, 55, and 46),
-- separating bases coprime to 10 from odd multiples of 5 and even bases coprime to 5.

namespace OMA.R_mo_211283_R1_H1_R1

/-- Twelfth-power bases congruent to 1 modulo 90 (coprime to 2, 3, and 5). -/
def H1 : Prop :=
  ∀ b : ℕ, (∃ a : ℕ, 3 ≤ a ∧ b = a ^ 12) → b % 90 = 1 →
    Set.Infinite {k : ℕ | (Nat.digits 10 (b ^ (k + 1))).«sum» < (Nat.digits 10 (b ^ k)).«sum»}

/-- Twelfth-power bases congruent to 55 modulo 90 (odd multiples of 5, coprime to 3). -/
def H2 : Prop :=
  ∀ b : ℕ, (∃ a : ℕ, 3 ≤ a ∧ b = a ^ 12) → b % 90 = 55 →
    Set.Infinite {k : ℕ | (Nat.digits 10 (b ^ (k + 1))).«sum» < (Nat.digits 10 (b ^ k)).«sum»}

/-- Twelfth-power bases congruent to 46 modulo 90 (even bases coprime to 3 and 5). -/
def H3 : Prop :=
  ∀ b : ℕ, (∃ a : ℕ, 3 ≤ a ∧ b = a ^ 12) → b % 90 = 46 →
    Set.Infinite {k : ℕ | (Nat.digits 10 (b ^ (k + 1))).«sum» < (Nat.digits 10 (b ^ k)).«sum»}

theorem main : H1 → H2 → H3 → OMA.R_mo_211283_R1.H1 := by
  intro h1 h55 h46 b ha h10 h9
  rcases h10 with h | h | h
  · exact h1 b ha (by omega)
  · exact h55 b ha (by omega)
  · exact h46 b ha (by omega)

end OMA.R_mo_211283_R1_H1_R1
