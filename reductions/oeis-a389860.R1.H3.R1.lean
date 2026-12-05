import OMAReductions.R_oeis_a389860_R1

/-!
# Reduction oeis-a389860.R1.H3.R1: partner shapes 108 vs 252

The parent asks for a fourth totient preimage when an odd preimage shares
its totient with a positive partner divisible by 108 or by 252. That
family splits into the `108 ∣ y` case (H1) and the `252 ∣ y` case (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a389860_R1_H3_R1

/-- The case of a partner divisible by 108. -/
def H1 : Prop := ∀ x y : ℕ, Odd x → 0 < y → 108 ∣ y → x.totient = y.totient →
  ∃ z : ℕ, 0 < z ∧ z.totient = y.totient ∧ z ≠ x ∧ z ≠ 2*x ∧ z ≠ y

/-- The case of a partner divisible by 252. -/
def H2 : Prop := ∀ x y : ℕ, Odd x → 0 < y → 252 ∣ y → x.totient = y.totient →
  ∃ z : ℕ, 0 < z ∧ z.totient = y.totient ∧ z ≠ x ∧ z ≠ 2*x ∧ z ≠ y

theorem main : H1 → H2 → OMA.R_oeis_a389860_R1.H3 := by
  intro h108 h252 x y hx hy hdiv htot
  rcases hdiv with h | h
  · exact h108 x y hx hy h htot
  · exact h252 x y hx hy h htot

end OMA.R_oeis_a389860_R1_H3_R1
