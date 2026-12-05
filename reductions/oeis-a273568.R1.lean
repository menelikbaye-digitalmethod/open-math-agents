import OMAStatements.S_oeis_a273568

/-!
# oeis-a273568: split off the finite range

H1 is the statement for `n ≤ 300`, a finite computation checked case by case.
H2 is the open part `n > 300`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a273568_R1

open OMA.S_oeis_a273568

/-- The finite range `n ≤ 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 →
    (∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
    ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3)

/-- The open part `n > 300`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    (∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
    ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273568.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a273568_R1
