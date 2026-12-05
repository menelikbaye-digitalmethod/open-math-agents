import OMAStatements.S_oeis_a391038

/-!
# oeis-a391038: split off the finite range

H1 is the statement for `n ≤ 300`, a finite computation checked case by case.
H2 is the open part `n > 300`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a391038_R1

open OMA.S_oeis_a391038

/-- The finite range `n ≤ 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 →
    (0 < n → ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧
    OneOrOddPrime r ∧ OneOrOddPrime s ∧
    n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4)

/-- The open part `n > 300`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    (0 < n → ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧
    OneOrOddPrime r ∧ OneOrOddPrime s ∧
    n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391038.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a391038_R1
