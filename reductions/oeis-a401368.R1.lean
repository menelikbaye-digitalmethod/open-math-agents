import OMAStatements.S_oeis_a401368

/-!
# oeis-a401368: split off the finite range

H1 is the statement for `n ≤ 300`, a finite computation checked case by case.
H2 is the open part `n > 300`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a401368_R1

open OMA.S_oeis_a401368

/-- The finite range `n ≤ 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 →
    (2 < n → ∃ p q : ℕ, IsTwinPrime p ∧ IsCousinPrime q ∧ p + q = 2 * n)

/-- The open part `n > 300`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    (2 < n → ∃ p q : ℕ, IsTwinPrime p ∧ IsCousinPrime q ∧ p + q = 2 * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401368.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a401368_R1
