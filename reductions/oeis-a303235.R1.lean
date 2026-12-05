import OMAStatements.S_oeis_a303235

/-!
# oeis-a303235: split off the finite range

H1 is the statement for `n ≤ 200`, a finite computation checked case by case.
H2 is the open part `n > 200`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a303235_R1

open OMA.S_oeis_a303235

/-- The finite range `n ≤ 200`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 →
    (1 < n → ∃ x y a b : ℕ, x ≤ y ∧
    n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2)

/-- The open part `n > 200`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    (1 < n → ∃ x y a b : ℕ, x ≤ y ∧
    n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303235.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a303235_R1
