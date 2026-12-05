import OMAStatements.S_oeis_a303401

/-!
# oeis-a303401: split off the finite range

H1 is the statement for `n ≤ 200`, a finite computation checked case by case.
H2 is the open part `n > 200`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a303401_R1

open OMA.S_oeis_a303401

/-- The finite range `n ≤ 200`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 →
    (1 < n →
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n)

/-- The open part `n > 200`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    (1 < n →
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303401.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a303401_R1
