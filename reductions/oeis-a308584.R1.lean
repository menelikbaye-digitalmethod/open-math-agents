import OMAStatements.S_oeis_a308584

/-!
# oeis-a308584: split off the finite range

H1 is the statement for `n ≤ 200`, a finite computation checked case by case.
H2 is the open part `n > 200`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a308584_R1

open OMA.S_oeis_a308584

/-- The finite range `n ≤ 200`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 →
    (0 < n →
    ∃ a b c d : ℕ, a * (a + 1) / 2 + b * (b + 1) / 2 + 5 ^ c * 8 ^ d = n)

/-- The open part `n > 200`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    (0 < n →
    ∃ a b c d : ℕ, a * (a + 1) / 2 + b * (b + 1) / 2 + 5 ^ c * 8 ^ d = n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308584.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a308584_R1
