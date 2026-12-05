import OMAStatements.S_oeis_a211995

/-!
# oeis-a211995: split off the finite range

H1 is the statement for `n ≤ 42`, a finite computation checked case by case.
H2 is the open part `n > 42`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a211995_R1

open OMA.S_oeis_a211995

/-- The finite range `n ≤ 42`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 42 →
    2 < n → 0 < a n

/-- The open part `n > 42`. -/
def H2 : Prop :=
  ∀ n : ℕ, 42 < n →
    2 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a211995.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 42 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a211995_R1
