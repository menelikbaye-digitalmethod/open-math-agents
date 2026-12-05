import OMAStatements.S_oeis_a303363

/-!
# oeis-a303363: split off the finite range

H1 is the statement for `n ≤ 41`, a finite computation checked case by case.
H2 is the open part `n > 41`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a303363_R1

open OMA.S_oeis_a303363

/-- The finite range `n ≤ 41`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 41 →
    (1 < n → 0 < a n)

/-- The open part `n > 41`. -/
def H2 : Prop :=
  ∀ n : ℕ, 41 < n →
    (1 < n → 0 < a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303363.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 41 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a303363_R1
