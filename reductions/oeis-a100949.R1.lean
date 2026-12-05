import OMAStatements.S_oeis_a100949

/-!
# oeis-a100949: split off the finite range

H1 is the statement for `n ≤ 50`, a finite computation checked case by case.
H2 is the open part `n > 50`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a100949_R1

open OMA.S_oeis_a100949

/-- The finite range `n ≤ 50`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 50 →
    (10 < n → 0 < a n)

/-- The open part `n > 50`. -/
def H2 : Prop :=
  ∀ n : ℕ, 50 < n →
    (10 < n → 0 < a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100949.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 50 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a100949_R1
