import OMAStatements.S_oeis_a390799

/-!
# oeis-a390799: split off the finite range

H1 is the statement for `n ≤ 40`, a finite computation checked case by case.
H2 is the open part `n > 40`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a390799_R1

open OMA.S_oeis_a390799

/-- The finite range `n ≤ 40`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 40 →
    (0 < n → 0 < a n)

/-- The open part `n > 40`. -/
def H2 : Prop :=
  ∀ n : ℕ, 40 < n →
    (0 < n → 0 < a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390799.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 40 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a390799_R1
