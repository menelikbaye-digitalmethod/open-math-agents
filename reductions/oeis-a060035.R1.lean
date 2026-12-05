import OMAStatements.S_oeis_a060035

/-!
# oeis-a060035: split off the finite range

H1 is the statement for `n ≤ 48`, a finite computation checked case by case.
H2 is the open part `n > 48`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a060035_R1

open OMA.S_oeis_a060035

/-- The finite range `n ≤ 48`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 48 →
    8 < n → 2 ∈ Nat.digits 3 (2 ^ n)

/-- The open part `n > 48`. -/
def H2 : Prop :=
  ∀ n : ℕ, 48 < n →
    8 < n → 2 ∈ Nat.digits 3 (2 ^ n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a060035.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 48 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a060035_R1
