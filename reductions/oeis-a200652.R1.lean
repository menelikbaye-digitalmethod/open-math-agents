import OMAStatements.S_oeis_a200652

/-!
# oeis-a200652: split off the finite range

H1 is the statement for `n ≤ 560`, a finite computation checked case by case.
H2 is the open part `n > 560`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a200652_R1

open OMA.S_oeis_a200652

/-- The finite range `n ≤ 560`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 560 →
    (433 < n →
    ∃ m : ℕ, n * (n + 1) ≤ m + 2 ∧ m < n * (n + 1) + 2 * n ∧ m.Prime ∧ (m + 2).Prime)

/-- The open part `n > 560`. -/
def H2 : Prop :=
  ∀ n : ℕ, 560 < n →
    (433 < n →
    ∃ m : ℕ, n * (n + 1) ≤ m + 2 ∧ m < n * (n + 1) + 2 * n ∧ m.Prime ∧ (m + 2).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a200652.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 560 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a200652_R1
