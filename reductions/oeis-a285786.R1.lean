import OMAStatements.S_oeis_a285786

/-!
# oeis-a285786: split off the finite range

H1 is the statement for `n ≤ 150`, a finite computation checked case by case.
H2 is the open part `n > 150`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a285786_R1

open OMA.S_oeis_a285786

/-- The finite range `n ≤ 150`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 →
    (1 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ≤ 2 * n ^ 2)

/-- The open part `n > 150`. -/
def H2 : Prop :=
  ∀ n : ℕ, 150 < n →
    (1 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ≤ 2 * n ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285786.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 150 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a285786_R1
