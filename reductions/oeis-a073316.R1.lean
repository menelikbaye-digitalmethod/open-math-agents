import OMAStatements.S_oeis_a073316

/-!
# oeis-a073316: split off the finite range

H1 is the statement for `n ≤ 25`, a finite computation checked case by case.
H2 is the open part `n > 25`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a073316_R1

open OMA.S_oeis_a073316

/-- The finite range `n ≤ 25`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 25 →
    (2 ≤ n → ∀ j : ℕ, 1 ≤ j → j < n →
    ∃ d : ℕ, 0 < d ∧ d < 2 * n ∧ (2 * j + d).Prime ∧ (2 * n + d).Prime)

/-- The open part `n > 25`. -/
def H2 : Prop :=
  ∀ n : ℕ, 25 < n →
    (2 ≤ n → ∀ j : ℕ, 1 ≤ j → j < n →
    ∃ d : ℕ, 0 < d ∧ d < 2 * n ∧ (2 * j + d).Prime ∧ (2 * n + d).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073316.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 25 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a073316_R1
