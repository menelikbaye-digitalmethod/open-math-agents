import OMAStatements.S_oeis_a352628

/-!
# oeis-a352628: split off the finite range

H1 is the statement for `n ≤ 200`, a finite computation checked case by case.
H2 is the open part `n > 200`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a352628_R1

open OMA.S_oeis_a352628

/-- The finite range `n ≤ 200`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 →
    ∃ a b c d : ℕ,
    n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2

/-- The open part `n > 200`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    ∃ a b c d : ℕ,
    n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352628.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a352628_R1
