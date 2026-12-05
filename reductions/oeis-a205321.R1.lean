import OMAStatements.S_oeis_a205321

/-!
# oeis-a205321: split off the finite range

H1 is the statement for `n ≤ 12`, a finite computation checked case by case.
H2 is the open part `n > 12`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a205321_R1

open OMA.S_oeis_a205321

/-- The finite range `n ≤ 12`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 12 →
    (1 ≤ n →
    ∃ k : ℕ, ((2 ^ n + k) * 2 ^ n - 1).Prime ∧ ((2 ^ n + k) * 2 ^ n + 1).Prime)

/-- The open part `n > 12`. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 < n →
    (1 ≤ n →
    ∃ k : ℕ, ((2 ^ n + k) * 2 ^ n - 1).Prime ∧ ((2 ^ n + k) * 2 ^ n + 1).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205321.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 12 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a205321_R1
