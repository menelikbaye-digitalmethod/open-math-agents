import OMAStatements.S_oeis_a280153

/-!
# oeis-a280153: split off the finite range

H1 is the statement for `n ≤ 200`, a finite computation checked case by case.
H2 is the open part `n > 200`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a280153_R1

open OMA.S_oeis_a280153

/-- The finite range `n ≤ 200`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 →
    (1 < n → ∃ x y z k : ℕ, 0 < x ∧ n = x ^ 3 + 2 * y ^ 3 + z ^ 2 + 4 ^ k)

/-- The open part `n > 200`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    (1 < n → ∃ x y z k : ℕ, 0 < x ∧ n = x ^ 3 + 2 * y ^ 3 + z ^ 2 + 4 ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280153.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a280153_R1
