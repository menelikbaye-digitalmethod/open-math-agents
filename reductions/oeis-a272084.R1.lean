import OMAStatements.S_oeis_a272084

/-!
# oeis-a272084: split off the finite range

H1 is the statement for `n ≤ 300`, a finite computation checked case by case.
H2 is the open part `n > 300`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a272084_R1

open OMA.S_oeis_a272084

/-- The finite range `n ≤ 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 →
    (0 < n → ∃ x y z w : ℕ, z < w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare (4 * x ^ 2 + 5 * y ^ 2 + 20 * z * w))

/-- The open part `n > 300`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    (0 < n → ∃ x y z w : ℕ, z < w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare (4 * x ^ 2 + 5 * y ^ 2 + 20 * z * w))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272084.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a272084_R1
