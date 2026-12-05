import OMAStatements.S_oeis_a306790

/-!
# oeis-a306790: split off the finite range

H1 is the statement for `n ≤ 300`, a finite computation checked case by case.
H2 is the open part `n > 300`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a306790_R1

open OMA.S_oeis_a306790

/-- The finite range `n ≤ 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 →
    (0 < n →
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
    x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
    ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ))

/-- The open part `n > 300`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    (0 < n →
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
    x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
    ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306790.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a306790_R1
