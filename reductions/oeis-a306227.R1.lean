import OMAStatements.S_oeis_a306227

/-!
# oeis-a306227: split off the finite range

H1 is the statement for `n ≤ 200`, a finite computation checked case by case.
H2 is the open part `n > 200`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a306227_R1

open OMA.S_oeis_a306227

/-- The finite range `n ≤ 200`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 →
    (0 < n → ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧
    n = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2)

/-- The open part `n > 200`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    (0 < n → ∃ w x y z : ℕ, w ≤ 1 ∧ w ≤ x ∧ y < z ∧
    n = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306227.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a306227_R1
