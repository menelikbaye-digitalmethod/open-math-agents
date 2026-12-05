import OMAStatements.S_oeis_a307981

/-!
# oeis-a307981: split off the finite range

H1 is the statement for `n ≤ 200`, a finite computation checked case by case.
H2 is the open part `n > 200`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a307981_R1

open OMA.S_oeis_a307981

/-- The finite range `n ≤ 200`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 →
    ∃ x y z w : ℕ,
    x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = n

/-- The open part `n > 200`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    ∃ x y z w : ℕ,
    x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307981.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a307981_R1
