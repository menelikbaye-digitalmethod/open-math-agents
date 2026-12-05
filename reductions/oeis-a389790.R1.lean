import OMAStatements.S_oeis_a389790

/-!
# oeis-a389790: split off the finite range

H1 is the statement for `n ≤ 700`, a finite computation checked case by case.
H2 is the open part `n > 700`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a389790_R1

open OMA.S_oeis_a389790

/-- The finite range `n ≤ 700`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 700 →
    (474 ≤ n → ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧
    IsNextPrime q q' ∧ 2 * n = p + p' + q + q')

/-- The open part `n > 700`. -/
def H2 : Prop :=
  ∀ n : ℕ, 700 < n →
    (474 ≤ n → ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧
    IsNextPrime q q' ∧ 2 * n = p + p' + q + q')

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389790.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 700 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a389790_R1
