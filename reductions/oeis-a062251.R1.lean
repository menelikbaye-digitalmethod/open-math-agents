import OMAStatements.S_oeis_a062251

/-!
# oeis-a062251: split off the finite range

H1 is the statement for `n ≤ 100`, a finite computation checked case by case.
H2 is the open part `n > 100`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a062251_R1

open OMA.S_oeis_a062251

/-- The finite range `n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 100 →
    1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1)

/-- The open part `n > 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a062251.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 100 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a062251_R1
