import OMAStatements.S_oeis_a214834

/-!
# oeis-a214834: split off the finite range

H1 is the statement for `k ≤ 200`, a finite computation checked case by case.
H2 is the open part `k > 200`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a214834_R1

open OMA.S_oeis_a214834

/-- The finite range `k ≤ 200`. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 200 →
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime)

/-- The open part `k > 200`. -/
def H2 : Prop :=
  ∀ k : ℕ, 200 < k →
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214834.main := by
  intro h1 h2 k
  rcases Nat.lt_or_ge 200 k with hN | hN
  · exact h2 k hN
  · exact h1 k hN

end OMA.R_oeis_a214834_R1
