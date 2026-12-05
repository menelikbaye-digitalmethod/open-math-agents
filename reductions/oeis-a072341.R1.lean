import OMAStatements.S_oeis_a072341

/-!
# oeis-a072341: split off the finite range

H1 is the statement for `n ≤ 60`, a finite computation checked case by case.
H2 is the open part `n > 60`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a072341_R1

open OMA.S_oeis_a072341

/-- The finite range `n ≤ 60`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 60 →
    1 ≤ n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

/-- The open part `n > 60`. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n →
    1 ≤ n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072341.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 60 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a072341_R1
