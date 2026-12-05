import OMAStatements.S_oeis_a099501

/-!
# oeis-a099501: split off the finite range

H1 is the statement for `n ≤ 30`, a finite computation checked case by case.
H2 is the open part `n > 30`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a099501_R1

open OMA.S_oeis_a099501

/-- The finite range `n ≤ 30`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 30 →
    (1 ≤ n → ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2)

/-- The open part `n > 30`. -/
def H2 : Prop :=
  ∀ n : ℕ, 30 < n →
    (1 ≤ n → ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099501.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 30 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a099501_R1
