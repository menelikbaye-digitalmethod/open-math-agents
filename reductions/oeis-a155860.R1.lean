import OMAStatements.S_oeis_a155860

/-!
# oeis-a155860: split off the finite range

H1 is the statement for `m ≤ 300`, a finite computation checked case by case.
H2 is the open part `m > 300`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a155860_R1

open OMA.S_oeis_a155860

/-- The finite range `m ≤ 300`. -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 →
    (Odd m → 10 < m → ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧
    p + 2 ^ x + 3 * 2 ^ y = m)

/-- The open part `m > 300`. -/
def H2 : Prop :=
  ∀ m : ℕ, 300 < m →
    (Odd m → 10 < m → ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧
    p + 2 ^ x + 3 * 2 ^ y = m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a155860.main := by
  intro h1 h2 m
  rcases Nat.lt_or_ge 300 m with hN | hN
  · exact h2 m hN
  · exact h1 m hN

end OMA.R_oeis_a155860_R1
