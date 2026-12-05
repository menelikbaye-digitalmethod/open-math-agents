import OMAStatements.S_oeis_a271775

-- Reduction oeis-a271775.R1 of A271775: split into finite range n <= 250 and open tail n > 250.
-- Credit: @gblacher2

namespace OMA.R_oeis_a271775_R1

/-- Finite-range verification for 0 <= n <= 250. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 250 →
    ∃ x y z w : ℕ,
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ y ≤ x ∧ z ≤ y ∧ z ≤ w ∧ IsSquare (x - y)

/-- Open tail for n > 250. -/
def H2 : Prop :=
  ∀ n : ℕ, 250 < n →
    ∃ x y z w : ℕ,
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ y ≤ x ∧ z ≤ y ∧ z ≤ w ∧ IsSquare (x - y)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271775.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a271775_R1
