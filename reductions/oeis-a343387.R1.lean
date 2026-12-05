import OMAStatements.S_oeis_a343387

/-!
# A343387: split off the finite range

H1 is Sun's conjecture for `n ≤ 300`, with an explicit representation
`n = x² + ⌊y²/2⌋ + ⌊z⁴/8⌋` for each `n`. H2 is the open part `n > 300`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a343387_R1

/-- The finite range `n ≤ 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n

/-- The open part `n > 300`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343387.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a343387_R1
