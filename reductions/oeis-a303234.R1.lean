import OMAStatements.S_oeis_a303234

-- Reduction oeis-a303234.R1 of A303234: Zhi-Wei Sun conjecture split at n = 300.
-- Credit: @gblacher2

namespace OMA.R_oeis_a303234_R1

open OMA.S_oeis_a303234

/-- Finite range: every n with 1 < n <= 300 is a sum of two terms of A303234. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 300 → ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = n

/-- Open tail: every n > 300 is a sum of two terms of A303234. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303234.main := by
  intro h1 h2 n hgt
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n hgt h

end OMA.R_oeis_a303234_R1
