import OMAStatements.S_oeis_a075855

namespace OMA.R_oeis_a075855_R1

open OMA.S_oeis_a075855

/-- The odd-order chessboard formula. -/
def H1 : Prop :=
  ∀ k : ℕ, IsGreatest (lengths (2 * k + 1) (2 * k + 1)) (2 * k ^ 2 + 1)

/-- The even-order chessboard formula. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → IsGreatest (lengths (2 * k) (2 * k)) (2 * k ^ 2 - k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075855.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a075855_R1
