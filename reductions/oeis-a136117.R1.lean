import OMAStatements.S_oeis_a136117

-- Reduction oeis-a136117.R1: finite range up to 33366 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a136117_R1



/-- Finite range (33066 < N <= 33366). -/
def H1 : Prop :=
  ∀ N : ℕ, 33066 < N → N ≤ 33366 → ∃ a b c : ℕ, N = OMA.S_oeis_a136117.pentagonal a + OMA.S_oeis_a136117.pentagonal b + OMA.S_oeis_a136117.pentagonal c

/-- Open tail (beyond 33366). -/
def H2 : Prop :=
  ∀ N : ℕ, 33366 < N → ∃ a b c : ℕ, N = OMA.S_oeis_a136117.pentagonal a + OMA.S_oeis_a136117.pentagonal b + OMA.S_oeis_a136117.pentagonal c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a136117.main := by
  intro h1 h2 N hN
  rcases Nat.lt_or_ge 33366 N with h | h
  · exact h2 N h
  · exact h1 N hN h

end OMA.R_oeis_a136117_R1
