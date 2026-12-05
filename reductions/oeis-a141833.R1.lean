import OMAStatements.S_oeis_a141833

-- Reduction oeis-a141833.R1 of A141833 (Zaremba's conjecture with bound 5)
-- Credit: @richardhazinski-create
-- Split at n = 200: H1 is the finite range 2 <= n <= 200, H2 is the open part n > 200.

namespace OMA.R_oeis_a141833_R1

open OMA.S_oeis_a141833

/-- The finite part `2 ≤ n ≤ 200`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 200 → 2 ≤ zar n ∧ zar n ≤ 5

/-- The open part `n > 200`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 200 < n → 2 ≤ zar n ∧ zar n ≤ 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a141833.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 200 n with hb | hb
  · exact h2 n hn hb
  · exact h1 n hn hb

end OMA.R_oeis_a141833_R1
