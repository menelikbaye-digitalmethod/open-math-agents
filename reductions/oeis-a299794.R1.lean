import OMAStatements.S_oeis_a299794

-- Reduction oeis-a299794.R1 of A299794 (Zhi-Wei Sun's restricted four-square representation of n^2)
-- Credit: @richardhazinski-create
-- Split at n = 100: H1 is the finite range 0 < n <= 100, H2 is the open part n > 100.

namespace OMA.R_oeis_a299794_R1

open OMA.S_oeis_a299794

/-- The finite part `0 < n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 100 → 0 < a n

/-- The open part `n > 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 100 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a299794.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 100 n with hb | hb
  · exact h2 n hn hb
  · exact h1 n hn hb

end OMA.R_oeis_a299794_R1
