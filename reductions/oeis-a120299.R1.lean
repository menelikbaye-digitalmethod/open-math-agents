import OMAStatements.S_oeis_a120299

-- Reduction oeis-a120299.R1 of A120299 (Hasler's conjecture a(n) = gpf(A096617(n)))
-- Credit: @richardhazinski-create
-- Split at n = 20: H1 is the finite range 2 <= n <= 20, H2 is the open part n > 20.

namespace OMA.R_oeis_a120299_R1

open OMA.S_oeis_a120299

/-- The finite part `2 ≤ n ≤ 20`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 20 → a n = gpf (c n)

/-- The open part `n > 20`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 20 < n → a n = gpf (c n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120299.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 20 n with hb | hb
  · exact h2 n hn hb
  · exact h1 n hn hb

end OMA.R_oeis_a120299_R1
