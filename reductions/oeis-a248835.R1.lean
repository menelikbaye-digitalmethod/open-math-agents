import OMAStatements.S_oeis_a248835

-- Reduction oeis-a248835.R1 of A248835 (a prime strictly between n and n + A033677(n))
-- Credit: @richardhazinski-create
-- Split at n = 500: H1 is the finite range 1 < n <= 500, H2 is the open part n > 500.

namespace OMA.R_oeis_a248835_R1

open OMA.S_oeis_a248835

/-- The finite part `1 < n ≤ 500`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 500 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < a n

/-- The open part `n > 500`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 500 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248835.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 500 n with hb | hb
  · exact h2 n hn hb
  · exact h1 n hn hb

end OMA.R_oeis_a248835_R1
