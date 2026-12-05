import OMAStatements.S_oeis_a402036

-- Reduction oeis-a402036.R1 of A402036 (every Chowla-function orbit is eventually periodic)
-- Credit: @richardhazinski-create
-- Split at n = 200: H1 is the finite range 1 <= n <= 200, H2 is the open part n > 200.

namespace OMA.R_oeis_a402036_R1

open OMA.S_oeis_a402036

/-- The finite part `1 ≤ n ≤ 200`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 200 → ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n

/-- The open part `n > 200`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 200 < n → ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402036.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 200 n with hb | hb
  · exact h2 n hn hb
  · exact h1 n hn hb

end OMA.R_oeis_a402036_R1
