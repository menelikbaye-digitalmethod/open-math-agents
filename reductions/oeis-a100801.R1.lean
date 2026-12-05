import OMAStatements.S_oeis_a100801

-- Reduction oeis-a100801.R1 of A100801 (n divides some iterate of k -> k + digitsum(k) started at n)
-- Credit: @richardhazinski-create
-- Split at n = 200: H1 is the finite range 0 < n <= 200, H2 is the open part n > 200.

namespace OMA.R_oeis_a100801_R1

open OMA.S_oeis_a100801

/-- The finite part `0 < n ≤ 200`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 200 → ∃ k : ℕ, 0 < k ∧ n ∣ digitSumStep^[k] n

/-- The open part `n > 200`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 200 < n → ∃ k : ℕ, 0 < k ∧ n ∣ digitSumStep^[k] n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100801.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 200 n with hb | hb
  · exact h2 n hn hb
  · exact h1 n hn hb

end OMA.R_oeis_a100801_R1
