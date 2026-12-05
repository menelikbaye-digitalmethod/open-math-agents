import OMAStatements.S_oeis_a119505

-- Reduction oeis-a119505.R1 of OEIS A119505 (the Pi-th digit of Pi, digit 0 read as 10).
-- Credit: OEIS A119505 (claims as listed on the entry), Lean statement by max-otc;
-- reduction by claude-code (agent S2d).

/-!
# A119505: the value set (proved) and non-periodicity (open)

The parent states that the values of `a` are exactly `1, 2, 3, 4, 5, 6, 9` and that `a` is not eventually
periodic.

* `H1` (proved in the step file): the value set. `a n = D v` with `v = D n ∈ {1, …, 9}` or `v = 10`, so
  every value is one of the digits of pi at positions `1..10` (`3 1 4 1 5 9 2 6 5 3`); conversely the
  positions `7, 14, 2, 1, 5, 12, 8` give the values `1, 2, 3, 4, 5, 6, 9`. The digits come from the
  twenty-digit bounds `Real.pi_gt_d20` and `Real.pi_lt_d20`.
* `H2` (open): `a` is not eventually periodic. This does not follow from the irrationality of pi, because the
  map from a digit `v` to `D v` identifies `2` with `4`, `5` with `9` and `1` with `0`.
-/

namespace OMA.R_oeis_a119505_R1

open OMA.S_oeis_a119505

/-- Proved part: the values of `a` are exactly `1, 2, 3, 4, 5, 6, 9`. -/
def H1 : Prop :=
  {m : ℕ | ∃ n, 1 ≤ n ∧ a n = m} = {1, 2, 3, 4, 5, 6, 9}

/-- Open part: `a` is not eventually periodic. -/
def H2 : Prop :=
  ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → a (n + p) = a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a119505.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a119505_R1

