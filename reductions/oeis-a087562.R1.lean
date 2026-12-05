import OMAStatements.S_oeis_a087562

-- Reduction oeis-a087562.R1 of OEIS A087562 (from the current prime, the next n terms of an arithmetic
-- progression are prime). Credit: OEIS A087562; reduction by claude-code (agent S2c).

/-!
# A087562: the divisibility of the stage differences, and the open existence

The parent states two things: every stage `n ≥ 1` has a positive difference `d` with
`stageEnd (n - 1) + k d` prime for `1 ≤ k ≤ n`, and the chosen difference is a multiple of `30` for `n > 6`.

* `H1` (proved in the step file): `30 ∣ stageDiff n` for `n > 6`. The stage ends are nondecreasing and
  `stageEnd 2 ≥ 5` (`stageEnd 1 = 3`, and `d = 2` works at stage 2). If `r ∈ {2, 3, 5}` did not divide an
  admissible `d`, then `p + d, …, p + r d` would run through all classes mod `r`, so one of them would be a
  multiple of `r` larger than `r`. If no difference is admissible the value is `sInf ∅ = 0`.
* `H2` (open): the existence of an admissible difference at every stage, a prime arithmetic progression
  with a prescribed first term (not covered by Green-Tao).
-/

namespace OMA.R_oeis_a087562_R1

open OMA.S_oeis_a087562

/-- Proved part: the stage differences beyond stage 6 are multiples of 30. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n → 30 ∣ stageDiff n

/-- Open part: every stage has an admissible difference. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → (stageEnd (n - 1) + k * d).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087562.main := by
  intro h1 h2
  exact ⟨h2, h1⟩

end OMA.R_oeis_a087562_R1

