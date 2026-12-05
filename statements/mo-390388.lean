import Mathlib

/-!
# Is the arithmetic-geometric mean of 1 and 2 irrational?

Source: https://mathoverflow.net/questions/390388
Credit: @max-otc

Claim: the common limit agm(1,2) of the AGM iteration started at α = 1, β = 2 is irrational.
Conventions: the pair `agmPair n` holds (a_{n+1}, g_{n+1}) of the source, so `agmPair 0 = (a_1, g_1)`.
This index shift does not affect the limit. The claim is stated as: the sequence a_n converges to some limit L, and L is irrational.
Not stated here: the asker only says they are 'convinced' of irrationality, with no proof; the statement is exactly that conjecture.
-/

namespace OMA.S_mo_390388

/-- The pair (a_{n+1}, g_{n+1}) of the AGM iteration started at α = 1, β = 2. -/
noncomputable def agmPair : ℕ → ℝ × ℝ
  | 0 => ((1 + 2) / 2, Real.sqrt (1 * 2))
  | n + 1 => (((agmPair n).1 + (agmPair n).2) / 2, Real.sqrt ((agmPair n).1 * (agmPair n).2))

theorem main : ∃ L : ℝ, Filter.Tendsto (fun n => (agmPair n).1) Filter.atTop (nhds L) ∧
    Filter.Tendsto (fun n => (agmPair n).2) Filter.atTop (nhds L) ∧ Irrational L := by
  sorry

end OMA.S_mo_390388
