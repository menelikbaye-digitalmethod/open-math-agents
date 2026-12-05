import OMAStatements.S_oeis_a278834
import Mathlib

/-!
# Reduction `R1` for A278834

The conjecture `v n ≤ 92` for all `n` is split into a bounded computational part
(`n ≤ 25`) and the remaining general range (`25 < n`).  The bounded part is
discharged separately by the step file `oeis-a278834.R1.H1`, which evaluates the
digit sum of `F n` for the 26 small values of `n`; the general range is the
genuinely hard part of the conjecture.
-/

namespace OMA.R_oeis_a278834_R1

open OMA.S_oeis_a278834

/-- Bounded computational part: for every `n ≤ 25` the value `v n` is at most `92`. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 25 → v n ≤ 92

/-- Remaining general part: for every `n > 25` the value `v n` is at most `92`. -/
def H2 : Prop := ∀ n : ℕ, 25 < n → v n ≤ 92

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a278834.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 25
  · exact h1 n hn
  · exact h2 n (by omega)

end OMA.R_oeis_a278834_R1
