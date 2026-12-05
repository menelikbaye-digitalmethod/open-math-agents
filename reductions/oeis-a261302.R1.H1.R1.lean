import OMAReductions.R_oeis_a261302_R1
import Mathlib

-- Reduction oeis-a261302.R1.H1.R1 of step oeis-a261302.R1.H1
-- Credit: @PetrouilFan

/-!
# Reduced-candidate form of the least-prime-factor step

The step bounds `minFac` of the candidate `2 * a (n+1) + (2 * (n+1) + 1)`.
The parent reduction proves outright (`candidate_step`, R1.lean:50) that this
candidate equals the reduced expression
`2 * a n + (2 * n + 1) - 2 * (gcd (a n) (2 * n + 1) - 1)` whenever `1 <= n`
and `0 < a n`.

`H1` states the least-prime-factor bound with the candidate in that reduced
form: this is the genuine separable open core and asks only the same hard
arithmetic question, now phrased through `a n` and the gcd. `H2` is the
upstream-proved identity. The glue rewrites the step's candidate to the reduced
form with `H2` in both the compositeness premise and the goal, then applies
`H1`.
-/

namespace OMA.R_oeis_a261302_R1_H1_R1

open OMA.S_oeis_a261302 (a)

/-- Open core: the least-prime-factor bound with the candidate written through
`a n` and the gcd (the reduced form of the step). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 < Nat.gcd (a n) (2 * n + 1) →
    0 < a n → 0 < a (n + 1) →
    ¬ (2 * a n + (2 * n + 1) - 2 * (Nat.gcd (a n) (2 * n + 1) - 1)).Prime →
    (2 * a n + (2 * n + 1) - 2 * (Nat.gcd (a n) (2 * n + 1) - 1)).minFac ≤ a (n + 1)

/-- Upstream-proved bridge (R1.lean:50 `candidate_step`): the step candidate
equals the reduced expression. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < a n →
    2 * a (n + 1) + (2 * (n + 1) + 1) =
      2 * a n + (2 * n + 1) - 2 * (Nat.gcd (a n) (2 * n + 1) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a261302_R1.H1 := by
  intro hred hbridge n hn hgcd han han1 hnotprime
  have hc := hbridge n hn han
  rw [hc] at hnotprime ⊢
  exact hred n hn hgcd han han1 hnotprime

end OMA.R_oeis_a261302_R1_H1_R1
