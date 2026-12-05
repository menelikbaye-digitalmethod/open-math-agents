import Mathlib

/-!
# Prime distances to OEIS A240583

Source: https://oeis.org/A240583
Credit: @saphitv

We read McEachen's “adjacent” as distance one, and “nearly always” as
natural density one among even integers. The entry also asks for the next
exception beyond the reported search. The value of `nextException` is infinity
if there is no later exception. The listed term 223 witnesses prime distances
89 and 11 for 134 and 212, respectively.
-/

namespace OMA.S_oeis_a240583

/-- Membership in A240583, using both nonsquare tests in the OEIS program. -/
def IsTerm (p : ℕ) : Prop :=
  let q := p / 2
  p.Prime ∧ p = 2 * q + 1 ∧ q % 4 = 3 ∧ Squarefree q ∧
    ¬ IsSquare (4 * p - q) ∧ ¬ IsSquare (q + 1)

/-- One sequence term lies at distance at most E and is either adjacent or at prime distance. -/
def Covered (E : ℕ) : Prop :=
  ∃ p ∈ Finset.range (2 * E + 1), IsTerm p ∧ Nat.dist E p ≤ E ∧
    (Nat.dist E p = 1 ∨ (Nat.dist E p).Prime)

def Exceptional (E : ℕ) : Prop := 47 < E ∧ Even E ∧ ¬ Covered E

def laterExceptions : Set ℕ := {E | 1488694 < E ∧ Exceptional E}

/-- The first exception beyond the reported cutoff, or infinity if the set is empty. -/
noncomputable def nextException : WithTop ℕ :=
  sInf ((fun E : ℕ => (E : WithTop ℕ)) '' laterExceptions)

/-- The denominator N counts the even integers 0, 2, ..., 2(N-1). -/
noncomputable def exceptionCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun j => Exceptional (2 * j))).card

theorem main :
    Filter.Tendsto (fun N : ℕ => (exceptionCount N : ℝ) / N) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a240583
