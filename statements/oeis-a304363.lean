import Mathlib

/-!
# A304363: "Station-keeping Collatz numbers": a(n) is the smallest even number whose Collatz ('3x+1') trajectory, after its initial step downward, is directed back toward its starting value at each of its next n steps.

Source: https://oeis.org/A304363
Credit: @sobrien032

Jon E. Schoenfield's sequence starts at index 0 (OEIS offset 0,1). Its conjecture:

"If the Collatz conjecture is true, there are no cycles, i.e., there exists no number
k > 1 whose trajectory ever returns to k, so for each starting value k, the pattern of
being directed back toward k at every step after the initial downward step is eventually
broken; this occurs when the trajectory reaches either an odd number greater than k
(and thus moves even farther upward above k) or an even number less than k (and thus
moves even farther downward below k). (For the case n=0, the trajectory from k=2, on its
initial step downward, goes immediately to 1 and stops.)"

The unaccelerated Collatz map halves even values and sends odd values to three times
the value plus one. The usual Collatz conjecture says every positive start eventually
reaches 1 under this map. The OEIS trajectory ends on its first visit to 1. We
represent it by holding its terminal value 1 thereafter. These repeated 1s contribute
no steps toward or away from the start because both directions require strict motion.

The trajectory from k has value k at time 0. The step from time 0 to time 1 is the
entry's initial step (step 0), a downward step for positive even k. Step t starts
at time t. A step points toward k if it rises from strictly below k or falls from
strictly above k. It may cross k, as with 3 to 10 in the example starting at 6.

The predicate `IsTerm n k` says that k is the least positive even start pointing
toward its start on each of steps 1 through n. The range is empty for n = 0.
The no-return clause covers every k > 1 and every positive time. The direction
clause concerns the positive even starts with an initial downward step, with k = 2
covered by the immediate-stop clause. The separate power-of-two gap claim about
distinct consecutive sequence terms is outside the quoted conjecture.
-/

namespace OMA.S_oeis_a304363

/-- The ordinary, unaccelerated Collatz map. -/
def collatzStep (x : ℕ) : ℕ :=
  if Even x then x / 2 else 3 * x + 1

/-- The Collatz step with 1 absorbing to represent termination. -/
def stoppedStep (x : ℕ) : ℕ :=
  if x = 1 then 1 else collatzStep x

/-- The value at time t of the stopped Collatz trajectory starting at k. -/
def trajectory (k t : ℕ) : ℕ :=
  (stoppedStep^[t]) k

/-- Every positive integer reaches 1 under the ordinary Collatz map. -/
def CollatzConjecture : Prop :=
  ∀ k : ℕ, 0 < k → ∃ t : ℕ, (collatzStep^[t]) k = 1

/-- The step starting at time t moves in the direction of k. -/
def directedToward (k t : ℕ) : Prop :=
  let x := trajectory k t
  let y := trajectory k (t + 1)
  (x < k ∧ x < y) ∨ (k < x ∧ y < x)

/-- The step starting at time t moves away from k in one of the two specified ways. -/
def directedAway (k t : ℕ) : Prop :=
  let x := trajectory k t
  let y := trajectory k (t + 1)
  (Odd x ∧ k < x ∧ x < y) ∨ (Even x ∧ x < k ∧ y < x)

/-- k is the value of the sequence at index n. -/
def IsTerm (n k : ℕ) : Prop :=
  IsLeast {j : ℕ | 0 < j ∧ Even j ∧ ∀ t : ℕ, 0 < t → t ≤ n → directedToward j t} k

/-- The conditional no-return and directional claims, including the index-zero case. -/
theorem main :
    CollatzConjecture →
      (∀ k : ℕ, 1 < k → ∀ t : ℕ, 0 < t → trajectory k t ≠ k) ∧
      (∀ k : ℕ, Even k → 2 < k → ∃ t : ℕ, 0 < t ∧
        (∀ s : ℕ, 0 < s → s < t → directedToward k s) ∧ directedAway k t) ∧
      IsTerm 0 2 ∧ trajectory 2 1 = 1 := by
  sorry

end OMA.S_oeis_a304363
